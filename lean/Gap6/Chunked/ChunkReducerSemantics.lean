import Gap6.ReducerSemantics
import Gap6.Chunked.ChunkRuntime

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Ordinary semantics for the local prime reducer.

    `ownedHi` is deliberately distinct from `scanHi`: the stream may contain
    the six-prime right halo, while only lower members below `ownedHi` are
    counted and retained as chunk events. -/

def isOwnedUpperPair (lo ownedHi p : ℕ) : Bool :=
  decide (lo ≤ p - 6 ∧ p - 6 < ownedHi ∧ Pair 6 (p - 6))

def LocalPairStateSemantic (lo ownedHi : ℕ)
    (state : PairScanState) (seen : List ℕ) : Prop :=
  state.previousPrimes.toList = Window seen ∧
    state.eventCount =
      (seen.filter (fun p => isOwnedUpperPair lo ownedHi p)).length ∧
    (∀ q, state.previousEvent = some q →
      lo ≤ q ∧ q < ownedHi ∧ Pair 6 q) ∧
    (∀ q, state.lastEvent = some q →
      lo ≤ q ∧ q < ownedHi ∧ Pair 6 q)

def LocalPrimeStreamSpec (lo scanHi : ℕ) (xs : List ℕ) : Prop :=
  (∀ p ∈ xs, lo ≤ p ∧ p < scanHi ∧ Nat.Prime p) ∧
    (∀ p, lo ≤ p → p < scanHi → Nat.Prime p → p ∈ xs) ∧
    List.Pairwise (· < ·) xs

def localPushPrimes (ownedHi : ℕ) (state : PairScanState) : List ℕ → PairScanState
  | [] => state
  | p :: ps => localPushPrimes ownedHi
      (pushPrimeWithEventBefore ownedHi state p).1 ps

theorem localPushPrimes_append (ownedHi : ℕ) (state : PairScanState)
    (xs ys : List ℕ) :
    localPushPrimes ownedHi (localPushPrimes ownedHi state xs) ys =
      localPushPrimes ownedHi state (xs ++ ys) := by
  induction xs generalizing state with
  | nil => rfl
  | cons p xs ih =>
      simp only [localPushPrimes, List.cons_append]
      exact ih (pushPrimeWithEventBefore ownedHi state p).1

theorem localPush_fst_eq (ownedHi : ℕ) (state : PairScanState) (p : ℕ) :
    (pushPrimeWithEventBefore ownedHi state p).1.previousPrimes =
      (pushPrimeWithEvent state p).1.previousPrimes := by
  unfold pushPrimeWithEventBefore pushPrimeWithEvent
  cases h : state.previousPrimes.find? (fun q => q + 6 = p) with
  | none => simp [h]
  | some q =>
      by_cases hq : q < ownedHi <;> simp [h, hq]

theorem localPush_event
    {ownedHi : ℕ} (state : PairScanState) (seen : List ℕ) (p : ℕ)
    (hwindow : state.previousPrimes.toList = Window seen)
    (hpos : ∀ q ∈ seen, 0 < q)
    (hupper : ∀ q ∈ seen, q < p) :
    (pushPrimeWithEventBefore ownedHi state p).2 =
      if p - 6 < ownedHi ∧ p - 6 ∈ seen then some (p - 6) else none := by
  have hevent := pushPrimeWithEvent_event state seen p hwindow hpos hupper
  have hfind : state.previousPrimes.find? (fun q => q + 6 = p) =
      if p - 6 ∈ seen then some (p - 6) else none := by
    cases h : state.previousPrimes.find? (fun q => q + 6 = p) with
    | none =>
        simp [pushPrimeWithEvent, h] at hevent ⊢
        exact hevent
    | some q =>
        simp [pushPrimeWithEvent, h] at hevent ⊢
        exact hevent
  unfold pushPrimeWithEventBefore
  rw [hfind]
  by_cases hm : p - 6 ∈ seen
  · by_cases howned : p - 6 < ownedHi <;> simp [hm, howned]
  · simp [hm]

theorem mem_seen_of_lt_append
    {seen : List ℕ} {p : ℕ} {xs : List ℕ}
    {r : ℕ} (hpair : List.Pairwise (· < ·) (seen ++ p :: xs))
    (hmem : r ∈ seen ++ p :: xs) (hrlt : r < p) : r ∈ seen := by
  rcases List.mem_append.mp hmem with hseen | htail
  · exact hseen
  · rcases List.mem_cons.mp htail with heq | hrest
    · subst r
      omega
    · have htailpair : List.Pairwise (· < ·) (p :: xs) :=
        (List.pairwise_append.mp hpair).2.1
      have hpr := (List.pairwise_cons.mp htailpair).1 _ hrest
      omega

theorem localPush_semantic_step
    {lo ownedHi scanHi : ℕ} (state : PairScanState) (seen : List ℕ) (p : ℕ)
    (hwindow : state.previousPrimes.toList = Window seen)
    (hcount_state : state.eventCount =
      (seen.filter (fun x => isOwnedUpperPair lo ownedHi x)).length)
    (hlo_seen : ∀ q, q ∈ seen → lo ≤ q)
    (hpos : ∀ q, q ∈ seen → 0 < q)
    (hall : ∀ q, q ∈ seen → Nat.Prime q)
    (hupper : ∀ q, q ∈ seen → q < p)
    (hcomplete : ∀ q, Nat.Prime q → lo ≤ q → q < p → q ∈ seen)
    (hprev_state : ∀ q, state.previousEvent = some q →
      lo ≤ q ∧ q < ownedHi ∧ Pair 6 q)
    (hlast_state : ∀ q, state.lastEvent = some q →
      lo ≤ q ∧ q < ownedHi ∧ Pair 6 q)
    (hp : Nat.Prime p) (hlo_p : lo ≤ p) (hscan_p : p < scanHi) :
    LocalPairStateSemantic lo ownedHi
      (pushPrimeWithEventBefore ownedHi state p).1 (seen ++ [p]) := by
  have hmemiff : p - 6 ∈ seen ↔
      lo ≤ p - 6 ∧ Pair 6 (p - 6) := by
    constructor
    · intro hmem
      have hqprime := hall (p - 6) hmem
      have hqpos := hpos (p - 6) hmem
      have hqlo := hlo_seen (p - 6) hmem
      have hgap : p - 6 + 6 = p := by omega
      exact ⟨hqlo, hqprime, by rw [hgap]; exact hp⟩
    · rintro ⟨hqlo, hpair⟩
      have hq2 := hpair.1.two_le
      exact hcomplete (p - 6) hpair.1 hqlo (by omega)
  have hfind : state.previousPrimes.find? (fun q => q + 6 = p) =
      if p - 6 ∈ seen then some (p - 6) else none := by
    cases h : state.previousPrimes.find? (fun q => q + 6 = p) with
    | none =>
        have hevent := pushPrimeWithEvent_event state seen p hwindow hpos hupper
        simp [pushPrimeWithEvent, h] at hevent ⊢
        exact hevent
    | some q =>
        have hevent := pushPrimeWithEvent_event state seen p hwindow hpos hupper
        simp [pushPrimeWithEvent, h] at hevent ⊢
        exact hevent
  have hwindow' :
      (pushPrimeWithEventBefore ownedHi state p).1.previousPrimes.toList =
        Window (seen ++ [p]) := by
    rw [localPush_fst_eq]
    exact pushPrimeWithEvent_window state seen p hwindow hupper
  have hcount :
      (pushPrimeWithEventBefore ownedHi state p).1.eventCount =
        ((seen ++ [p]).filter (fun x => isOwnedUpperPair lo ownedHi x)).length := by
    have hcount_def :
        (pushPrimeWithEventBefore ownedHi state p).1.eventCount =
          if p - 6 < ownedHi ∧ p - 6 ∈ seen then
            state.eventCount + 1 else state.eventCount := by
      by_cases hm : p - 6 ∈ seen
      · by_cases howned : p - 6 < ownedHi <;>
          simp [pushPrimeWithEventBefore, hfind, hm, howned]
      · simp [pushPrimeWithEventBefore, hfind, hm]
    rw [hcount_def, hcount_state]
    by_cases hm : p - 6 ∈ seen
    · have hpair := hmemiff.mp hm
      by_cases howned : p - 6 < ownedHi
      · simp [List.filter_append, isOwnedUpperPair, hm, howned,
          hpair.2, hpair.1]
      · simp [List.filter_append, isOwnedUpperPair, hm, howned]
    · by_cases hqlo : lo ≤ p - 6
      · have hpair : ¬ Pair 6 (p - 6) := by
          intro hpair
          exact hm (hmemiff.mpr ⟨hqlo, hpair⟩)
        simp [List.filter_append, isOwnedUpperPair, hm, hpair, hqlo]
      · simp [List.filter_append, isOwnedUpperPair, hm, hqlo]
  have hprev : ∀ q,
      (pushPrimeWithEventBefore ownedHi state p).1.previousEvent = some q →
        lo ≤ q ∧ q < ownedHi ∧ Pair 6 q := by
    intro q hq
    by_cases hm : p - 6 ∈ seen
    · have hpair := hmemiff.mp hm
      by_cases howned : p - 6 < ownedHi
      · have hold : state.lastEvent = some q := by
          simpa [pushPrimeWithEventBefore, hfind, hm, howned] using hq
        exact hlast_state q hold
      · have hold : state.previousEvent = some q := by
          simpa [pushPrimeWithEventBefore, hfind, hm, howned] using hq
        exact hprev_state q hold
    · have hold : state.previousEvent = some q := by
        simpa [pushPrimeWithEventBefore, hfind, hm] using hq
      exact hprev_state q hold
  have hlast : ∀ q,
      (pushPrimeWithEventBefore ownedHi state p).1.lastEvent = some q →
        lo ≤ q ∧ q < ownedHi ∧ Pair 6 q := by
    intro q hq
    by_cases hm : p - 6 ∈ seen
    · have hpair := hmemiff.mp hm
      by_cases howned : p - 6 < ownedHi
      · have heq : p - 6 = q := Option.some.inj (by
          simpa [pushPrimeWithEventBefore, hfind, hm, howned] using hq)
        rw [← heq]
        exact ⟨hpair.1, howned, hpair.2⟩
      · have hold : state.lastEvent = some q := by
          simpa [pushPrimeWithEventBefore, hfind, hm, howned] using hq
        exact hlast_state q hold
    · have hold : state.lastEvent = some q := by
        simpa [pushPrimeWithEventBefore, hfind, hm] using hq
      exact hlast_state q hold
  exact ⟨hwindow', hcount, hprev, hlast⟩

theorem localPush_semantic_aux
    {lo ownedHi scanHi : ℕ} (seen xs : List ℕ) (state : PairScanState)
    (howned : ownedHi ≤ scanHi)
    (hstream : LocalPrimeStreamSpec lo scanHi (seen ++ xs))
    (hsem : LocalPairStateSemantic lo ownedHi state seen) :
    LocalPairStateSemantic lo ownedHi
      (localPushPrimes ownedHi state xs) (seen ++ xs) := by
  induction xs generalizing seen state with
  | nil => simpa [localPushPrimes] using hsem
  | cons p ps ih =>
      have hpSpec := hstream.1 p (by simp)
      have hp : Nat.Prime p := hpSpec.2.2
      have hseenLo : ∀ r, r ∈ seen → lo ≤ r := by
        intro r hr
        have hmem : r ∈ seen ++ p :: ps := by simp [hr]
        exact (hstream.1 r hmem).1
      have hseenPrime : ∀ r, r ∈ seen → Nat.Prime r := by
        intro r hr
        have hmem : r ∈ seen ++ p :: ps := by simp [hr]
        exact (hstream.1 r hmem).2.2
      have hpos : ∀ r, r ∈ seen → 0 < r := by
        intro r hr
        exact (hseenPrime r hr).pos
      have hupper : ∀ r, r ∈ seen → r < p := by
        intro r hr
        have hcross := (List.pairwise_append.mp hstream.2.2).2.2
        exact hcross r hr p (by simp)
      have hcomplete : ∀ r, Nat.Prime r → lo ≤ r → r < p → r ∈ seen := by
        intro r hrprime hrlo hrlt
        have hrmem : r ∈ seen ++ p :: ps := hstream.2.1 r hrlo
          (by omega) hrprime
        exact mem_seen_of_lt_append hstream.2.2 hrmem hrlt
      have hstep := localPush_semantic_step state seen p hsem.1 hsem.2.1 hseenLo
        hpos hseenPrime hupper hcomplete hsem.2.2.1 hsem.2.2.2 hp hpSpec.1
        hpSpec.2.1
      have htailstream :
          LocalPrimeStreamSpec lo scanHi ((seen ++ [p]) ++ ps) := by
        simpa [List.append_assoc] using hstream
      have htail := ih (seen := seen ++ [p])
        (state := (pushPrimeWithEventBefore ownedHi state p).1)
        htailstream hstep
      simpa [localPushPrimes, List.append_assoc] using htail

theorem localPush_semantic
    {lo ownedHi scanHi : ℕ} (xs : List ℕ) (howned : ownedHi ≤ scanHi)
    (hstream : LocalPrimeStreamSpec lo scanHi xs) :
    LocalPairStateSemantic lo ownedHi
      (localPushPrimes ownedHi emptyPairScanState xs) xs := by
  have hempty : LocalPairStateSemantic lo ownedHi emptyPairScanState [] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro q hq
      simp [emptyPairScanState] at hq
    · intro q hq
      simp [emptyPairScanState] at hq
  exact localPush_semantic_aux [] xs emptyPairScanState howned
    (by simpa using hstream) hempty

end Gap6.Chunked
