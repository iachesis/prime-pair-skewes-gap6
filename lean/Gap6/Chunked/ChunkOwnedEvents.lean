import Gap6.Chunked.ChunkRuntimeTrace

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! # Exact owned-event stream

The lists in this module are specification objects only.  They identify all
and only lower members of `Pair 6` in the owned half-open interval; the
executable continues to retain only bounded state. -/

def semanticOwnedEvents (data : ChunkData) (primes : List ℕ) : List ℕ :=
  (primes.filter (isOwnedUpperPair data.ownedLo data.ownedHi)).map
    (fun p => p - 6)

def collectOwnedEvents (data : ChunkData) (state : PairScanState)
    (acc : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | p :: ps =>
      let next := pushPrimeWithEventBefore data.ownedHi state p
      let nextAcc := match next.2 with
        | none => acc
        | some event => acc ++ [event]
      collectOwnedEvents data next.1 nextAcc ps

theorem localPush_semantic_step_of_stream
    {lo ownedHi scanHi : ℕ} {seen tail : List ℕ}
    (state : PairScanState) (p : ℕ)
    (hstream : LocalPrimeStreamSpec lo scanHi (seen ++ p :: tail))
    (hsem : LocalPairStateSemantic lo ownedHi state seen) :
    LocalPairStateSemantic lo ownedHi
      (pushPrimeWithEventBefore ownedHi state p).1 (seen ++ [p]) := by
  have hpSpec := hstream.1 p (by simp)
  have hp : Nat.Prime p := hpSpec.2.2
  have hseenLo : ∀ r, r ∈ seen → lo ≤ r := by
    intro r hr
    exact (hstream.1 r (by simp [hr])).1
  have hseenPrime : ∀ r, r ∈ seen → Nat.Prime r := by
    intro r hr
    exact (hstream.1 r (by simp [hr])).2.2
  have hpos : ∀ r, r ∈ seen → 0 < r := by
    intro r hr
    exact (hseenPrime r hr).pos
  have hupper : ∀ r, r ∈ seen → r < p := by
    intro r hr
    have hcross := (List.pairwise_append.mp hstream.2.2).2.2
    exact hcross r hr p (by simp)
  have hcomplete : ∀ r, Nat.Prime r → lo ≤ r → r < p → r ∈ seen := by
    intro r hrprime hrlo hrlt
    have hrmem : r ∈ seen ++ p :: tail :=
      hstream.2.1 r hrlo (by omega) hrprime
    exact mem_seen_of_lt_append hstream.2.2 hrmem hrlt
  exact localPush_semantic_step state seen p hsem.1 hsem.2.1 hseenLo
    hpos hseenPrime hupper hcomplete hsem.2.2.1 hsem.2.2.2 hp hpSpec.1
    hpSpec.2.1

theorem localPush_event_option_of_stream
    {lo ownedHi scanHi : ℕ} {seen tail : List ℕ}
    (state : PairScanState) (p : ℕ)
    (hstream : LocalPrimeStreamSpec lo scanHi (seen ++ p :: tail))
    (hsem : LocalPairStateSemantic lo ownedHi state seen) :
    (pushPrimeWithEventBefore ownedHi state p).2 =
      if isOwnedUpperPair lo ownedHi p then some (p - 6) else none := by
  have hpSpec := hstream.1 p (by simp)
  have hpScan : p < scanHi := hpSpec.2.1
  have hseenPrime : ∀ r, r ∈ seen → Nat.Prime r := by
    intro r hr
    exact (hstream.1 r (by simp [hr])).2.2
  have hpos : ∀ r, r ∈ seen → 0 < r := by
    intro r hr
    exact (hseenPrime r hr).pos
  have hupper : ∀ r, r ∈ seen → r < p := by
    intro r hr
    have hcross := (List.pairwise_append.mp hstream.2.2).2.2
    exact hcross r hr p (by simp)
  have hcomplete : ∀ r, Nat.Prime r → lo ≤ r → r < p → r ∈ seen := by
    intro r hrprime hrlo hrlt
    have hrmem : r ∈ seen ++ p :: tail :=
      hstream.2.1 r hrlo (by omega) hrprime
    exact mem_seen_of_lt_append hstream.2.2 hrmem hrlt
  have hmemiff : p - 6 ∈ seen ↔ lo ≤ p - 6 ∧ Pair 6 (p - 6) := by
    constructor
    · intro hmem
      have hqprime := hseenPrime (p - 6) hmem
      have hqlo := (hstream.1 (p - 6) (by simp [hmem])).1
      have hgap : p - 6 + 6 = p := by
        have hqpos := hqprime.pos
        omega
      exact ⟨hqlo, hqprime,
        by simpa [hgap] using (hstream.1 p (by simp)).2.2⟩
    · rintro ⟨hqlo, hpair⟩
      have hqpos := hpair.1.pos
      exact hcomplete (p - 6) hpair.1 hqlo (by omega)
  have hraw := localPush_event (ownedHi := ownedHi) state seen p hsem.1 hpos hupper
  have hcondition :
      (p - 6 < ownedHi ∧ p - 6 ∈ seen) ↔
        lo ≤ p - 6 ∧ p - 6 < ownedHi ∧ Pair 6 (p - 6) := by
    constructor
    · rintro ⟨hupper', hmem⟩
      exact ⟨(hmemiff.mp hmem).1, hupper', (hmemiff.mp hmem).2⟩
    · rintro ⟨hlo, hupper', hpair⟩
      exact ⟨hupper', hmemiff.mpr ⟨hlo, hpair⟩⟩
  by_cases howned : lo ≤ p - 6 ∧ p - 6 < ownedHi ∧ Pair 6 (p - 6)
  · have hraw' : p - 6 < ownedHi ∧ p - 6 ∈ seen := hcondition.mpr howned
    simpa [hraw', isOwnedUpperPair, howned] using hraw
  · have hraw' : ¬ (p - 6 < ownedHi ∧ p - 6 ∈ seen) := by
      intro h
      exact howned (hcondition.mp h)
    simpa [hraw', isOwnedUpperPair, howned] using hraw

theorem collectOwnedEvents_semantic_aux
    (data : ChunkData) (seen xs : List ℕ) (state : PairScanState)
    (acc : List ℕ)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi (seen ++ xs))
    (hsem : LocalPairStateSemantic data.ownedLo data.ownedHi state seen)
    (hacc : acc = semanticOwnedEvents data seen) :
    collectOwnedEvents data state acc xs =
      semanticOwnedEvents data (seen ++ xs) := by
  induction xs generalizing seen state acc with
  | nil => simpa [collectOwnedEvents] using hacc
  | cons p ps ih =>
      have hnext := localPush_semantic_step_of_stream
        (lo := data.ownedLo) (ownedHi := data.ownedHi) (scanHi := data.scanHi)
        (seen := seen) (tail := ps) state p hstream hsem
      have hoption := localPush_event_option_of_stream
        (lo := data.ownedLo) (ownedHi := data.ownedHi) (scanHi := data.scanHi)
        (seen := seen) (tail := ps) state p hstream hsem
      have htailstream : LocalPrimeStreamSpec data.ownedLo data.scanHi
          ((seen ++ [p]) ++ ps) := by
        simpa [List.append_assoc] using hstream
      by_cases howned : isOwnedUpperPair data.ownedLo data.ownedHi p = true
      · have hevent : (pushPrimeWithEventBefore data.ownedHi state p).2 =
            some (p - 6) := by
            simpa [howned] using hoption
        have hacc' : acc ++ [p - 6] =
            semanticOwnedEvents data (seen ++ [p]) := by
          simpa [semanticOwnedEvents, List.filter_append, howned, ← hacc]
        have htail := ih (seen := seen ++ [p])
          (state := (pushPrimeWithEventBefore data.ownedHi state p).1)
          (acc := acc ++ [p - 6]) htailstream hnext hacc'
        simpa [collectOwnedEvents, hevent] using htail
      · have hevent : (pushPrimeWithEventBefore data.ownedHi state p).2 = none := by
            simpa [howned] using hoption
        have hacc' : acc = semanticOwnedEvents data (seen ++ [p]) := by
          simpa [semanticOwnedEvents, List.filter_append, howned, ← hacc]
        have htail := ih (seen := seen ++ [p])
          (state := (pushPrimeWithEventBefore data.ownedHi state p).1)
          (acc := acc) htailstream hnext hacc'
        simpa [collectOwnedEvents, hevent] using htail

theorem collectOwnedEvents_semantic (data : ChunkData) (xs : List ℕ)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi xs) :
    collectOwnedEvents data emptyPairScanState [] xs =
      semanticOwnedEvents data xs := by
  have hempty : LocalPairStateSemantic data.ownedLo data.ownedHi
      emptyPairScanState [] := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
      intro q hq <;> simp [emptyPairScanState] at hq
  exact collectOwnedEvents_semantic_aux data [] xs emptyPairScanState []
    (by simpa using hstream) hempty rfl

def CompleteOwnedPairEvents (data : ChunkData) (events : List ℕ) : Prop :=
  (∀ q, q ∈ events →
    data.ownedLo ≤ q ∧ q < data.ownedHi ∧ Pair 6 q) ∧
  (∀ q, data.ownedLo ≤ q → q < data.ownedHi → Pair 6 q → q ∈ events) ∧
  List.Pairwise (· < ·) events

theorem semanticOwnedEvents_complete (data : ChunkData) (primes : List ℕ)
    (hscan : data.ownedHi + 6 ≤ data.scanHi)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi primes) :
    CompleteOwnedPairEvents data (semanticOwnedEvents data primes) := by
  constructor
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, hpq⟩
    rcases List.mem_filter.mp hp with ⟨hpstream, hpowned⟩
    have howned : data.ownedLo ≤ p - 6 ∧ p - 6 < data.ownedHi ∧
        Pair 6 (p - 6) := by
      simpa [isOwnedUpperPair] using hpowned
    subst q
    exact howned
  constructor
  · intro q hqlo hqhi hpair
    have hpstream : q + 6 ∈ primes := by
      apply hstream.2.1
      · omega
      · exact lt_of_lt_of_le (by omega) hscan
      · simpa using hpair.2
    apply List.mem_map.mpr
    refine ⟨q + 6, ?_, by omega⟩
    apply List.mem_filter.mpr
    refine ⟨hpstream, ?_⟩
    simp [isOwnedUpperPair, hqlo, hqhi, hpair]
  · have hfiltered : List.Pairwise (· < ·)
        (primes.filter (isOwnedUpperPair data.ownedLo data.ownedHi)) :=
      hstream.2.2.filter _
    unfold semanticOwnedEvents
    rw [List.pairwise_map]
    apply (List.Pairwise.and_mem.1 hfiltered).imp
    intro p r hpr
    rcases hpr with ⟨hp, hr, hprlt⟩
    have hpowned := (List.mem_filter.mp hp).2
    have hrowned := (List.mem_filter.mp hr).2
    have hpdata : data.ownedLo ≤ p - 6 ∧ p - 6 < data.ownedHi ∧
        Pair 6 (p - 6) := by
      simpa [isOwnedUpperPair] using hpowned
    have hrdata : data.ownedLo ≤ r - 6 ∧ r - 6 < data.ownedHi ∧
        Pair 6 (r - 6) := by
      simpa [isOwnedUpperPair] using hrowned
    have hpPair : Pair 6 (p - 6) := hpdata.2.2
    have hrPair : Pair 6 (r - 6) := hrdata.2.2
    have hp2 := hpPair.1.two_le
    have hr2 := hrPair.1.two_le
    omega

theorem localPair_eventCount_eq_semanticOwnedEvents_length
    (data : ChunkData) (primes : List ℕ) (state : PairScanState)
    (hsem : LocalPairStateSemantic data.ownedLo data.ownedHi state primes) :
    state.eventCount = (semanticOwnedEvents data primes).length := by
  rw [hsem.2.1]
  simp [semanticOwnedEvents]

end Gap6.Chunked
