import Gap6.Chunked.ChunkOwnedEvents
import Gap6.Chunked.ChunkComposition

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! # Exact count and last-two reducer summary -/

def pairEventSummary (events : List ℕ) : EventSummary :=
  consumeEvents emptyEventSummary events

def PairStateMatchesEvents (state : PairScanState) (events : List ℕ) : Prop :=
  state.eventCount = (pairEventSummary events).count ∧
    state.previousEvent = (pairEventSummary events).previous ∧
    state.lastEvent = (pairEventSummary events).last

theorem pushPrimeWithEventBefore_none_fields
    (ownedHi : ℕ) (state : PairScanState) (p : ℕ)
    (hnone : (pushPrimeWithEventBefore ownedHi state p).2 = none) :
    (pushPrimeWithEventBefore ownedHi state p).1.eventCount = state.eventCount ∧
      (pushPrimeWithEventBefore ownedHi state p).1.previousEvent =
        state.previousEvent ∧
      (pushPrimeWithEventBefore ownedHi state p).1.lastEvent = state.lastEvent := by
  unfold pushPrimeWithEventBefore at hnone ⊢
  cases hfind : state.previousPrimes.find? (fun q => q + 6 = p) with
  | none => simp [hfind]
  | some q =>
      by_cases hq : q < ownedHi
      · simp [hfind, hq] at hnone
      · simp [hfind, hq]

theorem pushPrimeWithEventBefore_some_fields
    (ownedHi : ℕ) (state : PairScanState) (p event : ℕ)
    (hsome : (pushPrimeWithEventBefore ownedHi state p).2 = some event) :
    (pushPrimeWithEventBefore ownedHi state p).1.eventCount = state.eventCount + 1 ∧
      (pushPrimeWithEventBefore ownedHi state p).1.previousEvent =
        state.lastEvent ∧
      (pushPrimeWithEventBefore ownedHi state p).1.lastEvent = some event := by
  unfold pushPrimeWithEventBefore at hsome ⊢
  cases hfind : state.previousPrimes.find? (fun q => q + 6 = p) with
  | none => simp [hfind] at hsome
  | some q =>
      by_cases hq : q < ownedHi
      · have hqevent : q = event := by
          simpa [hfind, hq] using hsome
        subst event
        simp [hfind, hq]
      · simp [hfind, hq] at hsome

theorem pairStateMatchesEvents_push_none
    {ownedHi : ℕ} {state : PairScanState} {events : List ℕ} {p : ℕ}
    (hmatches : PairStateMatchesEvents state events)
    (hnone : (pushPrimeWithEventBefore ownedHi state p).2 = none) :
    PairStateMatchesEvents (pushPrimeWithEventBefore ownedHi state p).1 events := by
  rcases hmatches with ⟨hcount, hprev, hlast⟩
  rcases pushPrimeWithEventBefore_none_fields ownedHi state p hnone with
    ⟨hcount', hprev', hlast'⟩
  exact ⟨hcount'.trans hcount, hprev'.trans hprev, hlast'.trans hlast⟩

theorem pairStateMatchesEvents_push_some
    {ownedHi : ℕ} {state : PairScanState} {events : List ℕ} {p event : ℕ}
    (hmatches : PairStateMatchesEvents state events)
    (hsome : (pushPrimeWithEventBefore ownedHi state p).2 = some event) :
    PairStateMatchesEvents (pushPrimeWithEventBefore ownedHi state p).1
      (events ++ [event]) := by
  rcases hmatches with ⟨hcount, hprev, hlast⟩
  rcases pushPrimeWithEventBefore_some_fields ownedHi state p event hsome with
    ⟨hcount', hprev', hlast'⟩
  have hsummary : pairEventSummary (events ++ [event]) =
      pushEventSummary (pairEventSummary events) event := by
    unfold pairEventSummary
    rw [← consumeEvents_append]
    rfl
  unfold PairStateMatchesEvents
  rw [hsummary]
  constructor
  · simp [pushEventSummary]
    omega
  constructor
  · simpa [pushEventSummary] using hprev'.trans hlast
  · simpa [pushEventSummary] using hlast'

theorem localPush_pair_summary_aux
    (data : ChunkData) (seen xs events : List ℕ) (state : PairScanState)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi (seen ++ xs))
    (hsem : LocalPairStateSemantic data.ownedLo data.ownedHi state seen)
    (hevents : events = semanticOwnedEvents data seen)
    (hmatches : PairStateMatchesEvents state events) :
    PairStateMatchesEvents
      (localPushPrimes data.ownedHi state xs)
      (semanticOwnedEvents data (seen ++ xs)) := by
  induction xs generalizing seen events state with
  | nil => simpa [localPushPrimes, ← hevents] using hmatches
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
            some (p - 6) := by simpa [howned] using hoption
        have hevents' : events ++ [p - 6] =
            semanticOwnedEvents data (seen ++ [p]) := by
          simpa [semanticOwnedEvents, List.filter_append, howned, ← hevents]
        have hmatches' := pairStateMatchesEvents_push_some hmatches hevent
        have htail := ih (seen := seen ++ [p]) (events := events ++ [p - 6])
          (state := (pushPrimeWithEventBefore data.ownedHi state p).1)
          htailstream hnext hevents' hmatches'
        simpa [localPushPrimes] using htail
      · have hevent : (pushPrimeWithEventBefore data.ownedHi state p).2 = none := by
            simpa [howned] using hoption
        have hevents' : events = semanticOwnedEvents data (seen ++ [p]) := by
          simpa [semanticOwnedEvents, List.filter_append, howned, ← hevents]
        have hmatches' := pairStateMatchesEvents_push_none hmatches hevent
        have htail := ih (seen := seen ++ [p]) (events := events)
          (state := (pushPrimeWithEventBefore data.ownedHi state p).1)
          htailstream hnext hevents' hmatches'
        simpa [localPushPrimes] using htail

theorem localPush_pair_summary (data : ChunkData) (primes : List ℕ)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi primes) :
    PairStateMatchesEvents
      (localPushPrimes data.ownedHi emptyPairScanState primes)
      (semanticOwnedEvents data primes) := by
  have hempty : LocalPairStateSemantic data.ownedLo data.ownedHi
      emptyPairScanState [] := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
      intro q hq <;> simp [emptyPairScanState] at hq
  have hmatches : PairStateMatchesEvents emptyPairScanState [] := by
    simp [PairStateMatchesEvents, pairEventSummary, emptyPairScanState,
      emptyEventSummary, consumeEvents]
  exact localPush_pair_summary_aux data [] primes [] emptyPairScanState
    (by simpa using hstream) hempty rfl hmatches

theorem consumePrimes_pairs_eq_localPush
    (data : ChunkData) (state : ChunkScanState) (primes : List ℕ) :
    (consumePrimes data state primes).pairs =
      localPushPrimes data.ownedHi state.pairs primes := by
  induction primes generalizing state with
  | nil => rfl
  | cons p ps ih =>
      simp only [consumePrimes]
      rw [ih, consumePrime_pairs]
      rfl

theorem runChunk_pairs_eq_localPush (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    (runChunk data).scan.pairs =
      localPushPrimes data.ownedHi emptyPairScanState
        (semanticRunPrimes data.ownedLo data.scanHi) := by
  have hscan := runChunk_scan_eq_consumePrimes data hlohi hbound
  rw [hscan, finish_pairs_final, consumePrimes_pairs_eq_localPush,
    initialScanState_pairs]

theorem runChunk_pair_summary (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    PairStateMatchesEvents (runChunk data).scan.pairs
      (semanticOwnedEvents data
        (semanticRunPrimes data.ownedLo data.scanHi)) := by
  rw [runChunk_pairs_eq_localPush data hlohi hbound]
  apply localPush_pair_summary
  exact semanticRunPrimes_spec (by omega)

theorem pairEventSummary_count (events : List ℕ) :
    (pairEventSummary events).count = events.length := by
  unfold pairEventSummary
  simpa [emptyEventSummary] using consumeEvents_count emptyEventSummary events

end Gap6.Chunked
