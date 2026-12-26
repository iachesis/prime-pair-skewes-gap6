import Gap6.Chunked.ChunkEventFacts
import Gap6.Chunked.ChunkLeafRowFacts
import Gap6.Chunked.ChunkPilotSupport

namespace Gap6.Chunked

open Gap6

/-! # Ordinary Golden semantic closure

The payload below contains only facts about the actual bounded runtime run.
The generic trace, transition, partition, and envelope lemmas remain in their
independently compiled modules.
-/

structure ChunkEventRunSemantic (data : ChunkData) (events : List ℕ) : Prop where
  structureSpec : ChunkStructureSpec data
  completeOwnedEvents : CompleteOwnedPairEvents data events
  cardinality :
    events.length = pairCountLT 6 data.ownedHi - pairCountLT 6 data.ownedLo
  pairSummary : PairStateMatchesEvents (runChunk data).scan.pairs events
  exactLastTwo : ExactLastTwoSummary events (pairEventSummary events)
  leafResults :
    ChunkLeafResultsSemantic data events (runChunk data).scan.results

def ChunkRunSemantic (data : ChunkData) : Prop :=
  ∃ events, ChunkEventRunSemantic data events

theorem chunk_golden
    (data : ChunkData)
    (hcontract : chunkContractOK data = true)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    ChunkRunSemantic data := by
  let primes := semanticRunPrimes data.ownedLo data.scanHi
  let events := semanticOwnedEvents data primes
  have hstructure := chunkContractOK_sound data hcontract
  have hlohi : data.ownedLo ≤ data.scanHi := by
    rw [hstructure.right_halo]
    have howned := hstructure.owned_nonempty
    omega
  have hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi primes := by
    exact semanticRunPrimes_spec hlohi
  have hcomplete : CompleteOwnedPairEvents data events := by
    apply semanticOwnedEvents_complete data primes
    · rw [hstructure.right_halo]
    · exact hstream
  refine ⟨events,
    { structureSpec := hstructure
      completeOwnedEvents := hcomplete
      cardinality := ?_
      pairSummary := ?_
      exactLastTwo := pairEventSummary_exactLastTwo events
      leafResults := ?_ }⟩
  · exact completeOwnedPairEvents_length
      (Nat.le_of_lt hstructure.owned_nonempty) hcomplete
  · simpa [events, primes] using runChunk_pair_summary data hlohi hbound
  · simpa [events, primes] using
      runChunk_leafResults_semantic data hstructure hbound

structure CheckedChunkRunSemantic (data : ChunkData) : Prop where
  semantic : ChunkRunSemantic data
  results_eq_expected : (runChunk data).scan.results = data.expected
  eventCount_eq_expected :
    (runChunk data).scan.pairs.eventCount = data.expectedEventCount
  previousEvent_eq_expected :
    (runChunk data).scan.pairs.previousEvent = data.expectedPreviousEvent
  lastEvent_eq_expected :
    (runChunk data).scan.pairs.lastEvent = data.expectedLastEvent

theorem chunkRuntimeStructureOK_semantic
    (data : ChunkData)
    (hcheck : chunkRuntimeStructureOK data = true) :
    CheckedChunkRunSemantic data := by
  dsimp only [chunkRuntimeStructureOK, chunkRunStructureOK] at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have hcontract := hcheck.1.1.1.1.1
  have hboundBool := hcheck.1.1.1.1.2
  have hresultsBool := hcheck.1.1.1.2
  have hcountBool := hcheck.1.1.2
  have hpreviousBool := hcheck.1.2
  have hlastBool := hcheck.2
  have hbound : data.scanHi ≤ candidateUpper + 1 := of_decide_eq_true hboundBool
  have hresults : (runChunk data).scan.results = data.expected := by
    simpa only [beq_iff_eq] using hresultsBool
  have hcount :
      (runChunk data).scan.pairs.eventCount = data.expectedEventCount := by
    simpa only [beq_iff_eq] using hcountBool
  have hprevious :
      (runChunk data).scan.pairs.previousEvent = data.expectedPreviousEvent := by
    simpa only [beq_iff_eq] using hpreviousBool
  have hlast :
      (runChunk data).scan.pairs.lastEvent = data.expectedLastEvent := by
    simpa only [beq_iff_eq] using hlastBool
  exact
    ⟨chunk_golden data hcontract hbound, hresults, hcount, hprevious, hlast⟩

end Gap6.Chunked
