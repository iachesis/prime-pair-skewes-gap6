import Gap6.Chunked.ChunkLeafControl

namespace Gap6.Chunked

open Gap6


set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! The actual prime-consuming runtime projected to the exact owned-event fold. -/

theorem leafControl_consumePrime_of_stream
    {lo scanHi : ℕ} {seen tail : List ℕ}
    (data : ChunkData) (state : ChunkScanState) (p : ℕ)
    (hlo : data.ownedLo = lo)
    (hstream : LocalPrimeStreamSpec lo scanHi (seen ++ p :: tail))
    (hsem : LocalPairStateSemantic lo data.ownedHi state.pairs seen) :
    leafControl (consumePrime data state p) =
      if isOwnedUpperPair lo data.ownedHi p then
        consumeLeafEvent data (leafControl state) (p - 6)
      else leafControl state := by
  have hoption := localPush_event_option_of_stream
    (lo := lo) (ownedHi := data.ownedHi) (scanHi := scanHi)
    (seen := seen) (tail := tail) state.pairs p hstream hsem
  by_cases howned : isOwnedUpperPair lo data.ownedHi p = true
  · have hevent : (pushPrimeWithEventBefore data.ownedHi state.pairs p).2 =
        some (p - 6) := by simpa [howned] using hoption
    have hfields := pushPrimeWithEventBefore_some_fields
      data.ownedHi state.pairs p (p - 6) hevent
    simp only [consumePrime, hevent, howned, if_true, consumeLeafEvent]
    rw [leafControl_recordEvent]
    congr 1
    apply LeafControlState.ext <;> simp [leafControl, hlo, hfields.1]
  · have hevent : (pushPrimeWithEventBefore data.ownedHi state.pairs p).2 = none := by
      simpa [howned] using hoption
    have hfields := pushPrimeWithEventBefore_none_fields
      data.ownedHi state.pairs p hevent
    simp only [consumePrime, hevent, howned, if_false]
    apply LeafControlState.ext <;> simp [leafControl, hfields.1]

theorem leafControl_consumePrimes_of_stream_aux
    (data : ChunkData) (seen xs : List ℕ) (state : ChunkScanState)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi (seen ++ xs))
    (hsem : LocalPairStateSemantic data.ownedLo data.ownedHi state.pairs seen) :
    leafControl (consumePrimes data state xs) =
      consumeSemanticLeafPrimes data (leafControl state) xs := by
  induction xs generalizing seen state with
  | nil => rfl
  | cons p ps ih =>
      have hnext := localPush_semantic_step_of_stream
        (lo := data.ownedLo) (ownedHi := data.ownedHi) (scanHi := data.scanHi)
        (seen := seen) (tail := ps) state.pairs p hstream hsem
      have htailstream : LocalPrimeStreamSpec data.ownedLo data.scanHi
          ((seen ++ [p]) ++ ps) := by
        simpa [List.append_assoc] using hstream
      have hnextsem : LocalPairStateSemantic data.ownedLo data.ownedHi
          (consumePrime data state p).pairs (seen ++ [p]) := by
        rw [consumePrime_pairs]
        exact hnext
      simp only [consumePrimes, consumeSemanticLeafPrimes]
      rw [← leafControl_consumePrime_of_stream
        (lo := data.ownedLo) (scanHi := data.scanHi) (seen := seen) (tail := ps)
        data state p rfl hstream hsem]
      exact ih (seen := seen ++ [p]) (state := consumePrime data state p)
        htailstream hnextsem

theorem leafControl_consumePrimes_of_stream
    (data : ChunkData) (primes : List ℕ)
    (hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi primes) :
    leafControl (consumePrimes data (initialScanState data) primes) =
      consumeSemanticLeafPrimes data (leafControl (initialScanState data)) primes := by
  have hempty : LocalPairStateSemantic data.ownedLo data.ownedHi
      (initialScanState data).pairs [] := by
    rw [initialScanState_pairs]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
      intro q hq <;> simp [emptyPairScanState] at hq
  exact leafControl_consumePrimes_of_stream_aux data [] primes
    (initialScanState data) (by simpa using hstream) hempty

theorem consumeSemanticLeafPrimes_eq_consumeLeafEvents
    (data : ChunkData) (state : LeafControlState) (primes : List ℕ) :
    consumeSemanticLeafPrimes data state primes =
      consumeLeafEvents data state (semanticOwnedEvents data primes) := by
  induction primes generalizing state with
  | nil => rfl
  | cons p ps ih =>
      by_cases howned : isOwnedUpperPair data.ownedLo data.ownedHi p = true
      · simp [consumeSemanticLeafPrimes, consumeLeafEvents, semanticOwnedEvents,
          howned, ih]
      · simp [consumeSemanticLeafPrimes, consumeLeafEvents, semanticOwnedEvents,
          howned, ih]

theorem runChunk_leafControl_eq_eventFold (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    leafControl (runChunk data).scan =
      finishLeafControl data
        (consumeLeafEvents data (leafControl (initialScanState data))
          (semanticOwnedEvents data
            (semanticRunPrimes data.ownedLo data.scanHi))) := by
  rw [runChunk_scan_eq_consumePrimes data hlohi hbound, leafControl_finish,
    leafControl_consumePrimes_of_stream data
      (semanticRunPrimes data.ownedLo data.scanHi)
      (semanticRunPrimes_spec hlohi),
    consumeSemanticLeafPrimes_eq_consumeLeafEvents]

theorem runChunk_results_eq_eventFold (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    (runChunk data).scan.results =
      (finishLeafControl data
        (consumeLeafEvents data (leafControl (initialScanState data))
          (semanticOwnedEvents data
            (semanticRunPrimes data.ownedLo data.scanHi)))).results := by
  exact congrArg LeafControlState.results
    (runChunk_leafControl_eq_eventFold data hlohi hbound)

end Gap6.Chunked
