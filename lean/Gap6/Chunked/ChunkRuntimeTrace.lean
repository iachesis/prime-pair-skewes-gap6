import Gap6.Chunked.ChunkSieveSemantics

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! # Ordinary runtime-to-prime-stream trace

The executable keeps only bounded scan state.  `consumePrimes` is a proof-only
fold, and the theorem below identifies the complete runtime scan (including
leaf state and finished rows) with consuming the exact semantic prime stream.
No production data or native theorem is imported here. -/

def consumePrimes (data : ChunkData) (state : ChunkScanState) :
    List ℕ → ChunkScanState
  | [] => state
  | p :: ps => consumePrimes data (consumePrime data state p) ps

theorem consumePrimes_append (data : ChunkData) (state : ChunkScanState)
    (xs ys : List ℕ) :
    consumePrimes data (consumePrimes data state xs) ys =
      consumePrimes data state (xs ++ ys) := by
  induction xs generalizing state with
  | nil => rfl
  | cons p xs ih =>
      simp only [consumePrimes, List.cons_append]
      exact ih (consumePrime data state p)

theorem scanSmallPrimes_eq_consumePrimes (data : ChunkData) (lo hi : ℕ)
    (state : ChunkScanState) :
    scanSmallPrimes data lo hi state =
      consumePrimes data state (semanticSmallPrimes lo hi) := by
  have hfold : ∀ (xs : List ℕ) (s : ChunkScanState),
      xs.foldl
          (fun s p => if lo ≤ p ∧ p < hi then consumePrime data s p else s) s =
        consumePrimes data s (xs.filter (fun p => decide (lo ≤ p ∧ p < hi))) := by
    intro xs
    induction xs with
    | nil =>
        intro s
        rfl
    | cons p ps ih =>
        intro s
        simp only [List.foldl, List.filter]
        by_cases h : lo ≤ p ∧ p < hi
        · simpa [h, consumePrimes] using ih (consumePrime data s p)
        · simpa [h, consumePrimes] using ih s
  simpa [scanSmallPrimes, semanticSmallPrimes] using hfold [2, 3, 5, 7] state

theorem scanResidues_eq_consumePrimes
    {data : ChunkData} {lo hi block residue : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) :
    ∀ state, scanResidues data lo hi flags block residue state =
      consumePrimes data state (semanticScanResidues lo hi block residue) := by
  induction hd : 48 - residue using Nat.strong_induction_on
      generalizing residue with
  | h d ih =>
      intro state
      unfold scanResidues semanticScanResidues
      split
      · have hresidue : residue < 48 := by assumption
        let n := block * wheelModulus + wheelResidues[residue]!
        have htail (s : ChunkScanState) := ih (48 - (residue + 1)) (by omega)
          (residue := residue + 1) (by rfl) s
        by_cases hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧
            flagValue flags (localSlot lo n) = 1
        · have hnrep : represented n := by
            exact wheel_candidate_represented hresidue hcond.1 hcond.2.1
              hcond.2.2.1
          have hflagiff : flagValue flags (localSlot lo n) = 1 ↔
              Nat.Prime n := by
            simpa [flaggedPrime, hnrep.2] using
              hcorrect n hcond.1 hcond.2.1 hnrep
          have hprime : Nat.Prime n := hflagiff.mp hcond.2.2.2
          have hsemcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n :=
            ⟨hcond.1, hcond.2.1, hcond.2.2.1, hprime⟩
          dsimp [n] at hcond hsemcond ⊢
          rw [if_pos hcond, if_pos hsemcond]
          simpa [consumePrimes] using htail (consumePrime data state n)
        · have hnot : ¬ (lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n) := by
            intro hprime
            have hnrep : represented n := by
              exact wheel_candidate_represented hresidue hprime.1 hprime.2.1
                hprime.2.2.1
            have hflagiff : flagValue flags (localSlot lo n) = 1 ↔
                Nat.Prime n := by
              simpa [flaggedPrime, hnrep.2] using
                hcorrect n hprime.1 hprime.2.1 hnrep
            exact hcond ⟨hprime.1, hprime.2.1, hprime.2.2.1,
              hflagiff.mpr hprime.2.2.2⟩
          dsimp [n] at hcond hnot ⊢
          rw [if_neg hcond, if_neg hnot]
          exact htail state
      · rfl

theorem scanWheelBlocks_eq_consumePrimes
    {data : ChunkData} {lo hi block : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) :
    ∀ state, scanWheelBlocks data lo hi flags block state =
      consumePrimes data state (semanticScanBlocks lo hi block) := by
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  induction hd : lastBlock - block using Nat.strong_induction_on
      generalizing block with
  | h d ih =>
      intro state
      rw [scanWheelBlocks, semanticScanBlocks]
      split
      · have hblock : block < lastBlock := by assumption
        have hres := scanResidues_eq_consumePrimes (data := data) (lo := lo)
          (hi := hi) (block := block) (residue := 0) hcorrect state
        have htail := ih (lastBlock - (block + 1)) (by omega)
          (block := block + 1) (by rfl)
          (scanResidues data lo hi flags block 0 state)
        calc
          scanWheelBlocks data lo hi flags (block + 1)
              (scanResidues data lo hi flags block 0 state) =
              consumePrimes data (scanResidues data lo hi flags block 0 state)
                (semanticScanBlocks lo hi (block + 1)) := htail
          _ = consumePrimes data
                (consumePrimes data state (semanticScanResidues lo hi block 0))
                (semanticScanBlocks lo hi (block + 1)) := by rw [hres]
          _ = consumePrimes data state
                (semanticScanResidues lo hi block 0 ++
                  semanticScanBlocks lo hi (block + 1)) :=
                consumePrimes_append data state
                  (semanticScanResidues lo hi block 0)
                  (semanticScanBlocks lo hi (block + 1))
      · rfl

theorem scanSegment_eq_consumePrimes
    {data : ChunkData} {lo hi : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) (state : ChunkScanState) :
    scanSegment data lo hi flags state =
      consumePrimes data state (semanticSegmentPrimes lo hi) := by
  unfold scanSegment
  have hsmall := scanSmallPrimes_eq_consumePrimes data lo hi state
  have hblocks := scanWheelBlocks_eq_consumePrimes (data := data) (lo := lo)
    (hi := hi) (block := lo / wheelModulus) hcorrect
      (scanSmallPrimes data lo hi state)
  calc
    scanWheelBlocks data lo hi flags (lo / wheelModulus)
        (scanSmallPrimes data lo hi state) =
        consumePrimes data (scanSmallPrimes data lo hi state)
          (semanticScanBlocks lo hi (lo / wheelModulus)) := hblocks
    _ = consumePrimes data (consumePrimes data state (semanticSmallPrimes lo hi))
          (semanticScanBlocks lo hi (lo / wheelModulus)) := by rw [hsmall]
    _ = consumePrimes data state (semanticSegmentPrimes lo hi) := by
      simpa [semanticSegmentPrimes] using
        (consumePrimes_append data state
          (semanticSmallPrimes lo hi)
          (semanticScanBlocks lo hi (lo / wheelModulus)))

theorem runSegments_scan_eq_consumePrimes {lo hi : ℕ}
    (hlohi : lo ≤ hi) (hupper : hi ≤ candidateUpper + 1)
    (data : ChunkData) (state : StrikeState) (scan : ChunkScanState)
    (segments : ℕ)
    (hstate : AllWheelCursorValid lo state.cursors)
    (hfamily : CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
      state.cursors) :
    (runSegments data lo hi state scan segments).scan =
      finish data (consumePrimes data scan (semanticRunPrimes lo hi)) := by
  induction hd : hi - lo using Nat.strong_induction_on
      generalizing lo state scan segments with
  | h d ih =>
      unfold runSegments semanticRunPrimes
      split
      · have hlt : lo < hi := by assumption
        let segmentHi := min hi (lo + sieveSpan)
        have hloseg : lo ≤ segmentHi := by
          dsimp [segmentHi]
          omega
        have hseghi : segmentHi ≤ hi := min_le_left _ _
        have hseglt : lo < segmentHi := by
          dsimp [segmentHi]
          rw [Nat.lt_min]
          exact ⟨hlt, by norm_num [sieveSpan]⟩
        have hflags := sieveSupersegment_flags_correct (lo := lo)
          (hi := segmentHi) (by omega) (by omega) state hstate hfamily
        have hscan := scanSegment_eq_consumePrimes (data := data)
          (lo := lo) (hi := segmentHi)
          (flags := (sieveSupersegment lo segmentHi state).flags)
          hflags scan
        have hnextstate := sieveSupersegment_wheel_valid
          (lo := lo) (hi := segmentHi) (by omega) state hstate
        have hnextfamily := sieveSupersegment_family
          (lo := lo) (hi := segmentHi)
          (executableBasePrimesBelow basePrimeLimit) state hfamily
        have htail := ih (hi - segmentHi) (by omega)
          (lo := segmentHi) (by omega)
          (state := (sieveSupersegment lo segmentHi state).nextState)
          (scan := scanSegment data lo segmentHi
            (sieveSupersegment lo segmentHi state).flags scan)
          (segments := segments + 1) hnextstate hnextfamily (by rfl)
        calc
          (runSegments data segmentHi hi
              (sieveSupersegment lo segmentHi state).nextState
              (scanSegment data lo segmentHi
                (sieveSupersegment lo segmentHi state).flags scan)
              (segments + 1)).scan =
              finish data
                (consumePrimes data
                  (scanSegment data lo segmentHi
                    (sieveSupersegment lo segmentHi state).flags scan)
                  (semanticRunPrimes segmentHi hi)) := htail
          _ = finish data
                (consumePrimes data
                  (consumePrimes data scan (semanticSegmentPrimes lo segmentHi))
                  (semanticRunPrimes segmentHi hi)) := by rw [hscan]
          _ = finish data
                (consumePrimes data scan
                  (semanticSegmentPrimes lo segmentHi ++
                    semanticRunPrimes segmentHi hi)) := by
                rw [consumePrimes_append]
      · rfl

theorem runChunk_scan_eq_consumePrimes (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    (runChunk data).scan =
      finish data (consumePrimes data (initialScanState data)
        (semanticRunPrimes data.ownedLo data.scanHi)) := by
  have hstate := initialChunk_all_wheel_valid data.ownedLo
  have hfamily := initialChunk_cursor_family data.ownedLo
  exact runSegments_scan_eq_consumePrimes (lo := data.ownedLo)
    (hi := data.scanHi) hlohi hbound data
    (initialChunkStrikeState data.ownedLo) (initialScanState data) 0
    hstate hfamily

end Gap6.Chunked
