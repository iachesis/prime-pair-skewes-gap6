import Gap6.BlockMinimality
import Gap6.HCertificate.Golden

namespace Gap6.Chunked

open Gap6

/-- A canonical analytic leaf has negative discrepancy at every actual Pair
event once its exact integer Emax inequality is supplied. The numerical H
facts and event semantics are inherited from the enumeration and integral bounds. -/
theorem analytic_globalLeaf_count_lt_H
    (i : Fin 21) (k : Fin (R2.chunkData i).leaves.size)
    (row : PrefixLeafResult) (p : ℕ)
    (hglobal : GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k.val row)
    (hmode : (R2.chunkData i).leaves[k.val]!.mode = some LeafMode.analytic)
    (hinterval : (R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
      p < (R2.chunkData i).leaves[k.val]!.hi)
    (hpair : Pair 6 p)
    (hnegative : ∀ (a : ℕ) (E : ℤ),
      a < (R2.chunkData i).analytic.size →
      AnalyticRowSpec (R2.chunkData i).leaves[k.val]!
        (R2.chunkData i).analytic[a]! →
      row.emax = some E →
      (envelopeScale : ℤ) *
        (((R2.chunkOffset i + row.prefixBefore : ℕ) : ℤ)) -
        ((R2.chunkData i).analytic[a]!.L : ℤ) + E < 0) :
    (pairCount 6 p : ℝ) < H (p : ℝ) := by
  obtain ⟨a, events, ha, hspec, hevents, _, _, hmax⟩ :=
    globalLeafFact_analytic hglobal hmode
  have hmem : p ∈ events :=
    hevents.2.1 p hinterval.1 hinterval.2 hpair
  obtain ⟨before, after, hrank⟩ := List.mem_iff_append.mp hmem
  have hvalue :
      intEnvelope (R2.chunkData i).analytic[a]!.M
        (R2.chunkData i).leaves[k.val]!.lo (before.length + 1) p ∈
      oneBasedEnvelopeValues (R2.chunkData i).analytic[a]!.M
        (R2.chunkData i).leaves[k.val]!.lo events :=
    intEnvelope_mem_oneBasedEnvelopeValues hrank rfl
  have hsome : ∃ E : ℤ, row.emax = some E := by
    cases hem : row.emax with
    | none =>
        have hnil := hmax.1.mp hem
        rw [hnil] at hvalue
        simp at hvalue
    | some E => exact ⟨E, rfl⟩
  obtain ⟨E, hE⟩ := hsome
  have hprefix : pairCountLT 6 (R2.chunkData i).leaves[k.val]!.lo =
      R2.chunkOffset i + row.prefixBefore := by
    have hrowLo : row.lo = (R2.chunkData i).leaves[k.val]!.lo := by
      obtain ⟨_, _, _, _, _, hr, _⟩ := hglobal
      exact (leafResultSemantic_shape hr).1
    rw [← hrowLo]
    exact (globalLeafFact_count hglobal).1
  have howned : 2 ≤ (R2.chunkData i).ownedLo := by
    rw [(R2.chunk_bounds i).1]
    dsimp [R2.chunkLo]
    omega
  have hlo : 2 ≤ (R2.chunkData i).leaves[k.val]!.lo :=
    le_trans howned (checked_leaf_bounds (R2.chunk_checked i) k).1
  have hbounds := HCertificate.allAnalyticHBounds i a ha
  have hL : ((R2.chunkData i).analytic[a]!.L : ℝ) / envelopeScale ≤
      H ((R2.chunkData i).leaves[k.val]!.lo : ℝ) := by
    simpa only [hspec.2.1] using hbounds.1
  have hM : ((R2.chunkData i).analytic[a]!.M : ℝ) / envelopeScale ≤
      hSlope ((R2.chunkData i).leaves[k.val]!.hi : ℝ) := by
    simpa only [hspec.2.2.1] using hbounds.2
  have hmaxSome : ExactListMaximum
      (oneBasedEnvelopeValues (R2.chunkData i).analytic[a]!.M
        (R2.chunkData i).leaves[k.val]!.lo events) (some E) := by
    simpa only [hE] using hmax
  exact analytic_block_event_count_lt_H hlo hinterval.1 hinterval.2
    hevents hprefix hrank rfl hmaxSome hL hM
    (hnegative a E ha hspec hE)

#print axioms analytic_globalLeaf_count_lt_H

end Gap6.Chunked
