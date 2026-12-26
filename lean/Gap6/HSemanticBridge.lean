import Gap6.Chunked.R2PriorLeaves
import Gap6.HSemanticLeaf

namespace Gap6.HSemanticBridge

open Gap6
open Gap6.Chunked

private def candidate : ℕ := 349018493647

/-- Every prior event has its unique leaf index and the H
facts for the owner's canonical analytic or direct leaf. The leaf-level case
analysis is proved separately in HSemanticLeaf. -/
theorem prior_event_semantic_certificate
    (hAnalytic : ∀ (i : Fin 21) (k a : ℕ),
      (R2.chunkData i).leaves[k]!.mode = some LeafMode.analytic →
      a < (R2.chunkData i).analytic.size →
      AnalyticRowSpec (R2.chunkData i).leaves[k]!
        (R2.chunkData i).analytic[a]! →
      AnalyticHBounds (R2.chunkData i).analytic[a]!)
    (hDirect : ∀ (i : Fin 21) (k p : ℕ) (row : PrefixLeafResult),
      k < (R2.chunkData i).leaves.size →
      (R2.chunkData i).leaves[k]!.mode = some (LeafMode.direct p) →
      p < candidate →
      p < (R2.chunkData i).priorHi →
      (R2.chunkData i).expected.toList[k]? = some row →
      GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k row →
      row.eventCount = 1 ∧
        ((R2.chunkOffset i + row.prefixBefore + 1 : ℕ) : ℝ) < H (p : ℝ))
    (p : ℕ) (hp : 2 ≤ p ∧ p < candidate) :
    (∃! i : Fin 21, ∃! k : Fin (R2.chunkData i).leaves.size,
      ((R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
        p < (R2.chunkData i).leaves[k.val]!.hi) ∧
      (R2.chunkData i).leaves[k.val]!.hi ≤ 349018493647) ∧
      ∃ (i : Fin 21) (k : Fin (R2.chunkData i).leaves.size)
        (row : PrefixLeafResult),
        ((R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
          p < (R2.chunkData i).leaves[k.val]!.hi) ∧
        (R2.chunkData i).leaves[k.val]!.hi ≤ candidate ∧
        (R2.chunkData i).expected.toList[k.val]? = some row ∧
        GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k.val row ∧
        ((∃ a : ℕ, (R2.chunkData i).leaves[k.val]!.mode =
            some LeafMode.analytic ∧
            AnalyticRowSpec (R2.chunkData i).leaves[k.val]!
              (R2.chunkData i).analytic[a]! ∧
            AnalyticHBounds (R2.chunkData i).analytic[a]!) ∨
          ∃ q : ℕ, (R2.chunkData i).leaves[k.val]!.mode =
              some (LeafMode.direct q) ∧
            q = p ∧ row.eventCount = 1 ∧ Pair 6 p ∧
            (pairCount 6 p : ℝ) < H (p : ℝ)) := by
  have hown := R2.complete_prior_leaf_ownership p hp
  have hownCopy := hown
  obtain ⟨i, hi, _⟩ := hownCopy
  obtain ⟨k, hk, _⟩ := hi
  obtain ⟨hinterval, hbounded⟩ := hk
  obtain ⟨row, hlookup, hglobal⟩ :=
    R2.global_leaf i k.val k.isLt
  have hprior : p < (R2.chunkData i).priorHi := by
    have howned := (checked_leaf_bounds (R2.chunk_checked i) k).2
    have hmin : (R2.chunkData i).leaves[k.val]!.hi ≤
        min candidate (R2.chunkHi i) := by
      apply Nat.le_min.mpr
      constructor
      · exact hbounded
      · calc
          (R2.chunkData i).leaves[k.val]!.hi ≤
              (R2.chunkData i).ownedHi := howned
          _ = R2.chunkHi i := (R2.chunk_bounds i).2.1
    rw [(R2.chunk_bounds i).2.2.1]
    exact lt_of_lt_of_le hinterval.2 hmin
  refine ⟨hown, i, k, row, hinterval, hbounded, hlookup, hglobal, ?_⟩
  exact leaf_H_semantic hglobal hinterval
    (fun a hmode ha hspec => hAnalytic i k.val a hmode ha hspec)
    (fun q hmode hqeq =>
      hDirect i k.val q row k.isLt hmode
        (by rw [hqeq]; exact hp.2)
        (by rw [hqeq]; exact hprior)
        hlookup hglobal)

/-- The candidate's H bound is compared with the exact count. -/
theorem candidate_positive_sign
    (hCandidate : H (349018493647 : ℝ) < (1416008996 : ℝ)) :
    H (349018493647 : ℝ) < (pairCount 6 349018493647 : ℝ) := by
  rw [R2.pairCount_at_candidate]
  exact hCandidate

/-- The candidate remains the final prefix leaf. -/
theorem candidate_global_leaf :
    ∃ row,
      (R2.chunkData R2.finalChunk).expected.toList[R2.candidateLeaf.val]? =
        some row ∧
      GlobalLeafFact (R2.chunkData R2.finalChunk)
        (R2.chunkOffset R2.finalChunk) R2.candidateLeaf.val row :=
  R2.global_leaf R2.finalChunk R2.candidateLeaf.val R2.candidateLeaf.isLt

#print axioms prior_event_semantic_certificate
#print axioms candidate_positive_sign
#print axioms candidate_global_leaf

end Gap6.HSemanticBridge
