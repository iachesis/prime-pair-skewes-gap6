import Gap6.DiscrepancySigns

namespace Gap6.Chunked

open Gap6

/-- Comparing the inclusive count with H at the leaf's only event
gives a strictly negative discrepancy. -/
theorem direct_prior_discrepancy_neg
    (i : Fin 21) (k : Fin (R2.chunkData i).leaves.size)
    (p : ℕ) (row : PrefixLeafResult)
    (hmode : (R2.chunkData i).leaves[k.val]!.mode =
      some (LeafMode.direct p))
    (hprior : p < 349018493647)
    (hpriorHi : p < (R2.chunkData i).priorHi)
    (hinterval : (R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
      p < (R2.chunkData i).leaves[k.val]!.hi)
    (hlookup : (R2.chunkData i).expected.toList[k.val]? = some row)
    (hglobal : GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k.val row) :
    D 6 p < 0 := by
  have hsemantic := HSemanticBridge.leaf_H_semantic hglobal hinterval
    (fun a ha _ _ => by rw [hmode] at ha; cases ha)
    (fun q hq hqp => by
      have heq : q = p := by rw [hmode] at hq; cases hq; rfl
      subst q
      exact HCertificate.allDirectPriorHBounds i k.val p row k.isLt
        hmode hprior hpriorHi hlookup hglobal)
  rcases hsemantic with h | h
  · obtain ⟨_, ha, _⟩ := h
    rw [hmode] at ha
    cases ha
  · obtain ⟨_, _, _, _, _, hsign⟩ := h
    exact discrepancy_negative_of_pairCount_lt_H p hsign

end Gap6.Chunked
