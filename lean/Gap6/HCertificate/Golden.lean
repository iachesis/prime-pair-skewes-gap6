import Gap6.HCertificate.AllChunks
import Gap6.HCandidateCheck
import Gap6.HCoefficientGolden
import Gap6.HSemanticBridge

namespace Gap6.HCertificate

open Gap6
open Gap6.Chunked

/-- Every canonical analytic row has the H value and slope facts required by
the leaf contract. The coefficient premise is the formally refined
coefficient theorem. -/
theorem allAnalyticHBounds (i : Fin 21) (a : ℕ)
    (ha : a < (R2.chunkData i).analytic.size) :
    HSemanticBridge.AnalyticHBounds (R2.chunkData i).analytic[a]! := by
  exact analyticHCheck_sound hCoefficientDyadic_sound
    (allAnalyticRows_checked i a ha)

/-- Each earlier direct leaf contains one event. Its inclusive count
is less than H at that event. The lookup uses the corresponding global row. -/
theorem allDirectPriorHBounds (i : Fin 21) (k p : ℕ)
    (row : PrefixLeafResult)
    (hk : k < (R2.chunkData i).leaves.size)
    (hmode : (R2.chunkData i).leaves[k]!.mode = some (LeafMode.direct p))
    (_hp : p < 349018493647)
    (hprior : p < (R2.chunkData i).priorHi)
    (hlookup : (R2.chunkData i).expected.toList[k]? = some row)
    (_hglobal : GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k row) :
    row.eventCount = 1 ∧
      ((R2.chunkOffset i + row.prefixBefore + 1 : ℕ) : ℝ) < H (p : ℝ) := by
  obtain ⟨hidx, hrow⟩ := List.getElem?_eq_some_iff.mp hlookup
  have he : k < (R2.chunkData i).expected.size := by
    simpa only [Array.length_toList] using hidx
  have hrowArray : row = (R2.chunkData i).expected[k] := by
    calc
      row = (R2.chunkData i).expected.toList[k] := hrow.symm
      _ = (R2.chunkData i).expected[k] := Array.getElem_toList hidx
  subst row
  have hcheck := allDirectPriorRows_checked i k hk
  have hsound := directPriorHCheckAt_sound hCoefficientDyadic_sound
    hcheck hk he hmode hprior
  exact ⟨hsound.1, hsound.2.2.2⟩

/-- The single reusable semantic H certificate, attached to the
unique prior leaf owner and candidate count. -/
theorem milestone3_H_certificate :
    (∀ p : ℕ, 2 ≤ p ∧ p < 349018493647 →
      (∃! i : Fin 21, ∃! k : Fin (R2.chunkData i).leaves.size,
        ((R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
          p < (R2.chunkData i).leaves[k.val]!.hi) ∧
        (R2.chunkData i).leaves[k.val]!.hi ≤ 349018493647) ∧
      ∃ (i : Fin 21) (k : Fin (R2.chunkData i).leaves.size)
        (row : PrefixLeafResult),
        ((R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
          p < (R2.chunkData i).leaves[k.val]!.hi) ∧
        (R2.chunkData i).leaves[k.val]!.hi ≤ 349018493647 ∧
        (R2.chunkData i).expected.toList[k.val]? = some row ∧
        GlobalLeafFact (R2.chunkData i) (R2.chunkOffset i) k.val row ∧
        ((∃ a : ℕ, (R2.chunkData i).leaves[k.val]!.mode =
            some LeafMode.analytic ∧
            AnalyticRowSpec (R2.chunkData i).leaves[k.val]!
              (R2.chunkData i).analytic[a]! ∧
            HSemanticBridge.AnalyticHBounds (R2.chunkData i).analytic[a]!) ∨
          ∃ q : ℕ, (R2.chunkData i).leaves[k.val]!.mode =
              some (LeafMode.direct q) ∧
            q = p ∧ row.eventCount = 1 ∧ Pair 6 p ∧
            (pairCount 6 p : ℝ) < H (p : ℝ))) ∧
      H (349018493647 : ℝ) < (pairCount 6 349018493647 : ℝ) ∧
      (∃ row,
        (R2.chunkData R2.finalChunk).expected.toList[R2.candidateLeaf.val]? =
          some row ∧
        GlobalLeafFact (R2.chunkData R2.finalChunk)
          (R2.chunkOffset R2.finalChunk) R2.candidateLeaf.val row) := by
  refine ⟨?_, ?_, HSemanticBridge.candidate_global_leaf⟩
  · intro p hp
    exact HSemanticBridge.prior_event_semantic_certificate
      (fun i k a _ ha _ => allAnalyticHBounds i a ha)
      allDirectPriorHBounds p hp
  · apply HSemanticBridge.candidate_positive_sign
    simpa [hCandidatePoint, hCandidateCount] using
      (candidateHCheck_sound hCoefficientDyadic_sound candidateHCheck_true)

#print axioms allAnalyticHBounds
#print axioms allDirectPriorHBounds
#print axioms milestone3_H_certificate

end Gap6.HCertificate
