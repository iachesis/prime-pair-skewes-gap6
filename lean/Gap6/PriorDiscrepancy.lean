import Gap6.BlockAnalyticLeaf
import Gap6.BlockIntegerCoverage
import Gap6.BlockDirectLeaf

namespace Gap6

open Chunked

/-- Every actual Pair in a canonical analytic leaf has strictly negative
discrepancy once the ordinary finite integer gate covers its analytic row. -/
theorem analytic_prior_discrepancy_neg
    (hcoverage : ∀ (i : Fin 21) (a : ℕ),
      a < (Chunked.R2.chunkData i).analytic.size →
      Chunked.analyticEnvelopeNegativeAt (Chunked.R2.chunkData i)
        (Chunked.R2.chunkOffset i) a = true)
    (i : Fin 21) (k : Fin (Chunked.R2.chunkData i).leaves.size)
    (row : PrefixLeafResult) (p : ℕ)
    (hglobal : Chunked.GlobalLeafFact (Chunked.R2.chunkData i)
      (Chunked.R2.chunkOffset i) k.val row)
    (hmode : (Chunked.R2.chunkData i).leaves[k.val]!.mode =
      some LeafMode.analytic)
    (hinterval : (Chunked.R2.chunkData i).leaves[k.val]!.lo ≤ p ∧
      p < (Chunked.R2.chunkData i).leaves[k.val]!.hi)
    (hpair : Pair 6 p)
    (hlookup : (Chunked.R2.chunkData i).expected.toList[k.val]? = some row) :
    D 6 p < 0 := by
  have hbound := Chunked.analytic_globalLeaf_count_lt_H i k row p
    hglobal hmode hinterval hpair (by
      intro a E ha hspec hem
      exact Chunked.analyticEnvelopeNegativeAt_global_leaf_sound
        (hcoverage i a ha) hglobal hmode ha hspec
        (Chunked.R2.chunk_checked i) hlookup hem)
  exact discrepancy_negative_of_pairCount_lt_H p hbound

/-- Strict prior negativity from the unique leaf owners, the
H facts, and the canonical integer gate for every analytic row. -/
theorem gap6_all_prior_pair_discrepancies_neg_of_integer_coverage
    (hcoverage : ∀ (i : Fin 21) (a : ℕ),
      a < (Chunked.R2.chunkData i).analytic.size →
      Chunked.analyticEnvelopeNegativeAt (Chunked.R2.chunkData i)
        (Chunked.R2.chunkOffset i) a = true) :
    ∀ q < 349018493647, Pair 6 q → D 6 q < 0 := by
  intro q hq hpair
  have hq2 : 2 ≤ q := hpair.1.two_le
  obtain ⟨_, i, k, row, hinterval, hbounded, hlookup, hglobal, hbranch⟩ :=
    HCertificate.milestone3_H_certificate.1 q ⟨hq2, hq⟩
  rcases hbranch with ⟨a, hmode, _, _⟩ | ⟨p, hmode, hpeq, _, _, _⟩
  · exact analytic_prior_discrepancy_neg hcoverage i k row q
      hglobal hmode hinterval hpair hlookup
  · subst p
    have hpriorHi : q < (Chunked.R2.chunkData i).priorHi := by
      have howned := (Chunked.checked_leaf_bounds
        (Chunked.R2.chunk_checked i) k).2
      have hmin : (Chunked.R2.chunkData i).leaves[k.val]!.hi ≤
          min 349018493647 (Chunked.R2.chunkHi i) := by
        apply Nat.le_min.mpr
        constructor
        · exact hbounded
        · calc
            (Chunked.R2.chunkData i).leaves[k.val]!.hi ≤
                (Chunked.R2.chunkData i).ownedHi := howned
            _ = Chunked.R2.chunkHi i := (Chunked.R2.chunk_bounds i).2.1
      rw [(Chunked.R2.chunk_bounds i).2.2.1]
      exact lt_of_lt_of_le hinterval.2 hmin
    exact Chunked.direct_prior_discrepancy_neg i k q row
      hmode hq hpriorHi hinterval hlookup hglobal

end Gap6
