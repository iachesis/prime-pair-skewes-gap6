import Gap6.Coefficients
import Gap6.HCalculus
import Gap6.HCertificate.Golden
import Gap6.Chunked.R2GlobalClosure

namespace Gap6

/-- A strict upper bound on the inclusive pair count gives a negative
discrepancy at the same point. -/
theorem discrepancy_negative_of_pairCount_lt_H (p : ℕ)
    (h : (pairCount 6 p : ℝ) < H (p : ℝ)) :
    D 6 p < 0 := by
  change (pairCount 6 p : ℝ) - C 6 * li2 (p : ℝ) < 0
  change (pairCount 6 p : ℝ) < C 6 * li2 (p : ℝ) at h
  exact sub_neg.mpr h

/-- A strict lower bound on the inclusive pair count gives a positive
discrepancy at the same point. -/
theorem discrepancy_positive_of_H_lt_pairCount (p : ℕ)
    (h : H (p : ℝ) < (pairCount 6 p : ℝ)) :
    D 6 p > 0 := by
  change 0 < (pairCount 6 p : ℝ) - C 6 * li2 (p : ℝ)
  change C 6 * li2 (p : ℝ) < (pairCount 6 p : ℝ) at h
  exact sub_pos.mpr h

theorem gap6_candidate_discrepancy_positive :
    D 6 349018493647 > 0 := by
  have hCandidate := HCertificate.milestone3_H_certificate
  exact discrepancy_positive_of_H_lt_pairCount 349018493647 hCandidate.2.1

/-- Package the candidate event and count with a strict-prior
discrepancy theorem into the exact first-crossing statement. -/
theorem first_crossing_with_count_of_prior_nonpos
    (hprior : ∀ q : ℕ, q < 349018493647 → Pair 6 q → D 6 q ≤ 0) :
    FirstCrossingWithCount 6 349018493647 1416008996 := by
  refine ⟨?_, Chunked.R2.pairCount_at_candidate⟩
  refine ⟨Chunked.R2.candidate_pair, gap6_candidate_discrepancy_positive, ?_⟩
  exact hprior

#print axioms gap6_candidate_discrepancy_positive
#print axioms first_crossing_with_count_of_prior_nonpos

end Gap6
