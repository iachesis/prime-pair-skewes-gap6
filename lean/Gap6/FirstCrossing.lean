import Gap6.PriorDiscrepancy
import Gap6.BlockIntegerNative

namespace Gap6

/-- Strict discrepancy negativity at every actual gap-six pair before the
candidate. -/
theorem gap6_all_prior_pair_discrepancies_neg :
    ∀ q < 349018493647, Pair 6 q → D 6 q < 0 :=
  gap6_all_prior_pair_discrepancies_neg_of_integer_coverage
    (Chunked.analyticEnvelopeNegativeM4Check_sound
      Chunked.analyticEnvelopeNegativeM4Check_checked)

/-- The exact first-crossing definition, with its inclusive count. -/
theorem gap6_first_crossing_with_count :
    FirstCrossingWithCount 6 349018493647 1416008996 := by
  apply first_crossing_with_count_of_prior_nonpos
  intro q hq hpair
  exact (gap6_all_prior_pair_discrepancies_neg q hq hpair).le

#print axioms gap6_all_prior_pair_discrepancies_neg
#print axioms gap6_first_crossing_with_count

end Gap6
