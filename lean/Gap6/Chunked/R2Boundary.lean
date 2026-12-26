import Gap6.Chunked.R2.Chunk20
import Gap6.Chunked.R2LastTwoLemmas

namespace Gap6.Chunked.R2

open Gap6

theorem last_two :
    Pair 6 349018493563 ∧ Pair 6 349018493647 ∧
    349018493563 < 349018493647 ∧
    ∀ p, 349018493563 < p → p < 349018493647 → ¬ Pair 6 p := by
  have h := checked_last_two chunk20_semantic
    (previous := 349018493563) (last := 349018493647) rfl rfl
  exact h

theorem preceding_pair : Pair 6 349018493563 := last_two.1
theorem candidate_pair : Pair 6 349018493647 := last_two.2.1
theorem no_intermediate_pair :
    ∀ p, 349018493563 < p → p < 349018493647 → ¬ Pair 6 p := last_two.2.2.2

end Gap6.Chunked.R2
