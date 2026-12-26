import Gap6.Chunked.R2Data

namespace Gap6.Chunked.R2

open Gap6

theorem complete_ownership (p : ℕ) :
    (2 ≤ p ∧ p < 349018493648) ↔
      ∃! i : Fin 21, (chunkData i).ownedLo ≤ p ∧ p < (chunkData i).ownedHi := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn : (p - 2) / 17179869184 < 21 := by omega
    let i : Fin 21 := ⟨(p - 2) / 17179869184, hn⟩
    refine ⟨i, ?_, ?_⟩
    · change (chunkData i).ownedLo ≤ p ∧ p < (chunkData i).ownedHi
      rw [(chunk_bounds i).1, (chunk_bounds i).2.1]
      dsimp only [chunkLo, chunkHi, i]
      omega
    · intro j hj
      apply Fin.ext
      rw [(chunk_bounds j).1, (chunk_bounds j).2.1] at hj
      dsimp only [chunkLo, chunkHi] at hj
      change j.val = (p - 2) / 17179869184
      omega
  · rintro ⟨i, hi, _⟩
    rw [(chunk_bounds i).1, (chunk_bounds i).2.1] at hi
    dsimp only [chunkLo, chunkHi] at hi
    omega

theorem chunks_contiguous (i j : Fin 21) (hnext : j.val = i.val + 1) :
    (chunkData i).ownedHi = (chunkData j).ownedLo := by
  rw [(chunk_bounds i).2.1, (chunk_bounds j).1]
  have hj := j.isLt
  dsimp only [chunkLo, chunkHi]
  omega

theorem chunks_disjoint (i j : Fin 21) (hne : i ≠ j) (p : ℕ)
    (hi : (chunkData i).ownedLo ≤ p ∧ p < (chunkData i).ownedHi) :
    ¬ ((chunkData j).ownedLo ≤ p ∧ p < (chunkData j).ownedHi) := by
  intro hj
  have hdomain : 2 ≤ p ∧ p < 349018493648 := by
    rw [(chunk_bounds i).1, (chunk_bounds i).2.1] at hi
    dsimp only [chunkLo, chunkHi] at hi
    omega
  obtain ⟨owner, _, hu⟩ := (complete_ownership p).mp hdomain
  exact hne ((hu i hi).trans (hu j hj).symm)

end Gap6.Chunked.R2
