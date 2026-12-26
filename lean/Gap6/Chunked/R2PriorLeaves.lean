import Gap6.Chunked.R2GlobalClosure

namespace Gap6.Chunked.R2

open Gap6

def finalChunk : Fin 21 := ⟨20, by decide⟩

-- Only these two finite metadata projections traverse the 325-entry leaf array.
-- No event stream, primality predicate or count is evaluated.
set_option maxRecDepth 4096 in
theorem final_leaf_count : (chunkData finalChunk).leaves.size = 325 := rfl

def candidateLeaf : Fin (chunkData finalChunk).leaves.size :=
  ⟨324, by rw [final_leaf_count]; decide⟩

set_option maxRecDepth 4096 in
theorem candidate_leaf_shape :
    (chunkData finalChunk).leaves[candidateLeaf.val]!.lo = 349018493647 ∧
    (chunkData finalChunk).leaves[candidateLeaf.val]!.hi = 349018493648 ∧
    (chunkData finalChunk).leaves[candidateLeaf.val]!.mode =
      some (LeafMode.direct 349018493647) := ⟨rfl, rfl, rfl⟩

theorem prior_leaf_bounded (i : Fin 21) (k : Fin (chunkData i).leaves.size)
    (hlo : (chunkData i).leaves[k.val]!.lo < 349018493647) :
    (chunkData i).leaves[k.val]!.hi ≤ 349018493647 := by
  by_contra hhi
  have hleaf : (chunkData i).leaves[k.val]!.lo ≤ 349018493647 ∧
      349018493647 < (chunkData i).leaves[k.val]!.hi := ⟨hlo.le, by omega⟩
  have hb := checked_leaf_bounds (chunk_checked i) k
  have hown : (chunkData i).ownedLo ≤ 349018493647 ∧
      349018493647 < (chunkData i).ownedHi :=
    ⟨le_trans hb.1 hleaf.1, lt_of_lt_of_le hleaf.2 hb.2⟩
  have hfinal : (chunkData finalChunk).ownedLo ≤ 349018493647 ∧
      349018493647 < (chunkData finalChunk).ownedHi := by decide
  have heq : i = finalChunk := by
    by_contra hn
    exact chunks_disjoint i finalChunk hn 349018493647 hown hfinal
  subst i
  obtain ⟨owner, _, hu⟩ := checked_leaf_ownership (chunk_checked finalChunk)
    349018493647 hfinal.1 hfinal.2
  have hcandidate : (chunkData finalChunk).leaves[candidateLeaf.val]!.lo ≤ 349018493647 ∧
      349018493647 < (chunkData finalChunk).leaves[candidateLeaf.val]!.hi := by
    rw [candidate_leaf_shape.1, candidate_leaf_shape.2.1]
    decide
  have hk : k = candidateLeaf := (hu k hleaf).trans (hu candidateLeaf hcandidate).symm
  rw [hk, candidate_leaf_shape.1] at hlo
  exact Nat.lt_irrefl _ hlo

/-- Exact unique leaf coverage of the prior domain, with the candidate excluded
from every prior leaf interval. -/
theorem complete_prior_leaf_ownership (p : ℕ) (hp : 2 ≤ p ∧ p < 349018493647) :
    ∃! i : Fin 21, ∃! k : Fin (chunkData i).leaves.size,
      ((chunkData i).leaves[k.val]!.lo ≤ p ∧ p < (chunkData i).leaves[k.val]!.hi) ∧
      (chunkData i).leaves[k.val]!.hi ≤ 349018493647 := by
  obtain ⟨i, hi, hu⟩ := complete_leaf_ownership p ⟨hp.1, by omega⟩
  obtain ⟨k, hk, huk⟩ := hi
  refine ⟨i, ⟨k, ⟨hk, prior_leaf_bounded i k (lt_of_le_of_lt hk.1 hp.2)⟩,
    fun j hj => huk j hj.1⟩, ?_⟩
  intro j hj
  obtain ⟨l, hl, _⟩ := hj
  have hb := checked_leaf_bounds (chunk_checked j) l
  exact hu j (checked_leaf_ownership (chunk_checked j) p
    (le_trans hb.1 hl.1.1) (lt_of_lt_of_le hl.1.2 hb.2))

end Gap6.Chunked.R2
