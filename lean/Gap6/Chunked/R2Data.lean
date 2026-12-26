import Gap6.Chunked.R2Counts
import Mathlib.Tactic.FinCases

namespace Gap6.Chunked.R2

open Gap6

def chunkData (i : Fin 21) : ChunkData :=
  match i.val with
  | 0 => Gap6.Execution.R2Prod.Generated.chunk0
  | 1 => Gap6.Execution.R2Prod.Generated.chunk1
  | 2 => Gap6.Execution.R2Prod.Generated.chunk2
  | 3 => Gap6.Execution.R2Prod.Generated.chunk3
  | 4 => Gap6.Execution.R2Prod.Generated.chunk4
  | 5 => Gap6.Execution.R2Prod.Generated.chunk5
  | 6 => Gap6.Execution.R2Prod.Generated.chunk6
  | 7 => Gap6.Execution.R2Prod.Generated.chunk7
  | 8 => Gap6.Execution.R2Prod.Generated.chunk8
  | 9 => Gap6.Execution.R2Prod.Generated.chunk9
  | 10 => Gap6.Execution.R2Prod.Generated.chunk10
  | 11 => Gap6.Execution.R2Prod.Generated.chunk11
  | 12 => Gap6.Execution.R2Prod.Generated.chunk12
  | 13 => Gap6.Execution.R2Prod.Generated.chunk13
  | 14 => Gap6.Execution.R2Prod.Generated.chunk14
  | 15 => Gap6.Execution.R2Prod.Generated.chunk15
  | 16 => Gap6.Execution.R2Prod.Generated.chunk16
  | 17 => Gap6.Execution.R2Prod.Generated.chunk17
  | 18 => Gap6.Execution.R2Prod.Generated.chunk18
  | 19 => Gap6.Execution.R1Prod.Generated.chunk19
  | _ => Gap6.Execution.R1Prod.Generated.chunk20

def chunkOffset (i : Fin 21) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 89681189
  | 2 => 168758837
  | 3 => 244479062
  | 4 => 318143488
  | 5 => 390345446
  | 6 => 461387717
  | 7 => 531486837
  | 8 => 600813036
  | 9 => 669466846
  | 10 => 737518139
  | 11 => 805044219
  | 12 => 872114192
  | 13 => 938753927
  | 14 => 1004994837
  | 15 => 1070876307
  | 16 => 1136431888
  | 17 => 1201673555
  | 18 => 1266623858
  | 19 => 1331301243
  | _ => 1395725663

def chunkLo (i : Fin 21) : ℕ := 2 + i.val * 17179869184
def chunkHi (i : Fin 21) : ℕ := min 349018493648 (2 + (i.val + 1) * 17179869184)

theorem chunk_checked (i : Fin 21) : CheckedChunkRunSemantic (chunkData i) := by
  fin_cases i
  · exact chunk0_semantic
  · exact chunk1_semantic
  · exact chunk2_semantic
  · exact chunk3_semantic
  · exact chunk4_semantic
  · exact chunk5_semantic
  · exact chunk6_semantic
  · exact chunk7_semantic
  · exact chunk8_semantic
  · exact chunk9_semantic
  · exact chunk10_semantic
  · exact chunk11_semantic
  · exact chunk12_semantic
  · exact chunk13_semantic
  · exact chunk14_semantic
  · exact chunk15_semantic
  · exact chunk16_semantic
  · exact chunk17_semantic
  · exact chunk18_semantic
  · exact chunk19_semantic
  · exact chunk20_semantic

theorem chunk_bounds (i : Fin 21) :
    (chunkData i).ownedLo = chunkLo i ∧ (chunkData i).ownedHi = chunkHi i ∧
    (chunkData i).priorHi = min 349018493647 (chunkHi i) ∧ (chunkData i).id = i.val := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem chunk_offset (i : Fin 21) :
    pairCountLT 6 (chunkData i).ownedLo = chunkOffset i := by
  fin_cases i
  · have hlo : (chunkData ⟨0, by decide⟩).ownedLo = 2 := rfl
    rw [hlo]
    exact boundary0
  · have hlo : (chunkData ⟨1, by decide⟩).ownedLo = 17179869186 := rfl
    rw [hlo]
    exact boundary1
  · have hlo : (chunkData ⟨2, by decide⟩).ownedLo = 34359738370 := rfl
    rw [hlo]
    exact boundary2
  · have hlo : (chunkData ⟨3, by decide⟩).ownedLo = 51539607554 := rfl
    rw [hlo]
    exact boundary3
  · have hlo : (chunkData ⟨4, by decide⟩).ownedLo = 68719476738 := rfl
    rw [hlo]
    exact boundary4
  · have hlo : (chunkData ⟨5, by decide⟩).ownedLo = 85899345922 := rfl
    rw [hlo]
    exact boundary5
  · have hlo : (chunkData ⟨6, by decide⟩).ownedLo = 103079215106 := rfl
    rw [hlo]
    exact boundary6
  · have hlo : (chunkData ⟨7, by decide⟩).ownedLo = 120259084290 := rfl
    rw [hlo]
    exact boundary7
  · have hlo : (chunkData ⟨8, by decide⟩).ownedLo = 137438953474 := rfl
    rw [hlo]
    exact boundary8
  · have hlo : (chunkData ⟨9, by decide⟩).ownedLo = 154618822658 := rfl
    rw [hlo]
    exact boundary9
  · have hlo : (chunkData ⟨10, by decide⟩).ownedLo = 171798691842 := rfl
    rw [hlo]
    exact boundary10
  · have hlo : (chunkData ⟨11, by decide⟩).ownedLo = 188978561026 := rfl
    rw [hlo]
    exact boundary11
  · have hlo : (chunkData ⟨12, by decide⟩).ownedLo = 206158430210 := rfl
    rw [hlo]
    exact boundary12
  · have hlo : (chunkData ⟨13, by decide⟩).ownedLo = 223338299394 := rfl
    rw [hlo]
    exact boundary13
  · have hlo : (chunkData ⟨14, by decide⟩).ownedLo = 240518168578 := rfl
    rw [hlo]
    exact boundary14
  · have hlo : (chunkData ⟨15, by decide⟩).ownedLo = 257698037762 := rfl
    rw [hlo]
    exact boundary15
  · have hlo : (chunkData ⟨16, by decide⟩).ownedLo = 274877906946 := rfl
    rw [hlo]
    exact boundary16
  · have hlo : (chunkData ⟨17, by decide⟩).ownedLo = 292057776130 := rfl
    rw [hlo]
    exact boundary17
  · have hlo : (chunkData ⟨18, by decide⟩).ownedLo = 309237645314 := rfl
    rw [hlo]
    exact boundary18
  · have hlo : (chunkData ⟨19, by decide⟩).ownedLo = 326417514498 := rfl
    rw [hlo]
    exact boundary19
  · have hlo : (chunkData ⟨20, by decide⟩).ownedLo = 343597383682 := rfl
    rw [hlo]
    exact boundary20

end Gap6.Chunked.R2
