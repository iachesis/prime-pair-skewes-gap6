import Gap6.Chunked.R2.Chunk0
import Gap6.Chunked.R2.Chunk1
import Gap6.Chunked.R2.Chunk2
import Gap6.Chunked.R2.Chunk3
import Gap6.Chunked.R2.Chunk4
import Gap6.Chunked.R2.Chunk5
import Gap6.Chunked.R2.Chunk6
import Gap6.Chunked.R2.Chunk7
import Gap6.Chunked.R2.Chunk8
import Gap6.Chunked.R2.Chunk9
import Gap6.Chunked.R2.Chunk10
import Gap6.Chunked.R2.Chunk11
import Gap6.Chunked.R2.Chunk12
import Gap6.Chunked.R2.Chunk13
import Gap6.Chunked.R2.Chunk14
import Gap6.Chunked.R2.Chunk15
import Gap6.Chunked.R2.Chunk16
import Gap6.Chunked.R2.Chunk17
import Gap6.Chunked.R2.Chunk18
import Gap6.Chunked.R2.Chunk19
import Gap6.Chunked.R2.Chunk20

namespace Gap6.Chunked.R2

open Gap6

theorem boundary0 : pairCountLT 6 2 = 0 := pairCountLT_two

theorem boundary1 : pairCountLT 6 17179869186 = 89681189 := by
  rw [chunk0_count, boundary0]

theorem boundary2 : pairCountLT 6 34359738370 = 168758837 := by
  rw [chunk1_count, boundary1]

theorem boundary3 : pairCountLT 6 51539607554 = 244479062 := by
  rw [chunk2_count, boundary2]

theorem boundary4 : pairCountLT 6 68719476738 = 318143488 := by
  rw [chunk3_count, boundary3]

theorem boundary5 : pairCountLT 6 85899345922 = 390345446 := by
  rw [chunk4_count, boundary4]

theorem boundary6 : pairCountLT 6 103079215106 = 461387717 := by
  rw [chunk5_count, boundary5]

theorem boundary7 : pairCountLT 6 120259084290 = 531486837 := by
  rw [chunk6_count, boundary6]

theorem boundary8 : pairCountLT 6 137438953474 = 600813036 := by
  rw [chunk7_count, boundary7]

theorem boundary9 : pairCountLT 6 154618822658 = 669466846 := by
  rw [chunk8_count, boundary8]

theorem boundary10 : pairCountLT 6 171798691842 = 737518139 := by
  rw [chunk9_count, boundary9]

theorem boundary11 : pairCountLT 6 188978561026 = 805044219 := by
  rw [chunk10_count, boundary10]

theorem boundary12 : pairCountLT 6 206158430210 = 872114192 := by
  rw [chunk11_count, boundary11]

theorem boundary13 : pairCountLT 6 223338299394 = 938753927 := by
  rw [chunk12_count, boundary12]

theorem boundary14 : pairCountLT 6 240518168578 = 1004994837 := by
  rw [chunk13_count, boundary13]

theorem boundary15 : pairCountLT 6 257698037762 = 1070876307 := by
  rw [chunk14_count, boundary14]

theorem boundary16 : pairCountLT 6 274877906946 = 1136431888 := by
  rw [chunk15_count, boundary15]

theorem boundary17 : pairCountLT 6 292057776130 = 1201673555 := by
  rw [chunk16_count, boundary16]

theorem boundary18 : pairCountLT 6 309237645314 = 1266623858 := by
  rw [chunk17_count, boundary17]

theorem boundary19 : pairCountLT 6 326417514498 = 1331301243 := by
  rw [chunk18_count, boundary18]

theorem boundary20 : pairCountLT 6 343597383682 = 1395725663 := by
  rw [chunk19_count, boundary19]

theorem boundary21 : pairCountLT 6 349018493648 = 1416008996 := by
  rw [chunk20_count, boundary20]

end Gap6.Chunked.R2
