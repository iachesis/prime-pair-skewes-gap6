/- Ordinary direct-prior H join over the canonical R2 chunk array. -/
import Gap6.HCertificate.DirectChunk00
import Gap6.HCertificate.DirectChunk01
import Gap6.HCertificate.DirectChunk02
import Gap6.HCertificate.DirectChunk03
import Gap6.HCertificate.DirectChunk04
import Gap6.HCertificate.DirectChunk05
import Gap6.HCertificate.DirectChunk06
import Gap6.HCertificate.DirectChunk07
import Gap6.HCertificate.DirectChunk08
import Gap6.HCertificate.DirectChunk09
import Gap6.HCertificate.DirectChunk10
import Gap6.HCertificate.DirectChunk11
import Gap6.HCertificate.DirectChunk12
import Gap6.HCertificate.DirectChunk13
import Gap6.HCertificate.DirectChunk14
import Gap6.HCertificate.DirectChunk15
import Gap6.HCertificate.DirectChunk16
import Gap6.HCertificate.DirectChunk17
import Gap6.HCertificate.DirectChunk18
import Gap6.HCertificate.DirectChunk19
import Gap6.HCertificate.DirectChunk20
import Gap6.Chunked.R2Data
namespace Gap6.HCertificate

open Gap6
open Gap6.Chunked

set_option maxRecDepth 16384 in
theorem allDirectPriorRows_checked :
    ∀ (i : Fin 21) (k : ℕ), k < (R2.chunkData i).leaves.size →
      directPriorHCheckAt (R2.chunkData i) (R2.chunkOffset i) k = true := by
  intro i
  fin_cases i
  · intro k hk
    change k < 1165 at hk
    exact Chunked.directPriorHCheckSlice_row_check
      (data := Gap6.Execution.R2Prod.Generated.chunk0)
      (offset := 0) (lo := 0) (hi := 1165) (k := k)
      directChunk00_checked (by omega) hk
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk1,
        Gap6.Execution.R2Prod.Generated.chunk1Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk01_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk2,
        Gap6.Execution.R2Prod.Generated.chunk2Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk02_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk3,
        Gap6.Execution.R2Prod.Generated.chunk3Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk03_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk4,
        Gap6.Execution.R2Prod.Generated.chunk4Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk04_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk5,
        Gap6.Execution.R2Prod.Generated.chunk5Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk05_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk6,
        Gap6.Execution.R2Prod.Generated.chunk6Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk06_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk7,
        Gap6.Execution.R2Prod.Generated.chunk7Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk07_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk8,
        Gap6.Execution.R2Prod.Generated.chunk8Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk08_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk9,
        Gap6.Execution.R2Prod.Generated.chunk9Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk09_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk10,
        Gap6.Execution.R2Prod.Generated.chunk10Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk10_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk11,
        Gap6.Execution.R2Prod.Generated.chunk11Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk11_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk12,
        Gap6.Execution.R2Prod.Generated.chunk12Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk12_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk13,
        Gap6.Execution.R2Prod.Generated.chunk13Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk13_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk14,
        Gap6.Execution.R2Prod.Generated.chunk14Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk14_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk15,
        Gap6.Execution.R2Prod.Generated.chunk15Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk15_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk16,
        Gap6.Execution.R2Prod.Generated.chunk16Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk16_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk17,
        Gap6.Execution.R2Prod.Generated.chunk17Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk17_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R2Prod.Generated.chunk18,
        Gap6.Execution.R2Prod.Generated.chunk18Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk18_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 1024 := by
      simpa [R2.chunkData, Gap6.Execution.R1Prod.Generated.chunk19,
        Gap6.Execution.R1Prod.Generated.chunk19Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk19_checked
      (by omega) hkBound
  · intro k hk
    have hkBound : k < 325 := by
      simpa [R2.chunkData, Gap6.Execution.R1Prod.Generated.chunk20,
        Gap6.Execution.R1Prod.Generated.chunk20Leaves] using hk
    exact Chunked.directPriorHCheckSlice_row_check directChunk20_checked
      (by omega) hkBound

#print axioms allDirectPriorRows_checked

end Gap6.HCertificate
