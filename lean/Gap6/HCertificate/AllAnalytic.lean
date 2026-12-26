/- Ordinary analytic H join over the canonical R2 chunk array. -/
import Gap6.HCertificate.AnalyticChunk00
import Gap6.HCertificate.AnalyticChunk01
import Gap6.HCertificate.AnalyticChunk02
import Gap6.HCertificate.AnalyticChunk03
import Gap6.HCertificate.AnalyticChunk04
import Gap6.HCertificate.AnalyticChunk05
import Gap6.HCertificate.AnalyticChunk06
import Gap6.HCertificate.AnalyticChunk07
import Gap6.HCertificate.AnalyticChunk08
import Gap6.HCertificate.AnalyticChunk09
import Gap6.HCertificate.AnalyticChunk10
import Gap6.HCertificate.AnalyticChunk11
import Gap6.HCertificate.AnalyticChunk12
import Gap6.HCertificate.AnalyticChunk13
import Gap6.HCertificate.AnalyticChunk14
import Gap6.HCertificate.AnalyticChunk15
import Gap6.HCertificate.AnalyticChunk16
import Gap6.HCertificate.AnalyticChunk17
import Gap6.HCertificate.AnalyticChunk18
import Gap6.HCertificate.AnalyticChunk19
import Gap6.HCertificate.AnalyticChunk20
import Gap6.Chunked.R2Data
namespace Gap6.HCertificate

open Gap6
open Gap6.Chunked

theorem allAnalyticRows_checked :
    ∀ (i : Fin 21) (k : ℕ), k < (R2.chunkData i).analytic.size →
      analyticHCheck (R2.chunkData i).analytic[k]! = true := by
  intro i
  fin_cases i
  · exact analyticChunk00_checked
  · exact analyticChunk01_checked
  · exact analyticChunk02_checked
  · exact analyticChunk03_checked
  · exact analyticChunk04_checked
  · exact analyticChunk05_checked
  · exact analyticChunk06_checked
  · exact analyticChunk07_checked
  · exact analyticChunk08_checked
  · exact analyticChunk09_checked
  · exact analyticChunk10_checked
  · exact analyticChunk11_checked
  · exact analyticChunk12_checked
  · exact analyticChunk13_checked
  · exact analyticChunk14_checked
  · exact analyticChunk15_checked
  · exact analyticChunk16_checked
  · exact analyticChunk17_checked
  · exact analyticChunk18_checked
  · exact analyticChunk19_checked
  · exact analyticChunk20_checked

#print axioms allAnalyticRows_checked

end Gap6.HCertificate
