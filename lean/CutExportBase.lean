import RelabelReturn
import LeadingCheck
import CertificateSoundness

/-! SOURCE ONLY exporter base: numeric payload records, never assumed targets. -/
namespace SixBirdsQGGR.CutPartition.Exported
structure LeadingRecord where
  exponent : ℕ
  leftCoefficient : ℕ
  rightCoefficient : ℕ
  deriving DecidableEq, Repr
end SixBirdsQGGR.CutPartition.Exported
