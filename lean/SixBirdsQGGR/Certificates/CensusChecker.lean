import SixBirdsQGGR.Certificates.CensusInputs
import CertificateSoundness
import LeadingCheck
import RelabelReturn
import SixBirdsQGGR.Cuts.NormalizedRatio

/-! SOURCE ONLY owning interface to the checked finite certificate laws.
The data certificate contains natural counts; Boolean success is a premise,
not the mathematical conclusion. Full source graph and faithful casts remain. -/
noncomputable section
namespace SixBirdsQGGR.CutPartition.CanonicalCertificates
open Codes

theorem checkRaw_sound {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate)
    (hc : checkRaw G left right mask c = true) :
    polynomial G.graph (terminals t i) (region mask) left.get ≠
      polynomial G.graph (terminals t i) (region mask) right.get := by
  apply Codes.checkRaw_sound
  all_goals assumption

theorem checkNormalized_sound {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate)
    (hc : checkNormalized G left right mask c = true) :
    Ratio.normalized G.graph (terminals t i) (region mask) left.get ≠
      Ratio.normalized G.graph (terminals t i) (region mask) right.get := by
  apply Codes.checkNormalized_sound
  all_goals assumption

theorem checkNormalized_same_reject {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (c : CoefficientCertificate) :
    checkNormalized G weights weights mask c = false := by
  apply Codes.checkNormalized_same_reject
  all_goals assumption

theorem checkNormalized_empty_reject {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (c : CoefficientCertificate) :
    checkNormalized G left right (fun _ => false) c = false := by
  apply Codes.checkNormalized_empty_reject
  all_goals assumption

theorem checkLeading_unique_card {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ)
    (hc : checkLeading G weights mask k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut (terminals t i) (region mask) =>
      exponent G.graph (terminals t i) (region mask) weights.get s = k)).card = 1 := by
  apply Codes.checkLeading_unique_card
  all_goals assumption

theorem checkLeading_minCut {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k L : ℕ) (hL : 0 < L)
    (capacity : Fin e → ℝ) (hs : ∀ a, capacity a = (weights.get a : ℝ) / L)
    (hc : checkLeading G weights mask k = true) :
    CutGraph.minCut G.graph (terminals t i) (region mask) capacity = (k : ℝ) / L := by
  apply Codes.checkLeading_minCut
  all_goals assumption

end SixBirdsQGGR.CutPartition.CanonicalCertificates
