import SixBirdsQGGR.Tensors.Q5PhysicalWedges

/-! A concrete ablation of the actual inverse boundary transfer. Omitting the
open-network normalization gives an original raw regional coefficient with
trace one third rather than one, so it cannot certify the original state. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

def omittedInverseCoefficient (t : ℝ) : CMatrix (MaskCoordinates {0}) (MaskCoordinates ({0} : Finset (Fin 8))ᶜ) :=
  boundaryCutBond {0} t*regionalKet (maskRegion {0}) (complexAmplitude t)

theorem omitted_inverse_trace (t : ℝ) :
    Matrix.trace (omittedInverseCoefficient t*(omittedInverseCoefficient t)ᴴ)=((1/3 : ℝ) : ℂ) := by
  have ht : Matrix.trace (regionalKet (maskRegion {0}) (complexAmplitude t)*
      (regionalKet (maskRegion {0}) (complexAmplitude t))ᴴ)=1 := by
    rw [← regional_reduction_return,← regionalState_reduction]
    exact (regionalState (maskRegion {0}) t).marginalRight.trace_one
  have hs : ((cutScale {0})⁻¹)^2=(1/3 : ℝ) := by
    rw [inv_pow,cutScale_sq]
    norm_num
  unfold omittedInverseCoefficient
  rw [boundaryCutBond_eq]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.conjTranspose_smul,star_trivial,
    Matrix.mul_smul,smul_smul,Matrix.trace_smul,ht]
  rw [← pow_two,hs]
  norm_num

theorem omitted_inverse_changes_original (t : ℝ) :
    omittedInverseCoefficient t≠regionalKet (maskRegion {0}) (complexAmplitude t) := by
  intro he
  have ht := omitted_inverse_trace t
  rw [he,← regional_reduction_return,← regionalState_reduction] at ht
  rw [(regionalState (maskRegion {0}) t).marginalRight.trace_one] at ht
  norm_num at ht

end SixBirdsQGGR.Q5
