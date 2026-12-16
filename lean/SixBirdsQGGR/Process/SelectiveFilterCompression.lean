import SixBirdsQGGR.Process.SelectiveFilter
import SixBirdsQGGR.Process.ReplacementPairing

noncomputable section
open scoped BigOperators ComplexOrder Matrix Kronecker
namespace SixBirdsQGGR.Process.SelectiveFilter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def tester (a : Qubit → ℂ) : CMatrix Wire Wire :=
  (labTest (selectedChoi a) FilterControl.flipChoi ⊗ₖ FilterControl.selectedEffect).submatrix splitWire splitWire

theorem compressed (a : Qubit → ℂ) (i j : Qubit) :
    ((gamma WitnessModel.target).conjTranspose * tester a * gamma WitnessModel.target) i j =
      (1/2 : ℂ) * star (a i) * a j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, tester, labTest, selectedChoi, sourceChoi_entry,
      Matrix.diagonal_apply, FilterControl.flipChoi, FilterControl.flip,
      FilterControl.selectedEffect, Matrix.kroneckerMap_apply,
      sectorDensity, WitnessModel.control_entry, gamma, WitnessModel.target,
      splitWire, attach, Matrix.submatrix_apply] <;> ring

/-- Source-convention full tester return, on every complex process matrix. -/
theorem born_tester (a : Amplitudes) (W : CMatrix Wire Wire) :
    bornFinal (selectedChoi a) FilterControl.flipChoi FilterControl.selectedEffect W =
      Matrix.trace (tester a * W) :=
  (trace_pullback_pair splitWire _ W).symm

def quadratic (R : CMatrix Qubit Qubit) (v : Amplitudes) : ℂ :=
  star v ⬝ᵥ (R *ᵥ v)

def event (a : Amplitudes) (R : CMatrix Qubit Qubit) : ℂ :=
  bornFinal (selectedChoi a) FilterControl.flipChoi FilterControl.selectedEffect
    (switch WitnessModel.target R)

/-- Full complex direction, including its required source-convention conjugation.
No Hermitian or positivity assumption on R is used for this identity. -/
theorem event_return (a : Amplitudes) (R : CMatrix Qubit Qubit) :
    event a R = (1/2 : ℂ) * quadratic R (star a) := by
  rw [event,born_tester]
  change Matrix.trace (tester a * (gamma WitnessModel.target * R *
    (gamma WitnessModel.target).conjTranspose)) = _
  rw [trace_encoded_pairing]
  have hc : (gamma WitnessModel.target).conjTranspose * tester a * gamma WitnessModel.target =
      (1/2 : ℂ) • Matrix.vecMulVec (star a) a := by
    ext i j
    rw [compressed]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply]
    ring
  rw [hc,Matrix.smul_mul,Matrix.trace_smul]
  simp only [quadratic,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    dotProduct,Matrix.mulVec,Fin.sum_univ_two,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,star_star,smul_eq_mul]
  ring

theorem event_nonnegative (a : Amplitudes) (R : CMatrix Qubit Qubit) (hR : R.PosSemidef) :
    0 ≤ event a R := by
  rw [event_return]
  exact mul_nonneg (by norm_num [Complex.nonneg_iff]) (hR.dotProduct_mulVec_nonneg _)

end SixBirdsQGGR.Process.SelectiveFilter
