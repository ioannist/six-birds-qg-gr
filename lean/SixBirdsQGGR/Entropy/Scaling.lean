import SixBirdsQGGR.Entropy.VonNeumann

/-! Ordinary-trace normalization of a nonzero PSD matrix and intrinsic entropy
rescaling. No inverse is taken at zero trace, and kernels are retained. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_trace_real (X : CMatrix ι ι) (hX : X.IsHermitian) :
    Matrix.trace X = ((Matrix.trace X).re : ℂ) := by
  rw [hX.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

theorem psd_real_trace_nonneg (X : CMatrix ι ι) (hX : X.PosSemidef) :
    0 ≤ (Matrix.trace X).re := by
  rw [hX.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => hX.eigenvalues_nonneg i)

theorem psd_real_trace_zero_iff (X : CMatrix ι ι) (hX : X.PosSemidef) :
    (Matrix.trace X).re=0 ↔ X=0 := by
  rw [← hX.trace_eq_zero_iff,hermitian_trace_real X hX.isHermitian]
  simp

theorem vonNeumannEntropy_zero : vonNeumannEntropy (0 : CMatrix ι ι)=0 := by
  simpa using vonNeumannEntropy_diagonal (fun _ : ι => (0 : ℝ))

/-- General real-scalar rescaling, with the original ordinary trace coefficient.
Even at zero scalar or a singular X, this is an actual matrix entropy identity. -/
theorem vonNeumannEntropy_smul (c : ℝ) (X : CMatrix ι ι) (hX : X.IsHermitian) :
    vonNeumannEntropy (c • X)=
      (Matrix.trace X).re*Real.negMulLog c+c*vonNeumannEntropy X := by
  let U : CMatrix ι ι := hX.eigenvectorUnitary
  have hU : IsEncoding U := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hd : (Matrix.diagonal (fun i => ((c*hX.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hscale : c • Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))=
      Matrix.diagonal (fun i => ((c*hX.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal,hij,Complex.real_smul]
  have hs : c • X=U*Matrix.diagonal (fun i => ((c*hX.eigenvalues i : ℝ) : ℂ))*Uᴴ := by
    have hspec : X=U*Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))*Uᴴ := by
      simpa only [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
        hX.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← hscale,Matrix.mul_smul,Matrix.smul_mul]
  have ht : ∑ i, hX.eigenvalues i=(Matrix.trace X).re := by
    simpa only [Complex.re_sum,Complex.ofReal_re] using
      (congrArg Complex.re hX.trace_eq_sum_eigenvalues).symm
  rw [hs,vonNeumannEntropy_unitary U hU _ hd,vonNeumannEntropy_diagonal,
    vonNeumannEntropy_hermitian X hX]
  change -(∑ i, (c*hX.eigenvalues i)*Real.log (c*hX.eigenvalues i))=_
  calc
    _ = ∑ i, Real.negMulLog (c*hX.eigenvalues i) := by
      simp [Real.negMulLog,Finset.sum_neg_distrib]
    _ = (∑ i, hX.eigenvalues i)*Real.negMulLog c+
        c*(∑ i, Real.negMulLog (hX.eigenvalues i)) := by
      simp only [Real.negMulLog_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    _ = _ := by rw [ht]; simp [Real.negMulLog,Finset.sum_neg_distrib]

namespace Density

/-- Normalize an actual PSD matrix only when its ordinary real trace is positive. -/
def normalize (X : CMatrix ι ι) (hX : X.PosSemidef) (hp : 0 < (Matrix.trace X).re) :
    Density ι where
  matrix := ((Matrix.trace X).re)⁻¹ • X
  positive := hX.smul (inv_nonneg.mpr (le_of_lt hp))
  trace_one := by
    rw [Matrix.trace_smul,hermitian_trace_real X hX.isHermitian]
    simp [Complex.real_smul,ne_of_gt hp]

theorem weight_smul_normalize (X : CMatrix ι ι) (hX : X.PosSemidef)
    (hp : 0 < (Matrix.trace X).re) :
    (Matrix.trace X).re • (normalize X hX hp).matrix=X := by
  simp [normalize,smul_smul,ne_of_gt hp]

end Density

theorem entropy_normalize (X : CMatrix ι ι) (hX : X.PosSemidef)
    (hp : 0 < (Matrix.trace X).re) :
    vonNeumannEntropy X=Real.negMulLog (Matrix.trace X).re+
      (Matrix.trace X).re*vonNeumannEntropy (Density.normalize X hX hp).matrix := by
  have h := vonNeumannEntropy_smul (Matrix.trace X).re
    (Density.normalize X hX hp).matrix (Density.normalize X hX hp).positive.isHermitian
  simpa only [Density.weight_smul_normalize,(Density.normalize X hX hp).trace_one,
    Complex.one_re,one_mul] using h

end SixBirdsQGGR
