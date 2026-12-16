import SixBirdsQGGR.Tensors.FiniteProduct

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Intrinsic ordinary-trace real-power moment. Positive order makes added
zero eigenvalues invisible; no list of supplied eigenvalues defines it. -/
def powerMoment (n : ℝ) (A : CMatrix ι ι) : ℝ :=
  (Matrix.trace (cfc (fun x : ℝ => x^n) A)).re

def renyiEntropy (n : ℝ) (A : CMatrix ι ι) : ℝ :=
  if n=1 then vonNeumannEntropy A else Real.log (powerMoment n A)/(1-n)

theorem powerMoment_spectral (n : ℝ) (A : CMatrix ι ι) (hA : A.IsHermitian) :
    powerMoment n A=∑ i, (hA.eigenvalues i)^n := by
  rw [powerMoment,hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  simp [Complex.re_sum]

theorem powerMoment_of_charpoly (n : ℝ) (A : CMatrix ι ι) (hA : A.IsHermitian)
    (d : ι → ℝ) (hc : A.charpoly=∏ i, (Polynomial.X-Polynomial.C (d i : ℂ))) :
    powerMoment n A=∑ i, (d i)^n := by
  rw [powerMoment_spectral n A hA,
    sum_eigenvalues_of_charpoly A hA d hc (fun x => x^n)]

theorem powerMoment_pos (n : ℝ) (ρ : Density ι) : 0 < powerMoment n ρ.matrix := by
  rw [powerMoment_spectral n ρ.matrix ρ.positive.isHermitian]
  obtain ⟨i,hi⟩ : ∃ i, 0 < ρ.positive.isHermitian.eigenvalues i := by
    by_contra! h
    have hs := Finset.sum_nonpos (s := (Finset.univ : Finset ι)) (fun i _ => h i)
    rw [density_eigenvalues_sum_one ρ] at hs
    norm_num at hs
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (ρ.positive.eigenvalues_nonneg j) n)
    ⟨i,Finset.mem_univ i,Real.rpow_pos_of_pos hi n⟩

theorem powerMoment_isometry (n : ℝ) (hn : 0 < n) (V : CMatrix κ ι)
    (hV : IsEncoding V) (A : CMatrix ι ι) (hA : A.IsHermitian) :
    powerMoment n (V*A*Vᴴ)=powerMoment n A := by
  unfold powerMoment
  rw [cfc_isometry_of_zero V hV A hA (fun x : ℝ => x^n) (Real.zero_rpow hn.ne'),
    encoding_trace V hV]

theorem renyiEntropy_isometry (n : ℝ) (hn : 0 < n) (V : CMatrix κ ι)
    (hV : IsEncoding V) (A : CMatrix ι ι) (hA : A.IsHermitian) :
    renyiEntropy n (V*A*Vᴴ)=renyiEntropy n A := by
  unfold renyiEntropy
  rw [vonNeumannEntropy_isometry V hV A hA,powerMoment_isometry n hn V hV A hA]

@[simp] theorem renyiEntropy_one (A : CMatrix ι ι) :
    renyiEntropy 1 A=vonNeumannEntropy A := by simp [renyiEntropy]

namespace FiniteTensor
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

/-- Full finite product moment law, even with factor kernels. -/
theorem powerMoment_density (n : ℝ) (ρ : ∀ e, Density (δ e)) :
    powerMoment n (density ρ).matrix=∏ e, powerMoment n (ρ e).matrix := by
  let l := fun e => (ρ e).positive.isHermitian.eigenvalues
  have hs := spectral_diagonalization (fun e => (ρ e).matrix)
    (fun e => (ρ e).positive.isHermitian)
  obtain ⟨W,hW,he⟩ := hs
  have hc := charpoly (fun e => (ρ e).matrix) (fun e => (ρ e).positive.isHermitian)
  change powerMoment n (matrix (fun e => (ρ e).matrix))=_
  rw [powerMoment_of_charpoly n _ (matrix_posSemidef _ (fun e => (ρ e).positive)).isHermitian
    (fun p => ∏ e, l e (p e)) hc]
  have hr : ∀ p : ∀ e, δ e, (∏ e, l e (p e))^n=∏ e, (l e (p e))^n := by
    intro p
    exact (Real.finset_prod_rpow Finset.univ _
      (fun e _ => (ρ e).positive.eigenvalues_nonneg (p e)) n).symm
  simp_rw [hr]
  rw [← Fintype.prod_sum (fun e (i : δ e) => (l e i)^n)]
  apply Finset.prod_congr rfl
  intro e _
  exact (powerMoment_spectral n (ρ e).matrix (ρ e).positive.isHermitian).symm

theorem renyiEntropy_density_ne_one (n : ℝ) (hne : n≠1)
    (ρ : ∀ e, Density (δ e)) :
    renyiEntropy n (density ρ).matrix=∑ e, renyiEntropy n (ρ e).matrix := by
  simp only [renyiEntropy,if_neg hne,powerMoment_density]
  rw [Real.log_prod (fun e _ => (powerMoment_pos n (ρ e)).ne')]
  exact Finset.sum_div ..

end FiniteTensor
end SixBirdsQGGR
