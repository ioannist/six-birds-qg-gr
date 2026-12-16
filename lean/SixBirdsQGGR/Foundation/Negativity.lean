import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder
namespace SixBirdsQGGR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordinary (unnormalized) Schatten-one norm: Tr sqrt(A† A). -/
def traceNorm (A : CMatrix ι ι) : ℝ := (Matrix.trace (CFC.abs A)).re

/-- Applied to the partial transpose of a trace-one state. -/
def negativity (A : CMatrix ι ι) : ℝ := (traceNorm A - 1) / 2

theorem traceNorm_hermitian (A : CMatrix ι ι) (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  rw [traceNorm, CFC.abs_eq_cfc_norm A hA, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Complex.re_sum, Real.norm_eq_abs]

private theorem negative_part_scalar (x : ℝ) : (|x| - x) / 2 = max 0 (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left (neg_nonpos.mpr hx)]
    ring
  · rw [abs_of_nonpos hx, max_eq_right (neg_nonneg.mpr hx)]
    ring

/-- Intrinsic trace-norm negativity agrees with the complete negative-eigenvalue sum. -/
theorem negativity_eq_sum_negative (A : CMatrix ι ι) (hA : A.IsHermitian)
    (htrace : Matrix.trace A = 1) :
    negativity A = ∑ i, max 0 (-hA.eigenvalues i) := by
  have hs : ∑ i, hA.eigenvalues i = 1 := by
    have h := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    simpa only [htrace, Complex.one_re, Complex.re_sum, Complex.ofReal_re] using h.symm
  rw [negativity, traceNorm_hermitian A hA, ← hs]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact negative_part_scalar _

/-- A factored characteristic polynomial supplies the whole spectral sum, including
multiplicities and coincident eigenvalues. Hermiticity and the spectral theorem bridge
the polynomial certificate to intrinsic eigenvalues. -/
theorem sum_eigenvalues_of_charpoly (A : CMatrix ι ι) (hA : A.IsHermitian)
    (d : ι → ℝ)
    (hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : ℂ))) (f : ℝ → ℝ) :
    (∑ i, f (hA.eigenvalues i)) = ∑ i, f (d i) := by
  have hr : A.charpoly.roots =
      Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h := hA.roots_charpoly_eq_eigenvalues.symm.trans hr
  have hs := congrArg (fun s : Multiset ℂ => (s.map (fun z => f z.re)).sum) h
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hs

theorem negativity_of_charpoly (A : CMatrix ι ι) (hA : A.IsHermitian)
    (htrace : Matrix.trace A = 1) (d : ι → ℝ)
    (hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : ℂ))) :
    negativity A = ∑ i, max 0 (-d i) := by
  rw [negativity_eq_sum_negative A hA htrace]
  exact sum_eigenvalues_of_charpoly A hA d hc (fun x => max 0 (-x))

end SixBirdsQGGR
