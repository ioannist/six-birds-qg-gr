import SixBirdsQGGR.Entropy.SupportedLog

/-! Scalar supporting lines, transported through the actual two eigenbases.
There is no commutation or simple-spectrum assumption. Ordinary trace is used. -/

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace SixBirdsQGGR.EntropyVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mul_log_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y + (Real.log y + 1) * (x-y) ≤ x * Real.log x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp only [zero_mul, sub_zero, zero_sub]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [Real.log_div hy.ne' hx.ne'] at h
    have he : x * (y/x-1)=y-x := by field_simp
    rw [he] at h
    nlinarith

/-- Squared overlaps of two orthonormal bases, represented by their unitary matrix. -/
def overlap (W : Matrix.unitaryGroup ι ℂ) (i j : ι) : ℝ :=
  Complex.normSq ((W : CMatrix ι ι) i j)

theorem overlap_nonneg (W : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    0 ≤ overlap W i j := Complex.normSq_nonneg _

theorem overlap_row (W : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, overlap W i j=1 := by
  have h := congrArg (fun A : CMatrix ι ι => (A i i).re)
    (Unitary.coe_mul_star_self W)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj, overlap,
    Matrix.star_eq_conjTranspose, Complex.re_sum] using h

theorem overlap_col (W : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, overlap W i j=1 := by
  have h := congrArg (fun A : CMatrix ι ι => (A j j).re)
    (Unitary.coe_star_mul_self W)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.normSq_eq_conj_mul_self, overlap,
    Matrix.star_eq_conjTranspose, Complex.re_sum] using h

theorem trace_diagonal_conjugate (x y : ι → ℝ) (W : Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (Matrix.diagonal (fun i => (x i : ℂ)) *
      (W : CMatrix ι ι) * Matrix.diagonal (fun i => (y i : ℂ)) *
        (W : CMatrix ι ι)ᴴ)).re =
      ∑ i, ∑ j, x i * y j * overlap W i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_ite, mul_zero, Finset.sum_ite_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (x i : ℂ) * (W : CMatrix ι ι) i j * (y j : ℂ) *
      star ((W : CMatrix ι ι) i j) =
      (x i : ℂ) * (y j : ℂ) *
        ((W : CMatrix ι ι) i j * star ((W : CMatrix ι ι) i j)) by ring]
  simp [overlap, Complex.mul_conj]

theorem trace_cfc_spectral (A : CMatrix ι ι) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (cfc f A)).re=∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp [Complex.re_sum]

/-- The exact cross-basis trace formula. Its weights need not be diagonal. -/
theorem trace_cfc_pair (A B : CMatrix ι ι) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (Matrix.trace (cfc f A * cfc g B)).re=
      ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
        overlap (star hA.eigenvectorUnitary * hB.eigenvectorUnitary) i j := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W := star U * V
  have hW : (W : CMatrix ι ι)=(U : CMatrix ι ι)ᴴ*(V : CMatrix ι ι) := rfl
  have hWs : (W : CMatrix ι ι)ᴴ=(V : CMatrix ι ι)ᴴ*(U : CMatrix ι ι) := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hf : cfc f A=(U : CMatrix ι ι)*
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))*(U : CMatrix ι ι)ᴴ := by
    rw [hA.cfc_eq]; rfl
  have hg : cfc g B=(V : CMatrix ι ι)*
      Matrix.diagonal (fun i => (g (hB.eigenvalues i) : ℂ))*(V : CMatrix ι ι)ᴴ := by
    rw [hB.cfc_eq]; rfl
  rw [hf,hg]
  have ht : Matrix.trace (((U : CMatrix ι ι)*
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))*(U : CMatrix ι ι)ᴴ)*
      ((V : CMatrix ι ι)*Matrix.diagonal (fun i => (g (hB.eigenvalues i) : ℂ))*
        (V : CMatrix ι ι)ᴴ)) =
      Matrix.trace (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))*
        (W : CMatrix ι ι)*Matrix.diagonal (fun i => (g (hB.eigenvalues i) : ℂ))*
          (W : CMatrix ι ι)ᴴ) := by
    rw [hWs,hW]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (U : CMatrix ι ι)]
    simp only [Matrix.mul_assoc]
  rw [ht]
  exact trace_diagonal_conjugate _ _ W

theorem sum_overlap_left (W : Matrix.unitaryGroup ι ℂ) (x : ι → ℝ) :
    ∑ i, ∑ j, x i * overlap W i j=∑ i, x i := by
  simp_rw [← Finset.mul_sum, overlap_row, mul_one]

theorem sum_overlap_right (W : Matrix.unitaryGroup ι ℂ) (y : ι → ℝ) :
    ∑ i, ∑ j, y j * overlap W i j=∑ j, y j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, overlap_col, mul_one]

/-- Klein's inequality for arbitrary relative eigenbases, including repeated eigenvalues.
Only the reference B must be positive definite; A may have a kernel. -/
theorem klein (A B : CMatrix ι ι) (hA : A.PosSemidef) (hB : B.PosDef) :
    (Matrix.trace (A*supportedLog B)).re+(Matrix.trace A).re-(Matrix.trace B).re ≤
      (Matrix.trace (A*supportedLog A)).re := by
  let W := star hA.1.eigenvectorUnitary * hB.1.eigenvectorUnitary
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_right
        (show hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j)+
            hA.1.eigenvalues i-hB.1.eigenvalues j ≤
            hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) by
          have h := mul_log_support (hA.eigenvalues_nonneg i) (hB.eigenvalues_pos j)
          nlinarith)
        (overlap_nonneg W i j)))
  simp only [add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  rw [sum_overlap_left W _,sum_overlap_right W _,sum_overlap_left W _] at hs
  have hcross := trace_cfc_pair A B hA.1 hB.1 id Real.log
  rw [cfc_id ℝ A (show IsSelfAdjoint A from hA.1)] at hcross
  have hself : (Matrix.trace (A*supportedLog A)).re=
      ∑ i, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) := by
    have h := vonNeumannEntropy_supportedLog A hA.1
    rw [vonNeumannEntropy_hermitian A hA.1] at h
    linarith
  rw [hself, supportedLog, hcross,
    hA.1.trace_eq_sum_eigenvalues,hB.1.trace_eq_sum_eigenvalues]
  simpa [Complex.re_sum, W] using hs

end SixBirdsQGGR.EntropyVariation
