import SixBirdsQGGR.Verdict.Positive.Native

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis

def zeroBits : Pair := (0,0)
def blank : Mat Pair := atom zeroBits zeroBits

theorem blank_four : blank = four (1/4) (1/4) (1/4) (1/4) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [blank, zeroBits, atom, four, pair, axis, Matrix.one_apply]

@[simp] theorem blank_trace : blank.trace = 1 := by
  simp [blank, atom, Matrix.trace]

def emitted : Mat Pair :=
  (1/4 : ℂ) • (pair e e + pair x y) + (-144/625 : ℂ) • (pair z z + pair y x)

theorem emitted_eq : project true (act (run (cross true)) (mix ⊗ₖ blank)) = emitted := by
  have hee : projTerms true (scan (cross true) (input e e)) = [(625,e,e),(625,x,y)] := by
    decide +kernel
  have hez : projTerms true (scan (cross true) (input e z)) = [(-576,z,z),(-576,y,x)] := by
    decide +kernel
  have hze : projTerms true (scan (cross true) (input z e)) = [] := by decide +kernel
  have hzz : projTerms true (scan (cross true) (input z z)) = [] := by decide +kernel
  simp only [blank_four, four, Matrix.kronecker_add, Matrix.kronecker_smul, act_add,
    act_smul, project_add, project_smul, cross_proj, hee, hez, hze, hzz, value, emitted]
  push_cast
  module

def result : Mat Pair := (1/2 : ℂ) • emitted + (1/2 : ℂ) • mix

def negVec (i : Pair) : ℂ := if i = (0,0) then 1 else if i = (1,1) then Complex.I else 0

theorem negVec_norm : (∑ i, Complex.normSq (negVec i)) = 2 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, negVec]

theorem negVec_rayleigh :
    star negVec ⬝ᵥ (Classification.partialTranspose result *ᵥ negVec) = (-527/2500 : ℂ) := by
  norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    negVec, Classification.partialTranspose, result, mix, emitted, pair, axis, Matrix.one_apply,
    Complex.ext_iff]

/- Reuse the general Rayleigh lemma verbatim from
   ../HeadlineShadowGQuantumB2NativeR2IICell1Obstruction.lean lines 147–223,
   SHA256 2b46536fa000f2b4baa3f1f95f51fb4df885dafe9fad8c6f126e342cb97c9389.
   This avoids a dependency on the exclusion proof tree. -/
/-- Spectral Rayleigh-quotient lower bound on negativity: for ANY Hermitian trace-1 matrix `A`
and ANY nonzero vector `w`, `-(star w ⬝ᵥ (A *ᵥ w)).re / ∑ i, normSq (w i) ≤ negativity A`. -/
theorem neg_rayleigh_le_negativity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.IsHermitian) (hTr : A.trace = 1)
    (w : ι → ℂ) (hw : ∑ i : ι, Complex.normSq (w i) ≠ 0) :
    -(star w ⬝ᵥ (A *ᵥ w)).re / (∑ i : ι, Complex.normSq (w i)) ≤ negativity A := by
  rw [negativity_eq_sum_negative A hA hTr]
  let U : CMatrix ι ι := hA.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hSpec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  let c : ι → ℂ := Uᴴ *ᵥ w
  have hcNorm : ∑ i : ι, Complex.normSq (c i) = ∑ i : ι, Complex.normSq (w i) := by
    have hDot : star c ⬝ᵥ c = star w ⬝ᵥ w := by
      calc star (Uᴴ *ᵥ w) ⬝ᵥ (Uᴴ *ᵥ w)
          = star w ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ w)) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => by ring
        _ = star w ⬝ᵥ ((U * Uᴴ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ w := by
            have hUr : U * Uᴴ = 1 := by
              simpa only [U, Matrix.star_eq_conjTranspose] using
                Unitary.coe_mul_star_self hA.eigenvectorUnitary
            rw [hUr, Matrix.one_mulVec]
    have hL : (star c ⬝ᵥ c).re = ∑ i : ι, Complex.normSq (c i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hR : (star w ⬝ᵥ w).re = ∑ i : ι, Complex.normSq (w i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [← hL, ← hR, hDot]
  have hQuad : (star w ⬝ᵥ (A *ᵥ w)).re = ∑ i : ι, hA.eigenvalues i * Complex.normSq (c i) := by
    have hAdjDot (z : ι → ℂ) : star w ⬝ᵥ (U *ᵥ z) = star (Uᴴ *ᵥ w) ⬝ᵥ z := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hEq : star w ⬝ᵥ (A *ᵥ w) =
        star c ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ c) := by
      conv_lhs => rw [hSpec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
    rw [hEq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star (c i) * ((hA.eigenvalues i : ℂ) * c i) =
        ((hA.eigenvalues i * Complex.normSq (c i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      have hcs : c i * star (c i) = (Complex.normSq (c i) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [← hcs]; ring
    rw [h1, Complex.ofReal_re]
  have hNormPos : 0 < ∑ i : ι, Complex.normSq (w i) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) hw.symm
  rw [div_le_iff₀ hNormPos]
  have hNeg : -(star w ⬝ᵥ (A *ᵥ w)).re =
      ∑ i : ι, (-hA.eigenvalues i) * Complex.normSq (c i) := by
    rw [hQuad, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hNeg, ← hcNorm]
  calc ∑ i : ι, (-hA.eigenvalues i) * Complex.normSq (c i)
      ≤ ∑ i : ι, max 0 (-hA.eigenvalues i) * Complex.normSq (c i) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (le_max_right 0 _) (Complex.normSq_nonneg _)
    _ ≤ ∑ i : ι, (∑ j : ι, max 0 (-hA.eigenvalues j)) * Complex.normSq (c i) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (-hA.eigenvalues j))
              (Finset.mem_univ i))
            (Complex.normSq_nonneg _)
    _ = (∑ j : ι, max 0 (-hA.eigenvalues j)) * ∑ i : ι, Complex.normSq (c i) := by
        rw [← Finset.mul_sum]

theorem result_negativity : (527 / 5000 : ℝ) ≤ negativity (Classification.partialTranspose result) := by
  have ht : (Classification.partialTranspose result).trace = 1 := by
    change result.trace = 1
    rw [result, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, mix_trace, emitted,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_add, pair_trace_id, pair_trace _ _ (by decide), pair_trace _ _ (by decide),
      pair_trace _ _ (by decide)]
    norm_num
  have hh : resultᴴ = result := by
    simp [result, mix, emitted, pair, Matrix.conjTranspose_kronecker, axis_adj]
  have hp : (Classification.partialTranspose result).IsHermitian := by
    ext a b
    exact congrFun (congrFun hh (a.1,b.2)) (b.1,a.2)
  have he := neg_rayleigh_le_negativity _ hp ht negVec (by rw [negVec_norm]; norm_num)
  rw [negVec_rayleigh, negVec_norm] at he
  norm_num at he
  exact he

