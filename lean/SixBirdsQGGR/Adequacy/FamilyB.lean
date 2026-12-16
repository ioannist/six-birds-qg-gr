import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.Pinching

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.FamilyB

def ketPlus (_ : Fin 4) : ℂ := 1 / 2

theorem ketPlus_normalized : ∑ i, ketPlus i * star (ketPlus i) = 1 := by
  norm_num [ketPlus, Fin.sum_univ_succ, map_ofNat]

def maximallyMixed : Density (Fin 4) where
  matrix := (1 / 4 : ℝ) • (1 : CMatrix (Fin 4) (Fin 4))
  positive := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  trace_one := by norm_num [Matrix.trace_smul, Matrix.trace_one]

def labelState (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Density (Fin 4) :=
  Density.mix c hc0 hc1 (Density.pure ketPlus ketPlus_normalized) maximallyMixed

def labelMatrix (c : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  fun i j => if i = j then 1 / 4 else (c : ℂ) / 4

theorem labelState_matrix (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (labelState c hc0 hc1).matrix = labelMatrix c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [labelState, Density.mix, Density.pure, maximallyMixed, labelMatrix,
      ketPlus, Matrix.vecMulVec, Matrix.one_apply, Fin.ext_iff, smul_eq_mul, map_ofNat] <;>
    push_cast <;> ring

/-- Arbitrary trace-one positive matter is retained as the declared spectator factor. -/
def state (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (matter : Density (Fin 4)) :
    Density (Fin 16) := (labelState c hc0 hc1).tensorFlat matter

def sector (i : Fin 16) : Fin 4 :=
  ((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm i).1

def labelObservable : CMatrix (Fin 4) (Fin 4) :=
  fun i j => if i = j then 0 else 1 / 3

def observable : CMatrix (Fin 16) (Fin 16) :=
  (labelObservable ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))).submatrix
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm

set_option maxRecDepth 4096 in
theorem label_coherence_expectation (c : ℝ) :
    Matrix.trace (labelMatrix c * labelObservable) = (c : ℂ) := by
  norm_num [Matrix.trace, Matrix.mul_apply, labelMatrix, labelObservable,
    Fin.sum_univ_succ]
  norm_num [Fin.ext_iff]
  ring

theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (M : CMatrix ι ι) : Matrix.trace (M.submatrix e e) = Matrix.trace M :=
  Equiv.sum_comp e (fun i => M i i)

/-- The twelve ordered cross-sector terms have the coefficient 1/3, giving expectation c. -/
theorem coherence_expectation (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (matter : Density (Fin 4)) :
    Matrix.trace ((state c hc0 hc1 matter).matrix * observable) = (c : ℂ) := by
  change Matrix.trace
    (((labelState c hc0 hc1).matrix ⊗ₖ matter.matrix).submatrix
        (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm
        (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm *
      (labelObservable ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))).submatrix
        (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm
        (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm) = _
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.trace_kronecker, matter.trace_one, mul_one,
    labelState_matrix, label_coherence_expectation]

theorem pinched_constant (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (matter : Density (Fin 4)) :
    pinching sector (state c hc0 hc1 matter).matrix =
      (state 0 (by norm_num) (by norm_num) matter).matrix := by
  ext i j
  change (if sector i = sector j then
    (labelState c hc0 hc1).matrix (sector i) (sector j) *
      matter.matrix (((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm i).2)
        (((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm j).2) else 0) =
    (labelState 0 (by norm_num) (by norm_num)).matrix (sector i) (sector j) * _
  rw [labelState_matrix, labelState_matrix]
  by_cases h : sector i = sector j <;> simp [labelMatrix, h]

end SixBirdsQGGR.FamilyB
