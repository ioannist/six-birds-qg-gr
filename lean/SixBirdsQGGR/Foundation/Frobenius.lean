import SixBirdsQGGR.Foundation.Quantum

/-! Explicit squared Frobenius size and ordinary trace purity. These formulas
use every original matrix entry, including zero rows and columns. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR
variable {I J : Type*} [Fintype I] [Fintype J]

def frobeniusSq (A : CMatrix I J) : ℝ := ∑ i,∑ j,Complex.normSq (A i j)
def matrixPurity (A : CMatrix I I) : ℝ := (Matrix.trace (A*A)).re

theorem frobeniusSq_nonneg (A : CMatrix I J) : 0 ≤ frobeniusSq A :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))

theorem frobeniusSq_complex_trace (A : CMatrix I J) :
    (frobeniusSq A : ℂ)=Matrix.trace (Aᴴ*A) := by
  simp only [frobeniusSq,Complex.ofReal_sum,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,starRingEnd_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self

theorem frobeniusSq_trace (A : CMatrix I J) : frobeniusSq A=(Matrix.trace (Aᴴ*A)).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (frobeniusSq_complex_trace A)

theorem frobeniusSq_transpose (A : CMatrix I J) : frobeniusSq Aᵀ=frobeniusSq A := by
  exact Finset.sum_comm

theorem frobeniusSq_eq_zero_iff (A : CMatrix I J) : frobeniusSq A=0 ↔ A=0 := by
  have hn (i : I) : 0 ≤ ∑ j,Complex.normSq (A i j) :=
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
  constructor
  · intro he
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp he
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (A i j))).mp
      (hi i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (hj j (Finset.mem_univ j))
  · rintro rfl
    simp [frobeniusSq]

theorem frobeniusSq_pos_iff (A : CMatrix I J) : 0 < frobeniusSq A ↔ A≠0 := by
  rw [lt_iff_le_and_ne]
  simp only [frobeniusSq_nonneg,true_and,ne_eq,eq_comm (a := (0 : ℝ)),frobeniusSq_eq_zero_iff]

theorem matrixPurity_transpose (A : CMatrix I I) : matrixPurity Aᵀ=matrixPurity A := by
  unfold matrixPurity
  rw [← Matrix.transpose_mul,Matrix.trace_transpose]

theorem pure_complement_purity (Z : CMatrix I J) :
    matrixPurity (Z*Zᴴ)=matrixPurity (Zᵀ*(Zᵀ)ᴴ) := by
  have ht : Zᵀ*(Zᵀ)ᴴ=(Zᴴ*Z)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose]
  rw [ht,matrixPurity_transpose]
  unfold matrixPurity
  congr 1
  calc
    _ = Matrix.trace (Z*(Zᴴ*Z*Zᴴ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Zᴴ*Z*Zᴴ)*Z) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem frobeniusSq_hermitian (A : CMatrix I I) (hA : A.IsHermitian) :
    frobeniusSq A=matrixPurity A := by
  rw [frobeniusSq_trace,hA.eq]
  rfl

variable [DecidableEq I]

theorem density_scaled_defect (ρ : Density I) (d : ℝ) :
    frobeniusSq (d • ρ.matrix-1)=
      d^2*matrixPurity ρ.matrix-2*d+(Fintype.card I : ℝ) := by
  have hh : (d • ρ.matrix-1).IsHermitian := by
    change (d • ρ.matrix-1)ᴴ=d • ρ.matrix-1
    simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,ρ.positive.isHermitian.eq]
  rw [frobeniusSq_hermitian _ hh]
  unfold matrixPurity
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,ρ.trace_one,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.one_re,Complex.natCast_re]
  simp [Matrix.trace,Matrix.one_apply]
  ring

end SixBirdsQGGR
