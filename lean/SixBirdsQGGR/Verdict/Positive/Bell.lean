import SixBirdsQGGR.Verdict.Positive.Temporal

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis

def corr := pair y y - pair z z
def crossOrder : Mat Pair := (1/4 : ℂ) • corr

theorem both_neg (M : Mat Bit) : (-M) ⊗ₖ (-M) = M ⊗ₖ M := by
  ext i j; simp

theorem clock_action (a b : Bit) :
    localOrder a * mix * (localOrder b)ᴴ = if a = b then mix else crossOrder := by
  fin_cases a <;> fin_cases b <;>
    norm_num [mix,crossOrder,corr,localOrder,clock,pair, Matrix.conjTranspose_kronecker, axis_adj,
      Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,← Matrix.mul_kronecker_mul,
      axis_mul,phase,prod,val, Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
      Complex.I_sq, both_neg] <;> module

def jointClock := act timing.operation (plus.matrix ⊗ₖ mix)

theorem measured_clock (a b : Bit) (i j : Pair) :
    jointClock (a,i) (b,j) = (1/2 : ℂ) * (if a=b then mix i j else crossOrder i j) := by
  unfold jointClock act
  rw [show timing.operation = ControlledSchur.controlled localOrder from rfl,
    ControlledSchur.controlled_conjugation_entry,clock_action]
  split <;> rfl

def selected (o : Bit) : Mat Pair :=
  let K := TemporalTest.orderProjector o ⊗ₖ (1 : Mat Pair)
  partialTraceRight ((K * jointClock * Kᴴ).submatrix (Equiv.prodComm Bit Pair).symm
    (Equiv.prodComm Bit Pair).symm)

theorem selected_entry (o : Bit) (i j : Pair) :
    selected o i j =
      ∑ a : Bit, ∑ b : Bit, ∑ c : Bit, TemporalTest.orderProjector o a c *
        jointClock (c,i) (b,j) * star (TemporalTest.orderProjector o a b) := by
  let K := TemporalTest.orderProjector o ⊗ₖ (1 : Mat Pair)
  change (∑ a : Bit, (K * jointClock * Kᴴ) (a,i) (a,j)) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single i]
    · simp [K, Matrix.conjTranspose_apply]
    · intro k _ h
      simp [K,Ne.symm h]
    · simp
  · intro k _ h
    simp [K,Ne.symm h]
  · simp
def sign (o : Bit) : ℝ := if o=0 then 1 else -1

theorem selected_eq (o : Bit) :
    selected o = (1/2 : ℂ) • (mix + (sign o : ℂ) • crossOrder) := by
  ext i j
  rw [selected_entry]
  fin_cases o <;>
    norm_num [Fin.sum_univ_two, measured_clock, TemporalTest.orderProjector,
      Classification.plusDensity, Matrix.one_apply, sign] <;> ring


theorem operator_eq : TemporalTest.chshOperator = (Real.sqrt 2 : ℂ) • corr := by
  have hy : TemporalTest.y = axis y := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [TemporalTest.y,axis]
  have hz : TemporalTest.z = axis z := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [TemporalTest.z,Classification.pauliZ,axis]
  have hr : ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)/2 := by
    have h : (Real.sqrt 2 : ℂ) ^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    apply inv_eq_of_mul_eq_one_right; rw [← mul_div_assoc,← pow_two,h]; norm_num
  have subk (A B C : Mat Bit) : (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
    ext i j; simp [sub_mul]
  simp only [TemporalTest.chshOperator, TemporalTest.c10, TemporalTest.c11, TemporalTest.c20,
    TemporalTest.c21,hy,hz,hr,Matrix.smul_kronecker,subk,Matrix.add_kronecker,corr,pair]
  module

theorem corr_trace : corr.trace = 0 := by
  rw [corr, Matrix.trace_sub, pair_trace y y (by decide), pair_trace z z (by decide),sub_zero]

theorem corr_sq : corr * corr = (8 : ℂ) • mix := by
  norm_num [corr,mix,Matrix.mul_sub,Matrix.sub_mul,pair, ← Matrix.mul_kronecker_mul,
    axis_mul,phase,prod,val,both_neg, Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  module

theorem corr_mix : corr * mix = (1/2 : ℂ) • corr := by
  norm_num [corr,mix,Matrix.mul_smul, Matrix.mul_add, Matrix.sub_mul,pair, ← Matrix.mul_kronecker_mul,
    axis_mul,phase,prod,val,both_neg, Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  module

theorem selected_mass (o : Bit) : TemporalTest.mass (selected o) = 1/2 := by
  rw [TemporalTest.mass,selected_eq,crossOrder,Matrix.trace_smul,Matrix.trace_add,mix_trace,
    Matrix.trace_smul, Matrix.trace_smul,corr_trace]
  norm_num

theorem selected_score (o : Bit) : TemporalTest.conditionalCHSH (selected o) =
    sign o * (2 * Real.sqrt 2) := by
  rw [TemporalTest.conditionalCHSH,selected_mass,operator_eq,selected_eq,crossOrder,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    corr_mix,corr_sq]
  simp only [Matrix.trace_smul, Matrix.trace_add,corr_trace,mix_trace,smul_eq_mul]
  norm_num [Complex.mul_re,Complex.mul_im]; ring

