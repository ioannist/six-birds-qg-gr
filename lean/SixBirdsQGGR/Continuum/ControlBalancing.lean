import SixBirdsQGGR.Continuum.ActualCorrelatedPayload
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! SOURCE ONLY. Exact control filtering on the ORIGINAL growing correlated
carrier. This is a trace-one map ON the specified marginal fibers, not a
trace-preserving channel on every input. Fixed-stage analyticity is proved;
no all-growing norm, entropy calculus, dynamics or original C1 closure follows. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Topology ContDiff

namespace SixBirdsQGGR.Continuum.ControlBalancing
open ActualCorrelatedStages

section FiniteMatrices
variable {I : Type*} [Fintype I] [DecidableEq I]

def weighted (f : I → ℝ) (A : CMatrix I I) : CMatrix I I :=
  Matrix.diagonal (fun i => (f i : ℂ)) * A *
    (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ

theorem weighted_entry (f : I → ℝ) (A : CMatrix I I) (i j : I) :
    weighted f A i j = (f i : ℂ) * A i j * (f j : ℂ) := by
  rw [weighted,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (f i : ℂ) * A i j * star (f j : ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal]

theorem weighted_positive (f : I → ℝ) (A : CMatrix I I) (hA : A.PosSemidef) :
    (weighted f A).PosSemidef :=
  hA.mul_mul_conjTranspose_same (Matrix.diagonal (fun i => (f i : ℂ)))

theorem weighted_diagonal (f d : I → ℝ) :
    weighted f (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => ((f i * d i * f i : ℝ) : ℂ)) := by
  ext i j
  rw [weighted_entry]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    simp only [Complex.ofReal_mul]
  · simp only [Matrix.diagonal_apply, hij, if_false, mul_zero, zero_mul]

/-- Full arbitrary-COMPLEX inverse, without PSD, rank or correlation premises. -/
theorem weighted_inverse (f g : I → ℝ) (h : ∀ i, f i * g i = 1)
    (A : CMatrix I I) : weighted f (weighted g A) = A := by
  ext i j
  rw [weighted_entry,weighted_entry]
  have hi : (f i : ℂ) * (g i : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,h i,Complex.ofReal_one]
  have hj : (f j : ℂ) * (g j : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,h j,Complex.ofReal_one]
  calc
    (f i : ℂ) * ((g i : ℂ) * A i j * (g j : ℂ)) * (f j : ℂ) =
        ((f i : ℂ) * (g i : ℂ)) * A i j * ((f j : ℂ) * (g j : ℂ)) := by ring
    _ = A i j := by rw [hi,hj,one_mul,mul_one]

end FiniteMatrices

def stage (n : ℕ) (f : Process.Qubit → ℝ) (A : CMatrix (Source n) (Source n)) :
    CMatrix (Source n) (Source n) := weighted (fun i : Source n => f i.1) A

theorem stage_entry (n : ℕ) (f : Process.Qubit → ℝ)
    (A : CMatrix (Source n) (Source n)) (i j : Source n) :
    stage n f A i j = (f i.1 : ℂ) * A i j * (f j.1 : ℂ) :=
  weighted_entry _ A i j

theorem filter_tensor (n : ℕ) (f : Process.Qubit → ℝ) :
    Matrix.diagonal (fun i : Source n => (f i.1 : ℂ)) =
      (Matrix.diagonal (fun c : Process.Qubit => (f c : ℂ))) ⊗ₖ
        (1 : CMatrix (Spectator n) (Spectator n)) := by
  rw [show (1 : CMatrix (Spectator n) (Spectator n)) =
    Matrix.diagonal (fun _ => (1 : ℂ)) from Matrix.diagonal_one.symm,
    Matrix.diagonal_kronecker_diagonal]
  simp only [mul_one]

/-- The operation acts only on the ORIGINAL control; the entire spectator
register is the identity. It need not be a deterministic CPTP operation. -/
theorem stage_tensor_operation (n : ℕ) (f : Process.Qubit → ℝ)
    (A : CMatrix (Source n) (Source n)) :
    stage n f A =
      ((Matrix.diagonal (fun c : Process.Qubit => (f c : ℂ))) ⊗ₖ
        (1 : CMatrix (Spectator n) (Spectator n))) * A *
      ((Matrix.diagonal (fun c : Process.Qubit => (f c : ℂ))) ⊗ₖ
        (1 : CMatrix (Spectator n) (Spectator n)))ᴴ := by
  simp only [stage,weighted,filter_tensor]

theorem stage_positive (n : ℕ) (f : Process.Qubit → ℝ)
    (A : CMatrix (Source n) (Source n)) (hA : A.PosSemidef) :
    (stage n f A).PosSemidef := weighted_positive _ A hA

theorem restrict_stage (n : ℕ) (f : Process.Qubit → ℝ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) :
    restrict n (stage (n+1) f A) = stage n f (restrict n A) := by
  ext i j
  dsimp only [restrict]
  simp only [stage_entry]
  dsimp only [restrict]
  rw [Finset.mul_sum,Finset.sum_mul]

theorem control_stage (n : ℕ) (f : Process.Qubit → ℝ)
    (A : CMatrix (Source n) (Source n)) :
    control n (stage n f A) = weighted f (control n A) := by
  ext i j
  rw [weighted_entry]
  change (∑ r : Spectator n, stage n f A (i,r) (j,r)) =
    (f i : ℂ) * (∑ r : Spectator n, A (i,r) (j,r)) * (f j : ℂ)
  simp only [stage_entry]
  rw [Finset.mul_sum,Finset.sum_mul]

def mass (q : ℝ) (c : Process.Qubit) : ℝ := if c = 0 then q else 1-q
def qDiagonal (q : ℝ) : CMatrix Process.Qubit Process.Qubit :=
  Matrix.diagonal (fun c => (mass q c : ℂ))
def amplitude (q : ℝ) (c : Process.Qubit) : ℝ := Real.sqrt (2 * mass q c)
def inverseAmplitude (q : ℝ) (c : Process.Qubit) : ℝ := (amplitude q c)⁻¹

theorem mass_pos {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) : 0 < mass q c := by
  fin_cases c <;> norm_num [mass] <;> linarith

theorem amplitude_pos {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    0 < amplitude q c :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (mass_pos hq c))

theorem amplitude_square {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    amplitude q c * amplitude q c = 2 * mass q c :=
  Real.mul_self_sqrt (mul_nonneg (by norm_num) (mass_pos hq c).le)

theorem inverse_amplitude_mul {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    inverseAmplitude q c * amplitude q c = 1 :=
  inv_mul_cancel₀ (amplitude_pos hq c).ne'

theorem amplitude_mul_inverse {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    amplitude q c * inverseAmplitude q c = 1 :=
  mul_inv_cancel₀ (amplitude_pos hq c).ne'

theorem mass_half (c : Process.Qubit) : mass (1/2) c = 1/2 := by
  fin_cases c <;> norm_num [mass]

theorem half_diagonal : half.matrix = qDiagonal (1/2) := by
  ext i j
  dsimp only [half]
  fin_cases i <;> fin_cases j <;>
    norm_num [qDiagonal,mass,Matrix.smul_apply,Matrix.one_apply,
      Matrix.diagonal_apply,Complex.real_smul,smul_eq_mul]

theorem qDiagonal_trace (q : ℝ) : Matrix.trace (qDiagonal q) = 1 := by
  change (∑ c : Process.Qubit, qDiagonal q c c) = 1
  simp only [qDiagonal,Matrix.diagonal_apply_eq,Fin.sum_univ_two,mass]
  norm_num <;> ring

theorem weighted_center {q : ℝ} (hq : 0 < q ∧ q < 1) :
    weighted (amplitude q) half.matrix = qDiagonal q := by
  rw [half_diagonal]
  dsimp only [qDiagonal]
  rw [weighted_diagonal]
  apply congrArg Matrix.diagonal
  funext c
  rw [mass_half]
  apply congrArg Complex.ofReal
  nlinarith [amplitude_square hq c]

theorem weighted_uncenter {q : ℝ} (hq : 0 < q ∧ q < 1) :
    weighted (inverseAmplitude q) (qDiagonal q) = half.matrix := by
  rw [← weighted_center hq]
  exact weighted_inverse _ _ (inverse_amplitude_mul hq) half.matrix

def Centered (B : SourceMatrices) : Prop :=
  B ∈ compatible ∧ control 0 (B 0) = half.matrix
def Fiber (q : ℝ) (A : SourceMatrices) : Prop :=
  A ∈ compatible ∧ control 0 (A 0) = qDiagonal q

def balance (q : ℝ) (B : SourceMatrices) : SourceMatrices :=
  fun n => stage n (amplitude q) (B n)
def unbalance (q : ℝ) (A : SourceMatrices) : SourceMatrices :=
  fun n => stage n (inverseAmplitude q) (A n)

theorem noise_centered : Centered (fun n => (noise n).matrix) :=
  ⟨noise_compatible,noise_control 0⟩

theorem balance_control {q : ℝ} (hq : 0 < q ∧ q < 1)
    (B : SourceMatrices) (hB : Centered B) (n : ℕ) :
    control n (balance q B n) = qDiagonal q := by
  dsimp only [balance]
  rw [control_stage,control_eq_initial B hB.1 n,hB.2,weighted_center hq]

theorem unbalance_control {q : ℝ} (hq : 0 < q ∧ q < 1)
    (A : SourceMatrices) (hA : Fiber q A) (n : ℕ) :
    control n (unbalance q A n) = half.matrix := by
  dsimp only [unbalance]
  rw [control_stage,control_eq_initial A hA.1 n,hA.2,weighted_uncenter hq]

theorem balance_mem {q : ℝ} (hq : 0 < q ∧ q < 1)
    (B : SourceMatrices) (hB : Centered B) : Fiber q (balance q B) := by
  refine ⟨⟨?_,?_⟩,balance_control hq B hB 0⟩
  · intro n
    refine ⟨stage_positive n _ _ (hB.1.1 n).1,?_⟩
    calc
      Matrix.trace (balance q B n) = Matrix.trace (control n (balance q B n)) :=
        (trace_partialTraceRight _).symm
      _ = 1 := by rw [balance_control hq B hB n,qDiagonal_trace]
  · intro n
    dsimp only [balance]
    rw [restrict_stage,hB.1.2 n]

theorem unbalance_mem {q : ℝ} (hq : 0 < q ∧ q < 1)
    (A : SourceMatrices) (hA : Fiber q A) : Centered (unbalance q A) := by
  refine ⟨⟨?_,?_⟩,unbalance_control hq A hA 0⟩
  · intro n
    refine ⟨stage_positive n _ _ (hA.1.1 n).1,?_⟩
    calc
      Matrix.trace (unbalance q A n) = Matrix.trace (control n (unbalance q A n)) :=
        (trace_partialTraceRight _).symm
      _ = 1 := by rw [unbalance_control hq A hA n,half.trace_one]
  · intro n
    dsimp only [unbalance]
    rw [restrict_stage,hA.1.2 n]

/-- Both directions hold on ALL complex matrices before positivity is used. -/
theorem unbalance_balance {q : ℝ} (hq : 0 < q ∧ q < 1) (B : SourceMatrices) :
    unbalance q (balance q B) = B := by
  funext n
  exact weighted_inverse (fun i : Source n => inverseAmplitude q i.1)
    (fun i : Source n => amplitude q i.1) (fun i => inverse_amplitude_mul hq i.1) (B n)

theorem balance_unbalance {q : ℝ} (hq : 0 < q ∧ q < 1) (A : SourceMatrices) :
    balance q (unbalance q A) = A := by
  funext n
  exact weighted_inverse (fun i : Source n => amplitude q i.1)
    (fun i : Source n => inverseAmplitude q i.1) (fun i => amplitude_mul_inverse hq i.1) (A n)

/-- Every independently lawful correlated fiber member is covered, including
singular states. No image-defined admission, product or rank premise. -/
theorem every_fiber_covered {q : ℝ} (hq : 0 < q ∧ q < 1)
    (A : SourceMatrices) (hA : Fiber q A) :
    ∃ B : SourceMatrices, Centered B ∧ balance q B = A :=
  ⟨unbalance q A,unbalance_mem hq A hA,balance_unbalance hq A⟩

theorem every_center_returned {q : ℝ} (hq : 0 < q ∧ q < 1)
    (B : SourceMatrices) (hB : Centered B) :
    Fiber q (balance q B) ∧ unbalance q (balance q B) = B :=
  ⟨balance_mem hq B hB,unbalance_balance hq B⟩

theorem fiber_nonempty {q : ℝ} (hq : 0 < q ∧ q < 1) :
    ∃ A : SourceMatrices, Fiber q A :=
  ⟨balance q (fun n => (noise n).matrix),balance_mem hq _ noise_centered⟩

/-- Real analytic square-root amplitudes on the actual open control chart. -/
theorem amplitude_analyticAt {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    AnalyticAt ℝ (fun t : ℝ => amplitude t c) q := by
  have hm : ContDiffAt ℝ ω (fun t : ℝ => 2 * mass t c) q := by
    by_cases hc : c = 0
    · simpa only [mass,if_pos hc] using
        (contDiffAt_const.mul contDiffAt_id : ContDiffAt ℝ ω (fun t : ℝ => 2*t) q)
    · simpa only [mass,if_neg hc] using
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id) :
          ContDiffAt ℝ ω (fun t : ℝ => 2*(1-t)) q)
  exact (hm.sqrt (mul_pos (by norm_num) (mass_pos hq c)).ne').analyticAt

theorem inverseAmplitude_analyticAt {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    AnalyticAt ℝ (fun t : ℝ => inverseAmplitude t c) q :=
  (amplitude_analyticAt hq c).inv (amplitude_pos hq c).ne'

theorem balance_entry_analyticAt {q : ℝ} (hq : 0 < q ∧ q < 1)
    (B : SourceMatrices) (n : ℕ) (i j : Source n) :
    AnalyticAt ℝ (fun t : ℝ => balance t B n i j) q := by
  have he : (fun t : ℝ => balance t B n i j) =
      (fun t : ℝ => (amplitude t i.1 : ℂ) * B n i j * (amplitude t j.1 : ℂ)) :=
    funext fun t => stage_entry n (amplitude t) (B n) i j
  rw [he]
  have hi : AnalyticAt ℝ (fun t : ℝ => (amplitude t i.1 : ℂ)) q :=
    (Complex.ofRealCLM.analyticAt (amplitude q i.1)).comp
      (f := fun t : ℝ => amplitude t i.1) (x := q) (amplitude_analyticAt hq i.1)
  have hj : AnalyticAt ℝ (fun t : ℝ => (amplitude t j.1 : ℂ)) q :=
    (Complex.ofRealCLM.analyticAt (amplitude q j.1)).comp
      (f := fun t : ℝ => amplitude t j.1) (x := q) (amplitude_analyticAt hq j.1)
  exact (hi.mul analyticAt_const).mul hj

open scoped Matrix.Norms.Elementwise

theorem balance_stage_analyticAt {q : ℝ} (hq : 0 < q ∧ q < 1)
    (B : SourceMatrices) (n : ℕ) : AnalyticAt ℝ (fun t : ℝ => balance t B n) q := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact balance_entry_analyticAt hq B n i j

end SixBirdsQGGR.Continuum.ControlBalancing

#print axioms SixBirdsQGGR.Continuum.ControlBalancing.stage_tensor_operation
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.restrict_stage
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.control_stage
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.balance_mem
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.unbalance_mem
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.unbalance_balance
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.balance_unbalance
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.every_fiber_covered
#print axioms SixBirdsQGGR.Continuum.ControlBalancing.balance_stage_analyticAt
