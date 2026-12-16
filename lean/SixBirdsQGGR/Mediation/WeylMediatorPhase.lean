import SixBirdsQGGR.Mediation.FixedMediatorWords
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! P2726 UNEXECUTED SOURCE. Exact cyclic shift/clock on the original Fin d
mediator and its chronological AGX,BGZ,AGX-adjoint,BGZ-adjoint word. The Weyl
equation is derived entrywise, including wrap-around, and the phase sign is
POSITIVE. Repeating n blocks returns omega^n with the entire original M
unchanged. Actual omega is exp(2*pi*i/d); no desired Weyl/circuit equation is
an input. All complex joint inputs and arbitrary mediator preparations are
retained. Odd-angle real-part bounds, phase-to-CNOT conversion, external
primitive admission, Tier3 and full original D2 are outside this packet.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.WeylMediatorPhase
open FixedMediatorWords

/-- Positive-angle, literal complex root of unity. -/
def omega (d : ℕ) : ℂ := Complex.exp (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I)

theorem omega_unit (d : ℕ) : star (omega d) * omega d = 1 := by
  change (starRingEnd ℂ) (Complex.exp (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I)) *
    Complex.exp (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have hz : (starRingEnd ℂ) (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hz, Complex.exp_zero]

theorem omega_pow (d n : ℕ) :
    omega d ^ n = Complex.exp (((2 * Real.pi * (n : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem omega_period (d : ℕ) (hd : 0 < d) : omega d ^ d = 1 := by
  rw [omega_pow]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hangle : 2 * Real.pi * (d : ℝ) / (d : ℝ) = 2 * Real.pi := by field_simp [hdR]
  rw [hangle]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

theorem unit_pow (z : ℂ) (hz : star z * z = 1) (n : ℕ) : star (z ^ n) * z ^ n = 1 := by
  rw [star_pow, ← mul_pow, hz, one_pow]

/-- Column j is the ket at finRotate d j. -/
def shift (d : ℕ) : CMatrix (Fin d) (Fin d) :=
  Equiv.Perm.permMatrix ℂ ((finRotate d)⁻¹)

theorem shift_entry (d : ℕ) (i j : Fin d) :
    shift d i j = if i = finRotate d j then 1 else 0 := by
  change ((finRotate d).symm.toPEquiv.toMatrix : CMatrix (Fin d) (Fin d)) i j = _
  rw [PEquiv.toMatrix_toPEquiv_eq]
  change (if (finRotate d).symm i = j then (1 : ℂ) else 0) = _
  simp only [Equiv.symm_apply_eq]

theorem shift_valid (d : ℕ) : IsEncoding (shift d) := by
  change (shift d)ᴴ * shift d = 1
  delta shift
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp only [mul_inv_cancel, Matrix.permMatrix_one]

def clock (d : ℕ) (z : ℂ) : CMatrix (Fin d) (Fin d) :=
  Matrix.diagonal (fun j => z ^ j.val)

theorem clock_valid (d : ℕ) (z : ℂ) (hz : star z * z = 1) : IsEncoding (clock d z) := by
  change (Matrix.diagonal (fun j : Fin d => z ^ j.val))ᴴ *
    Matrix.diagonal (fun j : Fin d => z ^ j.val) = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun j : Fin d => star (z ^ j.val) * z ^ j.val) = 1
  have h : (fun j : Fin d => star (z ^ j.val) * z ^ j.val) = fun _ => (1 : ℂ) := by
    funext j
    exact unit_pow z hz j.val
  rw [h, Matrix.diagonal_one]

/-- The only wrap-around input is z^d=1; this is not a supplied Weyl law. -/
theorem weight_shift (d : ℕ) (z : ℂ) (hperiod : z ^ d = 1) (j : Fin d) :
    z ^ (finRotate d j).val = z * z ^ j.val := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases hj : j = Fin.last n
    · subst j
      simp only [if_pos rfl, Fin.val_last, pow_zero]
      simpa only [pow_succ, mul_comm] using hperiod.symm
    · rw [if_neg hj, pow_succ, mul_comm]

/-- Actual matrix Weyl equation ZX=zXZ, with the positive sign convention. -/
theorem weyl (d : ℕ) (z : ℂ) (hperiod : z ^ d = 1) :
    clock d z * shift d = z • (shift d * clock d z) := by
  ext i j
  change (Matrix.diagonal (fun k : Fin d => z ^ k.val) * shift d) i j =
    z * (shift d * Matrix.diagonal (fun k : Fin d => z ^ k.val)) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, shift_entry]
  by_cases hij : i = finRotate d j
  · subst i
    rw [if_pos rfl, weight_shift d z hperiod j]
    simp only [mul_one, one_mul]
  · simp only [if_neg hij, mul_zero, zero_mul]

theorem commutator (d : ℕ) (z : ℂ) (hz : star z * z = 1) (hperiod : z ^ d = 1) :
    (clock d z)ᴴ * (shift d)ᴴ * clock d z * shift d = z • (1 : CMatrix (Fin d) (Fin d)) := by
  have hx : (shift d)ᴴ * shift d = 1 := shift_valid d
  have hc : (clock d z)ᴴ * clock d z = 1 := clock_valid d z hz
  calc
    _ = (clock d z)ᴴ * ((shift d)ᴴ * (clock d z * shift d)) := by
      simp only [Matrix.mul_assoc]
    _ = (clock d z)ᴴ * ((shift d)ᴴ * (z • (shift d * clock d z))) := by rw [weyl d z hperiod]
    _ = z • ((clock d z)ᴴ * (((shift d)ᴴ * shift d) * clock d z)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = z • 1 := by rw [hx, Matrix.one_mul, hc]

def xControl (d : ℕ) (a : Qubit) : CMatrix (Fin d) (Fin d) := if a = 0 then 1 else shift d
def zControl (d : ℕ) (z : ℂ) (b : Qubit) : CMatrix (Fin d) (Fin d) := if b = 0 then 1 else clock d z

theorem xControl_valid (d : ℕ) (a : Qubit) : IsEncoding (xControl d a) := by
  fin_cases a
  · change (1 : CMatrix (Fin d) (Fin d))ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact shift_valid d

theorem zControl_valid (d : ℕ) (z : ℂ) (hz : star z * z = 1) (b : Qubit) :
    IsEncoding (zControl d z b) := by
  fin_cases b
  · change (1 : CMatrix (Fin d) (Fin d))ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact clock_valid d z hz

/-- Chronological list; the two adjoint controls are actual local letters. -/
def word (d : ℕ) (z : ℂ) : List (Letter (Fin d)) :=
  [.ag (xControl d), .bg (zControl d z),
   .ag (fun a => (xControl d a)ᴴ), .bg (fun b => (zControl d z b)ᴴ)]

theorem word_legal (d : ℕ) (z : ℂ) (hz : star z * z = 1) : LegalWord (word d z) := by
  intro l hl
  simp only [word, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact xControl_valid d
  · exact zControl_valid d z hz
  · exact fun a => encoding_adjoint _ (xControl_valid d a)
  · exact fun b => encoding_adjoint _ (zControl_valid d z hz b)

def phaseTable (d : ℕ) (z : ℂ) (x : Path) : CMatrix (Fin d) (Fin d) :=
  z ^ (x.1.val * x.2.val) • 1

theorem phaseTable_valid (d : ℕ) (z : ℂ) (hz : star z * z = 1) :
    ∀ x, IsEncoding (phaseTable d z x) :=
  ControlledSchur.phased_isometry (fun x : Path => z ^ (x.1.val * x.2.val))
    (fun _ => (1 : CMatrix (Fin d) (Fin d)))
    (fun x => unit_pow z hz (x.1.val * x.2.val))
    (fun _ => by
      change (1 : CMatrix (Fin d) (Fin d))ᴴ * 1 = 1
      simp only [Matrix.conjTranspose_one, Matrix.one_mul])

theorem word_table (d : ℕ) (z : ℂ) (hz : star z * z = 1) (hperiod : z ^ d = 1) :
    wordBranch (word d z) = phaseTable d z := by
  have hx : (shift d)ᴴ * shift d = 1 := shift_valid d
  have hc : (clock d z)ᴴ * clock d z = 1 := clock_valid d z hz
  have hcomm := commutator d z hz hperiod
  funext x
  rcases x with ⟨a,b⟩
  change ((((1 * (zControl d z b)ᴴ) * (xControl d a)ᴴ) * zControl d z b) * xControl d a) = _
  fin_cases a <;> fin_cases b <;>
    norm_num [xControl, zControl, phaseTable, hx, hc, hcomm]

theorem wordBranch_append {A : Type*} [Fintype A] [DecidableEq A]
    (w v : List (Letter A)) (x : Path) :
    wordBranch (w ++ v) x = wordBranch v x * wordBranch w x := by
  induction w with
  | nil =>
    change wordBranch v x = wordBranch v x * 1
    exact (Matrix.mul_one _).symm
  | cons l w ih =>
    change wordBranch (w ++ v) x * branch l x = wordBranch v x * (wordBranch w x * branch l x)
    rw [ih, Matrix.mul_assoc]

def repeatWord (d : ℕ) (z : ℂ) : ℕ → List (Letter (Fin d)) :=
  fun n => (List.replicate n (word d z)).flatten

theorem repeatWord_legal (d : ℕ) (z : ℂ) (hz : star z * z = 1) (n : ℕ) :
    LegalWord (repeatWord d z n) := by
  induction n with
  | zero =>
    intro l hl
    change l ∈ [] at hl
    exact (List.not_mem_nil hl).elim
  | succ n ih =>
    intro l hl
    change l ∈ word d z ++ repeatWord d z n at hl
    rcases List.mem_append.mp hl with hw | hn
    · exact word_legal d z hz l hw
    · exact ih l hn

theorem repeatWord_length (d n : ℕ) (z : ℂ) : (repeatWord d z n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (word d z ++ repeatWord d z n).length = 4 * (n + 1)
    rw [List.length_append, ih]
    change 4 + 4 * n = 4 * (n + 1)
    omega

theorem repeatWord_table (d : ℕ) (z : ℂ) (hz : star z * z = 1)
    (hperiod : z ^ d = 1) (n : ℕ) :
    wordBranch (repeatWord d z n) = phaseTable d (z ^ n) := by
  induction n with
  | zero =>
    funext x
    change (1 : CMatrix (Fin d) (Fin d)) = (z ^ 0) ^ (x.1.val * x.2.val) • 1
    simp only [pow_zero, one_pow, one_smul]
  | succ n ih =>
    funext x
    change wordBranch (word d z ++ repeatWord d z n) x = _
    rw [wordBranch_append, ih, word_table d z hz hperiod]
    change (((z ^ n) ^ (x.1.val * x.2.val)) • (1 : CMatrix (Fin d) (Fin d))) *
      ((z ^ (x.1.val * x.2.val)) • 1) = (z ^ (n + 1)) ^ (x.1.val * x.2.val) • 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    apply congrArg (fun c : ℂ => c • (1 : CMatrix (Fin d) (Fin d)))
    rw [← mul_pow, ← pow_succ]

def actualWord (d n : ℕ) : List (Letter (Fin d)) := repeatWord d (omega d) n
def actualPhase (d n : ℕ) : Path → CMatrix (Fin d) (Fin d) := phaseTable d (omega d ^ n)

theorem actual_weyl (d : ℕ) (hd : 0 < d) :
    clock d (omega d) * shift d = omega d • (shift d * clock d (omega d)) :=
  weyl d (omega d) (omega_period d hd)

theorem actual_commutator (d : ℕ) (hd : 0 < d) :
    (clock d (omega d))ᴴ * (shift d)ᴴ * clock d (omega d) * shift d =
      omega d • (1 : CMatrix (Fin d) (Fin d)) :=
  commutator d (omega d) (omega_unit d) (omega_period d hd)

theorem actualWord_length (d n : ℕ) : (actualWord d n).length = 4 * n :=
  repeatWord_length d n (omega d)

theorem actualWord_legal (d n : ℕ) : LegalWord (actualWord d n) := repeatWord_legal d (omega d) (omega_unit d) n
theorem actualPhase_valid (d n : ℕ) : ∀ x, IsEncoding (actualPhase d n x) :=
  phaseTable_valid d (omega d ^ n) (unit_pow (omega d) (omega_unit d) n)

theorem actualWord_table (d : ℕ) (hd : 0 < d) (n : ℕ) :
    wordBranch (actualWord d n) = actualPhase d n :=
  repeatWord_table d (omega d) (omega_unit d) (omega_period d hd) n

theorem actual_operator (d : ℕ) (hd : 0 < d) (n : ℕ) :
    wordMatrix (actualWord d n) = ControlledSchur.controlled (actualPhase d n) := by
  rw [word_dictionary, actualWord_table d hd n]

theorem actual_gate_local (d n : ℕ) (l : Letter (Fin d)) (_hl : l ∈ actualWord d n) :
    (∃ T : CMatrix (Qubit × Fin d) (Qubit × Fin d),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ∨
    (∃ T : CMatrix (Qubit × Fin d) (Qubit × Fin d),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) := gate_local l

theorem actual_joint_return (d : ℕ) (hd : 0 < d) (n : ℕ)
    (T : CMatrix (Whole (Fin d)) (Whole (Fin d))) :
    wordMatrix (actualWord d n) * T * (wordMatrix (actualWord d n))ᴴ =
      ControlledSchur.controlled (actualPhase d n) * T *
        (ControlledSchur.controlled (actualPhase d n))ᴴ := by
  rw [actual_operator d hd n]

theorem actual_schur_return (d : ℕ) (hd : 0 < d) (n : ℕ)
    (R : CMatrix Path Path) (S : CMatrix (Fin d) (Fin d)) :
    partialTraceRight (evolved (actualWord d n) R S) =
      ControlledSchur.schur (ControlledSchur.gram S (actualPhase d n)) R := by
  rw [schur_return, actualWord_table d hd n]

theorem actual_native_joint (d : ℕ) (hd : 0 < d) (n : ℕ) (τ : Density (Whole (Fin d))) :
    (runDensity (actualWord d n) (actualWord_legal d n) τ).matrix =
      ControlledSchur.controlled (actualPhase d n) * τ.matrix *
        (ControlledSchur.controlled (actualPhase d n))ᴴ := by
  rw [run_matrix, actual_operator d hd n]

theorem actual_native_density (d : ℕ) (hd : 0 < d) (n : ℕ)
    (ρ : Density Path) (σ : Density (Fin d)) :
    ((runDensity (actualWord d n) (actualWord_legal d n) (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ (actualPhase d n) (actualPhase_valid d n) ρ).matrix := by
  change partialTraceRight (runDensity (actualWord d n) (actualWord_legal d n) (ρ.tensor σ)).matrix =
    partialTraceRight (ControlledSchur.controlled (actualPhase d n) * (ρ.matrix ⊗ₖ σ.matrix) *
      (ControlledSchur.controlled (actualPhase d n))ᴴ)
  rw [run_matrix, actual_operator d hd n]
  rfl

theorem actual_native_channel (d : ℕ) (hd : 0 < d) (n : ℕ)
    (ρ : Density Path) (σ : Density (Fin d)) :
    ((runDensity (actualWord d n) (actualWord_legal d n) (ρ.tensor σ)).marginalRight).matrix =
      ((ControlledSchur.channel σ (actualPhase d n) (actualPhase_valid d n)).apply ρ).matrix := by
  rw [actual_native_density d hd n]
  exact (ControlledSchur.channel_density_matrix σ _ _ ρ).symm

end SixBirdsQGGR.Mediation.WeylMediatorPhase

#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.omega_unit
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.omega_pow
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.omega_period
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.shift_valid
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.clock_valid
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.weight_shift
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.weyl
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.commutator
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.word_legal
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.word_table
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.repeatWord_legal
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.repeatWord_length
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.repeatWord_table
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_weyl
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_commutator
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actualWord_length
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_operator
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_gate_local
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_joint_return
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_schur_return
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_native_joint
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_native_density
#print axioms SixBirdsQGGR.Mediation.WeylMediatorPhase.actual_native_channel

end
