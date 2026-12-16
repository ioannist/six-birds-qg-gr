import SixBirdsQGGR.Verdict.Semantics

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

abbrev Pair := Classification.Path
abbrev Bit := Qubit
abbrev Quad := Pair × Pair
abbrev Mat (α : Type) := CMatrix α α

/-- Single-qubit Pauli matrices, and the multiplication phases. -/
inductive Axis where
  | e | x | z | y
  deriving DecidableEq, Repr
open Axis

def axis : Axis → Mat Bit
  | e => 1
  | x => !![0, 1; 1, 0]
  | z => !![1, 0; 0, -1]
  | y => !![0, -Complex.I; Complex.I, 0]

inductive Ph where
  | p | m | i | j
  deriving DecidableEq, Repr
open Ph

def val : Ph → ℂ
  | p => 1
  | m => -1
  | i => Complex.I
  | j => -Complex.I

def times : Ph → Ph → Ph
  | p, a => a
  | m, p => m | m, m => p | m, i => j | m, j => i
  | i, p => i | i, m => j | i, i => m | i, j => p
  | j, p => j | j, m => i | j, i => p | j, j => m

def prod : Axis → Axis → Axis
  | e, a => a | a, e => a
  | x, z | z, x => y
  | z, y | y, z => x
  | x, y | y, x => z
  | _, _ => e

def phase : Axis → Axis → Ph
  | x, z | z, y | y, x => j
  | z, x | y, z | x, y => i
  | _, _ => p

theorem val_times (a b : Ph) : val (times a b) = val a * val b := by
  cases a <;> cases b <;> simp [times, val]

theorem axis_mul (a b : Axis) : axis a * axis b = val (phase a b) • axis (prod a b) := by
  cases a <;> cases b <;> ext u v <;> fin_cases u <;> fin_cases v <;>
    simp [axis, phase, prod, val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem axis_adj (a : Axis) : (axis a)ᴴ = axis a := by
  cases a <;> ext u v <;> fin_cases u <;> fin_cases v <;> simp [axis]

theorem axis_sq (a : Axis) : axis a * axis a = 1 := by
  rw [axis_mul]
  cases a <;> simp [phase, prod, val, axis]

/-- Pauli tensor in matter A,B and the two internal mediator bits C,D. -/
structure Spin where
  a : Axis
  b : Axis
  c : Axis
  d : Axis
  deriving DecidableEq, Repr

def pair (a b : Axis) : Mat Pair := axis a ⊗ₖ axis b
def pa (k : Spin) : Mat Quad := pair k.a k.b ⊗ₖ pair k.c k.d

def cat (k l : Spin) : Spin :=
  ⟨prod k.a l.a, prod k.b l.b, prod k.c l.c, prod k.d l.d⟩
def twist (k l : Spin) : Ph :=
  times (times (phase k.c l.c) (phase k.d l.d)) (times (phase k.a l.a) (phase k.b l.b))

theorem pa_mul (k l : Spin) : pa k * pa l = val (twist k l) • pa (cat k l) := by
  simp only [pa, pair, ← Matrix.mul_kronecker_mul, axis_mul,
    Matrix.kronecker_smul, Matrix.smul_kronecker, smul_smul, cat, twist, val_times]
  congr 1
  ring

@[simp] theorem pa_adj (k : Spin) : (pa k)ᴴ = pa k := by
  simp only [pa, pair, Matrix.conjTranspose_kronecker, axis_adj]

@[simp] theorem pa_sq (k : Spin) : pa k * pa k = 1 := by
  simp only [pa, pair, ← Matrix.mul_kronecker_mul, axis_sq, Matrix.one_kronecker_one]

theorem pa_rev (k l : Spin) :
    pa l * pa k = star (val (twist k l)) • pa (cat k l) := by
  simpa only [Matrix.conjTranspose_mul, pa_adj, Matrix.conjTranspose_smul] using
    congrArg Matrix.conjTranspose (pa_mul k l)

abbrev Uni {α : Type} [Fintype α] [DecidableEq α] (U : Mat α) :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

variable {α : Type} [Fintype α] [DecidableEq α]

theorem uni_one : Uni (1 : Mat α) := by simp [Uni]
theorem uni_adj {A : Mat α} (ha : Uni A) : Uni Aᴴ := by
  rw [Uni, Matrix.conjTranspose_conjTranspose]
  exact ha.symm

theorem uni_mul {A B : Mat α} (ha : Uni A) (hb : Uni B) : Uni (A * B) := by
  rw [Uni, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ,
    ha.1, Matrix.one_mul, hb.1, Matrix.mul_assoc, ← Matrix.mul_assoc B,
    hb.2, Matrix.one_mul, ha.2]
  exact ⟨rfl, rfl⟩

def act (U M : Mat α) : Mat α := U * M * Uᴴ

@[simp] theorem act_one (A : Mat α) : act 1 A = A := by simp [act]
omit [DecidableEq α] in
theorem act_mul (A B M : Mat α) : act (A * B) M = act A (act B M) := by
  simp only [act, Matrix.conjTranspose_mul, Matrix.mul_assoc]
omit [DecidableEq α] in
theorem act_add (A M N : Mat α) : act A (M + N) = act A M + act A N := by
  simp only [act, Matrix.mul_add, Matrix.add_mul]
omit [DecidableEq α] in
theorem act_smul (A M : Mat α) (z : ℂ) : act A (z • M) = z • act A M := by
  simp only [act, Matrix.mul_smul, Matrix.smul_mul]
omit [DecidableEq α] in
theorem act_sum {ι : Type} (A : Mat α) (s : Finset ι) (M : ι → Mat α) :
    act A (∑ i ∈ s, M i) = ∑ i ∈ s, act A (M i) := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq α] in
theorem act_phase (A M : Mat α) (z : ℂ) (hz : z * star z = 1) :
    act (z • A) M = act A M := by
  rw [mul_comm] at hz
  simp only [act, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul]

theorem uni_phase (A : Mat α) (h : Uni A) (z : ℂ) (hz : z * star z = 1) :
    Uni (z • A) := by
  have hz' : star z * z = 1 := (mul_comm _ _).trans hz
  simp only [Uni, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hz, hz', one_smul, h.1, h.2, and_self]

