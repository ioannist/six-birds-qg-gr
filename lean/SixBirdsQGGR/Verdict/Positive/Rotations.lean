import SixBirdsQGGR.Verdict.Positive.Frames

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis Ph

/-- Either a quarter turn or the rotation with cosine 4/5. -/
structure Turn where
  k : Spin
  wide : Bool
  rev : Bool
  deriving DecidableEq, Repr

namespace Turn

def inv (t : Turn) : Turn := {t with rev := !t.rev}

def u (t : Turn) : ℂ :=
  if t.wide then 4/5 else (1 + if t.rev then -Complex.I else Complex.I)/2

def v (t : Turn) : ℂ := (if t.rev then -Complex.I else Complex.I) *
  (if t.wide then 3/5 else t.u)

def rot (t : Turn) : Mat Quad := t.u • (1 : Mat Quad) + t.v • pa t.k

theorem rot_inv (t : Turn) : t.inv.rot = t.rotᴴ := by
  obtain ⟨k, (_|_), (_|_)⟩ := t <;>
    simp [rot, inv, u, v, Matrix.conjTranspose_smul]

theorem norm (t : Turn) : t.u * star t.u + t.v * star t.v = 1 ∧
    t.u * star t.v + t.v * star t.u = 0 := by
  obtain ⟨k, (_|_), (_|_)⟩ := t <;>
    norm_num [u, v, Complex.star_def, Complex.ext_iff]

theorem rot_mul_adj (t : Turn) : t.rot * t.rotᴴ = 1 := by
  rw [← one_smul ℂ (1 : Mat Quad)] -- scalar normalisation
  conv_rhs => rw [← t.norm.1]
  have h : (t.u * star t.v + t.v * star t.u) • pa t.k = 0 := by
    rw [t.norm.2, zero_smul]
  rw [← add_zero ((t.u * star t.u + t.v * star t.v) • (1 : Mat Quad)), ← h]
  simp only [rot, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pa_adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, pa_sq]
  module

theorem uni (t : Turn) : Uni t.rot := by
  refine ⟨?_, t.rot_mul_adj⟩
  simpa only [rot_inv, Matrix.conjTranspose_conjTranspose] using t.inv.rot_mul_adj

def denom (t : Turn) : ℤ := if t.wide then 25 else 1

def factor (t : Turn) (r : Ph) : ℤ :=
  (if t.rev then -1 else 1) * (if r == i then -1 else 1) *
    (if t.wide then 24 else 1)

def realPh (r : Ph) : Bool := r == p || r == m

def keep (t : Turn) : ℤ := if t.wide then 7 else 0
theorem anti (t : Turn) (r : Ph) (h : realPh r = false) :
    (t.denom : ℂ) * (t.u * star t.u - t.v * star t.v) = (t.keep : ℂ) ∧
    (t.denom : ℂ) * (t.v * star t.u - t.u * star t.v) * val r = (t.factor r : ℂ) := by
  obtain ⟨k, (_|_), (_|_)⟩ := t <;> cases r <;>
    first | contradiction | norm_num [show Ph.j ≠ Ph.i by decide, val, denom, factor, keep, u, v, Complex.star_def, Complex.ext_iff]

theorem act_real (t : Turn) (l : Spin) (h : realPh (twist t.k l) = true) :
    act t.rot (pa l) = pa l := by
  have hcomm : pa l * pa t.k = pa t.k * pa l := by
    rw [pa_rev t.k l, pa_mul t.k l]
    cases he : twist t.k l <;> rw [he] at h <;> first | contradiction | simp [val]
  have hu : t.rot * pa l = pa l * t.rot := by
    rw [rot, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcomm]
  rw [act, hu, Matrix.mul_assoc, t.uni.2, Matrix.mul_one]

theorem act_imag (t : Turn) (l : Spin) (h : realPh (twist t.k l) = false) :
    (t.denom : ℂ) • act t.rot (pa l) =
      (t.keep : ℂ) • pa l + (t.factor (twist t.k l) : ℂ) • pa (cat t.k l) := by
  have hcomm : pa l * pa t.k = -(pa t.k * pa l) := by
    rw [pa_rev t.k l, pa_mul t.k l]
    cases he : twist t.k l <;> rw [he] at h <;> first | contradiction | simp [val]
  have hconj : pa t.k * pa l * pa t.k = -pa l := by
    rw [Matrix.mul_assoc, hcomm, Matrix.mul_neg, ← Matrix.mul_assoc, pa_sq, Matrix.one_mul]
  obtain ⟨h1,h2⟩ := t.anti _ h
  rw [← h1, ← h2, mul_smul _ (val _) (pa (cat _ _)), ← pa_mul]
  simp only [act, rot, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pa_adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hconj, hcomm]
  module
end Turn
/-- Sparse integer expansion. All coefficients in an expansion have the
same denominator, which is tracked separately. -/
abbrev Expr := List (ℤ × Spin)

def eval : Expr → Mat Quad
  | [] => 0
  | (n,k)::tail => (n : ℂ) • pa k + eval tail

theorem eval_append (a b : Expr) : eval (a ++ b) = eval a + eval b := by
  induction a with
  | nil => simp [eval]
  | cons h t ih => rcases h with ⟨n,k⟩; simp [eval, ih, add_assoc]

def advance (t : Turn) (s : ℤ × Spin) : Expr :=
  let r := twist t.k s.2
  if Turn.realPh r then [(s.1 * t.denom, s.2)]
  else
    let l := [(s.1 * t.factor r, cat t.k s.2)]
    if t.wide then (s.1 * t.keep, s.2) :: l else l

theorem eval_advance (t : Turn) (s : ℤ × Spin) :
    eval (advance t s) = (t.denom : ℂ) • act t.rot ((s.1 : ℂ) • pa s.2) := by
  rw [act_smul, smul_comm]
  unfold advance
  dsimp only
  cases h : Turn.realPh (twist t.k s.2) with
  | true =>
    rw [t.act_real _ h]
    simp [eval, smul_smul]
  | false =>
    rw [t.act_imag _ h]
    cases hw : t.wide <;> simp [eval, smul_add, smul_smul, Turn.keep, hw]

theorem eval_step (t : Turn) (l : Expr) :
    eval (l.flatMap (advance t)) = (t.denom : ℂ) • act t.rot (eval l) := by
  induction l with
  | nil => simp [act, eval]
  | cons h l ih =>
    rw [List.flatMap_cons, eval_append, eval_advance, ih]
    rcases h with ⟨n,k⟩
    rw [eval, act_add, smul_add]

def run : List Turn → Mat Quad
  | [] => 1
  | t::ts => run ts * t.rot

def scan : List Turn → Expr → Expr
  | [], l => l
  | t::ts, l => scan ts (l.flatMap (advance t))

def dn : List Turn → ℤ
  | [] => 1
  | t::ts => dn ts * t.denom

theorem eval_scan (ts : List Turn) (l : Expr) :
    eval (scan ts l) = (dn ts : ℂ) • act (run ts) (eval l) := by
  induction ts generalizing l with
  | nil => simp [scan, dn, run]
  | cons t ts ih =>
    rw [scan, ih, eval_step, act_smul, smul_smul, run, dn, Int.cast_mul, act_mul]

theorem dn_ne (ts : List Turn) : (dn ts : ℂ) ≠ 0 := by
  induction ts with
  | nil => simp [dn]
  | cons t ts ih =>
    rw [dn, Int.cast_mul]
    exact mul_ne_zero ih (by unfold Turn.denom; split <;> norm_num)

theorem run_uni (ts : List Turn) : Uni (run ts) := by
  induction ts with
  | nil => exact uni_one
  | cons t ts ih => exact uni_mul ih t.uni

theorem run_append (as bs : List Turn) : run (as ++ bs) = run bs * run as := by
  induction as with
  | nil => simp [run]
  | cons t ts ih => simp only [List.cons_append, run, ih, Matrix.mul_assoc]

def undo (ts : List Turn) : List Turn := ts.reverse.map Turn.inv

theorem run_undo (ts : List Turn) : run (undo ts) = (run ts)ᴴ := by
  induction ts with
  | nil => simp [undo, run]
  | cons t ts ih =>
    rw [show undo (t::ts) = undo ts ++ [t.inv] by simp [undo], run_append,
      ih, run, run, Matrix.one_mul, Turn.rot_inv, run, Matrix.conjTranspose_mul]

