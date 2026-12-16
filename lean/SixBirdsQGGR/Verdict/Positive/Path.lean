import SixBirdsQGGR.Verdict.Positive.Rotations

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis
abbrev Stage := Fin 6
abbrev Slot := Bit × Stage

def qa (a b c d : Axis) : Turn := ⟨⟨a,b,c,d⟩,false,false⟩
def qb (a b c d : Axis) : Turn := ⟨⟨a,b,c,d⟩,false,true⟩
def gr (a b c d : Axis) : Turn := ⟨⟨a,b,c,d⟩,true,false⟩

/-- Chronological lists. The phase multipliers of the physical blocks
are handled separately from these conjugations. -/
def gates : ℕ → List Turn
  | 0 => [gr x e x e, qa x e e e]
  | 1 => [qa e e x x, qa e e z z, qa e e y y,
          qb e z e e, qb e e z e, qa e z z e,
          qa e x x e, qa e z z e, qa e y y e]
  | 2 => [qa x e e e, qa z e e e, qa x e e e, qa x e e e,
          qb z e e e, qb e e z e, qa z e z e]
  | 3 => [qb e z e e, qb e e z e, qa e z z e,
          qa e x x e, qa e z z e, qa e y y e]
  | 4 => [gr x e e y, qa x e e e]
  | _ => []

def frame (s : Slot) : List Turn :=
  if s.1 = 0 then match s.2.val with
    | 0 => undo (gates 0)
    | 1 => []
    | 2 => gates 1
    | 3 => gates 1 ++ gates 2
    | 4 => (gates 1 ++ gates 2) ++ gates 3
    | _ => ((gates 1 ++ gates 2) ++ gates 3) ++ gates 4
  else []

def clock (c : Bit) : Axis := if c = 0 then x else y
def clockSpin (b : Bool) (c : Bit) : Spin :=
  if b then ⟨e,clock c,e,e⟩ else ⟨clock c,e,e,e⟩

def axes : List Axis := [e,x,z,y]
def diag (a : Axis) : Bool := a == e || a == z
def off (a b : Axis) : Bool := !(diag a && diag b)

/-- A zero AB trace suffices for the mediator populations. To kill the
AB marginal simultaneously we need a traceless mediator factor. -/
def invisible (k : Spin) : Bool :=
  (!(k.c == e && k.d == e)) && (!(k.a == e && k.b == e) || off k.c k.d)

def seeds : List Spin :=
  [e,x].flatMap fun a => axes.flatMap fun c =>
    (axes.filter fun d => off c d).map fun d => ⟨a,a,c,d⟩

def inFrame (s : Slot) (k : Spin) := scan (undo (frame s)) [(1,k)]
def admissible (t : Slot) (k : Spin) : Bool :=
  (scan (frame t) [(1,k)]).all fun p => invisible p.2
def compatible (s t : Slot) : Bool :=
  seeds.all fun k => (inFrame s k).all fun p => admissible t p.2

def single : Expr → Bool
  | [_] => true
  | _ => false

theorem clock_ok (s : Slot) (b : Bool) :
    single (inFrame s (clockSpin b s.1)) = true := by
  obtain ⟨c,r⟩ := s
  fin_cases c <;> fin_cases r <;> cases b <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem compatible_ok (s t : Slot) (h : s.1 = t.1) : compatible s t = true := by
  obtain ⟨c,r⟩ := s
  obtain ⟨d,q⟩ := t
  change c = d at h
  subst d
  fin_cases c <;> fin_cases r <;> fin_cases q <;> decide +kernel

/-- An operation acts diagonally by conjugation on the Pauli basis.
We do not require a fixed sign or phase across the different directions. -/
def DiagOp (U : Mat Quad) : Prop := ∀ l, ∃ z : ℂ, act U (pa l) = z • pa l
theorem diag_one : DiagOp 1 := fun l => ⟨1,by simp⟩
theorem diag_mul {A B : Mat Quad} (ha : DiagOp A) (hb : DiagOp B) : DiagOp (A*B) := by
  intro l
  obtain ⟨u,hu⟩ := ha l
  obtain ⟨v,hv⟩ := hb l
  exact ⟨v*u,by rw [act_mul, hv, act_smul, hu, smul_smul]⟩
theorem diag_pa (k : Spin) : DiagOp (pa k) := by
  intro l
  let z := val (twist k l)
  have hz : z * star z = 1 := by unfold z; cases twist k l <;> simp [val]
  have h : pa k * pa l = (z*z) • (pa l * pa k) := by
    rw [pa_rev k l, smul_smul, mul_assoc, show z * star (val (twist k l)) = 1 from hz,
      mul_one, pa_mul]
  exact ⟨z*z,by rw [act, h, pa_adj, Matrix.smul_mul, Matrix.mul_assoc, pa_sq, Matrix.mul_one]⟩
theorem diag_smul {A : Mat Quad} (h : DiagOp A) (z : ℂ) : DiagOp (z • A) := by
  intro l
  obtain ⟨w, hw⟩ := h l
  refine ⟨star z * (z * w),?_⟩
  rw [act, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← act, hw, smul_smul, smul_smul, mul_assoc]

def F (s : Slot) := run (frame s)
theorem Fu (s : Slot) : Uni (F s) := run_uni _

theorem single_op {l : Expr} (h : single l = true) : ∃ k z, eval l = (z : ℂ) • pa k := by
  cases l with
  | nil => contradiction
  | cons u us =>
    rcases u with ⟨n,k⟩
    cases us with
    | nil => exact ⟨k, n, by simp [eval]⟩
    | cons => contradiction

theorem clock_diag (s : Slot) (b : Bool) :
    DiagOp ((F s)ᴴ * pa (clockSpin b s.1) * F s) := by
  obtain ⟨k,z,h⟩ := single_op (clock_ok s b)
  rw [inFrame, eval_scan, run_undo, eval, Int.cast_one, one_smul, eval, add_zero, act,
    Matrix.conjTranspose_conjTranspose] at h
  have hh := congrArg (fun M => (dn (undo (frame s)) : ℂ)⁻¹ • M) h
  dsimp only at hh
  rw [inv_smul_smul₀ (dn_ne _)] at hh
  unfold F
  rw [hh]
  exact diag_smul (diag_smul (diag_pa k) _) _

theorem seed_mem (a c d : Axis) (ha : a = e ∨ a = x) (h : off c d = true) :
    (⟨a,a,c,d⟩ : Spin) ∈ seeds := by
  have hall (u : Axis) : u ∈ axes := by cases u <;> decide
  exact List.mem_flatMap.mpr ⟨a,by simp [ha],List.mem_flatMap.mpr ⟨c,hall c,
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hall d,h⟩,rfl⟩⟩⟩

