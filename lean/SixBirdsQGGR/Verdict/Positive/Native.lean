import SixBirdsQGGR.Verdict.Positive.Blind

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis

def path (s t : Slot) := undo (frame s) ++ frame t

theorem path_run (s t : Slot) : run (path s t) = F t * (F s)ᴴ := by
  rw [path, run_append, run_undo]; rfl

theorem path_motion (s t : Slot) (h : s.1 = t.1) : Motion s t (run (path s t)) := by
  refine ⟨h,?_⟩
  rw [path_run, ← Matrix.mul_assoc, (Fu t).1, Matrix.one_mul, (Fu s).1]
  exact diag_one

def input (c d : Axis) : Expr := [(1,⟨e,e,c,d⟩),(1,⟨x,x,c,d⟩)]

theorem eval_input (c d : Axis) :
    mix ⊗ₖ pair c d = (1/4 : ℂ) • eval (input c d) := by
  simp only [mix, Matrix.smul_kronecker, Matrix.add_kronecker, input, eval, Int.cast_one,
    one_smul, add_zero, pa]


/-- Partial traces, calculated in the Pauli basis. -/
def project (left : Bool) (M : Mat Quad) : Mat Pair :=
  Matrix.of fun a b => if left then ∑ i : Pair, M (a,i) (b,i)
    else ∑ i : Pair, M (i,a) (i,b)

theorem project_add (b : Bool) (M N : Mat Quad) :
    project b (M + N) = project b M + project b N := by
  ext i j; cases b <;> simp [project, Finset.sum_add_distrib]

theorem project_smul (b : Bool) (n : ℂ) (M : Mat Quad) :
    project b (n • M) = n • project b M := by
  ext i j; cases b <;> simp [project, Finset.mul_sum]

theorem project_tensor (f : Bool) (A B : Mat Pair) :
    project f (A ⊗ₖ B) = if f then B.trace • A else A.trace • B := by
  ext i j
  cases f <;> simp [project, Matrix.trace, Finset.mul_sum, mul_comm]

abbrev Duo := List (ℤ × Axis × Axis)

def projTerms (b : Bool) : Expr → Duo
  | [] => []
  | (n,k)::r =>
    let q := projTerms b r
    if b then
      if k.c == e && k.d == e then (n,k.a,k.b)::q else q
    else
      if k.a == e && k.b == e then (n,k.c,k.d)::q else q

def value : Duo → Mat Pair
  | [] => 0
  | (n,a,b)::r => (n : ℂ) • pair a b + value r

theorem pair_trace_id : (pair e e).trace = 4 := by
  simp [pair, axis, Matrix.trace]

theorem project_eval (b : Bool) (l : Expr) :
    project b (eval l) = (4 : ℂ) • value (projTerms b l) := by
  induction l with
  | nil => ext u v; simp [eval, project, projTerms, value]
  | cons h t ih =>
    obtain ⟨n,a,c,d,f⟩ := h
    rw [eval, project_add, project_smul, ih, pa, project_tensor]
    cases b
    · by_cases h : a = e ∧ c = e
      · obtain ⟨rfl,rfl⟩ := h
        simp [projTerms, value, pair_trace_id, smul_add, smul_smul, mul_comm]
      · simp [projTerms, h, pair_trace _ _ h]
    · by_cases h : d = e ∧ f = e
      · obtain ⟨rfl,rfl⟩ := h
        simp [projTerms, value, pair_trace_id, smul_add, smul_smul, mul_comm]
      · simp [projTerms, h, pair_trace _ _ h]

def firstSlot : Slot := (0,0)
def lastSlot : Slot := (0,5)
def cross (rev : Bool) :=
  if rev then path lastSlot firstSlot else path firstSlot lastSlot

theorem cross_dn (rev : Bool) : dn (cross rev) = 625 := by cases rev <;> decide +kernel

theorem cross_proj (rev left : Bool) (a b : Axis) :
    project left (act (run (cross rev)) (mix ⊗ₖ pair a b)) =
    (1/625 : ℂ) • value (projTerms left (scan (cross rev) (input a b))) := by
  have h := project_eval left (scan (cross rev) (input a b))
  rw [eval_scan, project_smul, cross_dn, Int.cast_ofNat] at h
  rw [eval_input, act_smul, project_smul]
  calc
    _ = (1/2500 : ℂ) • ((625 : ℂ) • project left (act (run (cross rev)) (eval (input a b)))) := by
      rw [smul_smul]; norm_num
    _ = _ := by rw [h, smul_smul]; norm_num


def four (a b c d : ℂ) : Mat Pair :=
  a • pair e e + b • pair e z + c • pair z e + d • pair z z

theorem four_injective (a b c d : ℂ) (h : ∀ i, four a b c d i i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := h (0,0)
  have h1 := h (0,1)
  have h2 := h (1,0)
  have h3 := h (1,1)
  simp [four, pair, axis] at h0 h1 h2 h3
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (h0 + h1 + h2 + h3) / 4
  · linear_combination (h0 - h1 + h2 - h3) / 4
  · linear_combination (h0 + h1 - h2 - h3) / 4
  · linear_combination (h0 - h1 - h2 + h3) / 4

theorem four_repr (X : Mat Pair) : ∃ a b c d, ∀ i, X i i = four a b c d i i := by
  let f (i j : Bit) := X (i,j) (i,j)
  refine ⟨(f 0 0 + f 0 1 + f 1 0 + f 1 1) / 4, (f 0 0 - f 0 1 + f 1 0 - f 1 1) / 4,
    (f 0 0 + f 0 1 - f 1 0 - f 1 1) / 4, (f 0 0 - f 0 1 - f 1 0 + f 1 1) / 4, ?_⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [four, pair, axis, f] <;> ring

def strength (rev : Bool) (a b : Axis) : ℤ :=
  if (if rev then b else a) == z then 49 else 625

theorem cross_columns (rev : Bool) (a b : Axis)
    (ha : a = e ∨ a = z) (hb : b = e ∨ b = z) :
    projTerms false (scan (cross rev) (input a b)) = [(strength rev a b,b,a)] := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> cases rev <;> decide +kernel

theorem cross_four (rev : Bool) (a b c d : ℂ) :
    project false (act (run (cross rev)) (mix ⊗ₖ four a b c d)) =
      four a (if rev then c else 49/625*c) (if rev then 49/625*b else b) (49/625*d) := by
  have he : e = e ∨ e = z := .inl rfl
  have hz : z = e ∨ z = z := .inr rfl
  simp only [four, Matrix.kronecker_add, Matrix.kronecker_smul, act_add, act_smul, project_add,
    project_smul, cross_proj, cross_columns _ _ _ he he, cross_columns _ _ _ he hz,
    cross_columns _ _ _ hz he, cross_columns _ _ _ hz hz, value]
  cases rev <;> norm_num [strength, show e ≠ z by decide] <;> module


def Recovers (U : Mat Quad) : Prop :=
  ∀ X : Mat Pair, (∀ k, pop (act U (mix ⊗ₖ X)) k = 0) → ∀ k, X k k = 0

theorem mix_trace : mix.trace = 1 := by
  rw [mix, Matrix.trace_smul, Matrix.trace_add, pair_trace_id, pair_trace _ _ (by decide)]
  norm_num

theorem recovers_id : Recovers 1 := by
  intro X hx k
  have hh : project false (act 1 (mix ⊗ₖ X)) k k = 0 := hx k
  simpa only [act_one, project_tensor, Bool.false_eq_true, if_false, mix_trace, one_smul] using hh

theorem cross_motion (rev : Bool) :
    Motion (if rev then lastSlot else firstSlot) (if rev then firstSlot else lastSlot)
      (run (cross rev)) := by
  cases rev <;> apply path_motion <;> rfl

theorem act_sub {ι : Type} [Fintype ι] (A M N : Mat ι) :
    act A (M - N) = act A M - act A N := by
  simp only [act, Matrix.mul_sub, Matrix.sub_mul]

theorem kron_sub {ι κ : Type} (A : Mat ι) (M N : Mat κ) :
    A ⊗ₖ (M - N) = A ⊗ₖ M - A ⊗ₖ N := by
  ext i j; simp [mul_sub]

theorem pop_sub (M N : Mat Quad) (k : Pair) : pop (M-N) k = pop M k - pop N k := by
  simp only [pop, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- The diagonal transfer is invertible in both directions. The other
directions in the input cannot alter it, by the all-path invariant. -/
theorem recovers_cross (rev : Bool) : Recovers (run (cross rev)) := by
  intro X hx
  obtain ⟨a,b,c,d,he⟩ := four_repr X
  have hh := (motion_hidden (cross_motion rev) (X - four a b c d)
    (fun k => sub_eq_zero.mpr (he k))).2
  rw [kron_sub, act_sub] at hh
  have hz : ∀ k, project false (act (run (cross rev)) (mix ⊗ₖ four a b c d)) k k = 0 := by
    intro k
    specialize hh k
    rw [pop_sub, hx, zero_sub, neg_eq_zero] at hh
    exact hh
  rw [cross_four] at hz
  obtain ⟨ha,hc,hb,hd⟩ := four_injective _ _ _ _ hz
  have hg (u : ℂ) (h : (49/625 : ℂ) * u = 0) : u = 0 :=
    (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hc' : c = 0 := by cases rev <;> first | exact hc | exact hg _ hc
  have hb' : b = 0 := by cases rev <;> first | exact hb | exact hg _ hb
  intro k
  rw [he,ha,hc',hb',hg _ hd]
  simp [four]

theorem recovers_phase {U : Mat Quad} (h : Recovers U) (z : ℂ) (hz : z * star z = 1) :
    Recovers (z • U) := by
  intro X hx
  exact h X (by simpa only [act_phase _ _ z hz] using hx)

