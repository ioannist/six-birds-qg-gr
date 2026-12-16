import SixBirdsQGGR.Verdict.Positive.Path

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis

def pop (M : Mat Quad) (k : Pair) : ℂ := ∑ a : Pair, M (a,k) (a,k)
def Blind (M : Mat Quad) : Prop :=
  (∀ a b : Pair, (∑ i : Pair, M (a,i) (b,i)) = 0) ∧ (∀ k : Pair, pop M k = 0)

theorem blind_zero : Blind 0 := by simp [Blind, pop]

theorem blind_add {M N : Mat Quad} (h : Blind M) (g : Blind N) : Blind (M + N) := by
  constructor
  · intro a b
    simp only [Matrix.add_apply, Finset.sum_add_distrib, h.1, g.1, add_zero]
  · intro k
    unfold pop
    rw [show (∑ a : Pair, (M + N) (a,k) (a,k)) = pop M k + pop N k by
      simp only [pop, Matrix.add_apply, Finset.sum_add_distrib], h.2, g.2, add_zero]

theorem blind_smul {M : Mat Quad} (h : Blind M) (z : ℂ) : Blind (z • M) := by
  constructor
  · intro a b
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.1, mul_zero]
  · intro k
    rw [show pop (z • M) k = z * pop M k by
      simp only [pop, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum], h.2, mul_zero]

theorem blind_sum {ι : Type} (s : Finset ι) (M : ι → Mat Quad)
    (h : ∀ i ∈ s, Blind (M i)) : Blind (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact blind_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact blind_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem pa_trace (a : Axis) (ha : a ≠ e) : (axis a).trace = 0 := by
  cases a <;> first | contradiction | simp [axis, Matrix.trace, Fin.sum_univ_two]

theorem pair_trace (a b : Axis) (h : ¬ (a = e ∧ b = e)) : (pair a b).trace = 0 := by
  rw [pair, Matrix.trace_kronecker]
  by_cases ha : a = e
  · rw [pa_trace b (fun hb => h ⟨ha,hb⟩), mul_zero]
  · rw [pa_trace a ha, zero_mul]

theorem diag_zero (a : Axis) (h : diag a = false) (k : Bit) : axis a k k = 0 := by
  cases a <;> fin_cases k <;> first | contradiction | rfl

theorem pair_diag_zero (a b : Axis) (h : off a b = true) (k : Pair) : pair a b k k = 0 := by
  rw [pair, Matrix.kroneckerMap_apply]
  cases ha : diag a with
  | false => rw [diag_zero a ha, zero_mul]
  | true =>
    have hb : diag b = false := by simpa [off, ha] using h
    rw [diag_zero b hb, mul_zero]

theorem pa_blind (k : Spin) (h : invisible k = true) : Blind (pa k) := by
  have hh : ¬ (k.c = e ∧ k.d = e) ∧ (¬ (k.a = e ∧ k.b = e) ∨ off k.c k.d = true) := by
    simp [invisible] at h; tauto
  constructor
  · intro a b
    simp only [pa, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    change _ * (pair k.c k.d).trace = 0
    rw [pair_trace _ _ hh.1, mul_zero]
  · intro i
    simp only [pop, pa, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    change (pair k.a k.b).trace * _ = 0
    rcases hh.2 with he | ho
    · rw [pair_trace _ _ he, zero_mul]
    · rw [pair_diag_zero _ _ ho, mul_zero]

/-- The basis test is linear, so checking every nonzero direction in
a finite expansion suffices. Zero coefficients are allowed as well. -/
theorem blind_eval (U : Mat Quad) (l : Expr)
    (h : ∀ a ∈ l, Blind (act U (pa a.2))) : Blind (act U (eval l)) := by
  induction l with
  | nil => simpa [eval, act] using blind_zero
  | cons head tail ih =>
    obtain ⟨n,k⟩ := head
    rw [eval, act_add, act_smul]
    exact blind_add (blind_smul (h (n,k) (by simp)) _) (ih fun a ha => h a (by simp [ha]))

theorem blind_scan (ts : List Turn) (k : Spin) (U : Mat Quad)
    (h : ∀ a ∈ scan ts [(1,k)], Blind (act U (pa a.2))) :
    Blind (act (U * run ts) (pa k)) := by
  have g := blind_eval _ _ h
  rw [eval_scan, eval, eval, add_zero, Int.cast_one, one_smul, act_smul, ← act_mul] at g
  simpa only [inv_smul_smul₀ (dn_ne ts)] using blind_smul g (dn ts : ℂ)⁻¹

theorem blind_frame (t : Slot) (k : Spin) (h : admissible t k = true) :
    Blind (act (F t) (pa k)) := by
  have hb : ∀ a ∈ scan (frame t) [(1,k)], Blind (act 1 (pa a.2)) := by
    intro a ha
    rw [act_one]
    exact pa_blind _ (List.all_eq_true.mp h _ ha)
  simpa only [Matrix.one_mul] using blind_scan _ _ _ hb

/-- Block transport invariant from the coordinates of the source
to the coordinates of the destination. -/
def Motion (s t : Slot) (U : Mat Quad) : Prop :=
  s.1 = t.1 ∧ DiagOp ((F t)ᴴ * U * F s)

theorem motion_id (s : Slot) : Motion s s 1 := by
  refine ⟨rfl, ?_⟩
  rw [Matrix.mul_one, (Fu s).1]
  exact diag_one

theorem motion_mul {s t u : Slot} {A B : Mat Quad} (ha : Motion t u A) (hb : Motion s t B) :
    Motion s u (A * B) := by
  refine ⟨hb.1.trans ha.1, ?_⟩
  have hd := diag_mul ha.2 hb.2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (F t), ← Matrix.mul_assoc (F t),
    (Fu t).2, Matrix.one_mul] at hd
  simpa only [Matrix.mul_assoc] using hd

theorem motion_blind {s t : Slot} {U : Mat Quad} (h : Motion s t U)
    (k : Spin) (hk : k ∈ seeds) : Blind (act U (pa k)) := by
  let V := (F t)ᴴ * U * F s
  have he : F t * V * run (undo (frame s)) = U := by
    rw [run_undo, show run (frame s) = F s from rfl]
    dsimp only [V]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (Fu t).2,
      Matrix.one_mul, Matrix.mul_assoc, (Fu s).2, Matrix.mul_one]
  rw [← he]
  apply blind_scan
  intro a ha
  have hg : admissible t a.2 = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (compatible_ok s t h.1) k hk) a ha
  obtain ⟨z,hz⟩ := h.2 a.2
  rw [act_mul, show act V (pa a.2) = z • pa a.2 from hz, act_smul]
  exact blind_smul (blind_frame t _ hg) _

/-- The traceless coherence directions of an arbitrary mediator slot
are spanned by the tested tensors. -/
def mix : Mat Pair := (1/4 : ℂ) • (pair e e + pair x x)

def atom {ι : Type} [DecidableEq ι] (a b : ι) : Mat ι :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

def coef (c : Axis) (i j : Bit) : ℂ := axis c j i / 2

def axisSet : Finset Axis := {e,x,z,y}

theorem atom_decomp (i j : Bit) :
    atom i j = ∑ c ∈ axisSet, coef c i j • axis c := by
  rw [axisSet, Finset.sum_insert (by decide : e ∉ ({x,z,y} : Finset Axis)),
    Finset.sum_insert (by decide : x ∉ ({z,y} : Finset Axis)),
    Finset.sum_insert (by decide : z ∉ ({y} : Finset Axis)), Finset.sum_singleton]
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [atom, coef, axis, Matrix.one_apply, Complex.ext_iff]

theorem atom_tensor {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (i j : ι × κ) : atom i j = atom i.1 j.1 ⊗ₖ atom i.2 j.2 := by
  ext a b
  simp only [atom, Matrix.of_apply, Matrix.kroneckerMap_apply, Prod.ext_iff]
  split_ifs <;> first | rfl | simp_all

theorem sum_kron {ι κ τ : Type} (s : Finset τ) (A : τ → Mat ι) (B : Mat κ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum {ι κ τ : Type} (s : Finset τ) (A : Mat ι) (B : τ → Mat κ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem atom_pair (i j : Pair) : atom i j = ∑ c ∈ axisSet, ∑ d ∈ axisSet,
    (coef c i.1 j.1 * coef d i.2 j.2) • pair c d := by
  rw [atom_tensor, atom_decomp, atom_decomp, sum_kron]
  simp only [kron_sum, Matrix.kronecker_smul, Matrix.smul_kronecker, pair, Finset.smul_sum, smul_smul]

theorem coef_off (i j : Pair) (h : i ≠ j) (c d : Axis)
    (hd : off c d = false) : coef c i.1 j.1 * coef d i.2 j.2 = 0 := by
  have hc : diag c = true ∧ diag d = true := by simpa [off] using hd
  have H (a : Axis) (ha : diag a = true) (b k : Bit) (hne : b ≠ k) : coef a b k = 0 := by
    cases a <;> first | contradiction | fin_cases b <;> fin_cases k <;> first | contradiction | simp [coef, axis]
  by_cases hh : i.1 = j.1
  · rw [H _ hc.2 _ _ (fun h' => h (Prod.ext hh h')), mul_zero]
  · rw [H _ hc.1 _ _ hh, zero_mul]

theorem motion_off {s t : Slot} {U : Mat Quad} (h : Motion s t U) (i j : Pair) (he : i ≠ j) :
    Blind (act U (mix ⊗ₖ atom i j)) := by
  rw [atom_pair, kron_sum, act_sum]
  apply blind_sum
  intro c _
  rw [kron_sum, act_sum]
  apply blind_sum
  intro d _
  rw [Matrix.kronecker_smul, act_smul]
  cases ho : off c d with
  | false => rw [coef_off i j he c d ho, zero_smul]; exact blind_zero
  | true =>
    apply blind_smul
    rw [mix, Matrix.smul_kronecker, act_smul, Matrix.add_kronecker, act_add]
    exact blind_smul (blind_add
      (motion_blind h _ (seed_mem e c d (.inl rfl) ho))
      (motion_blind h _ (seed_mem x c d (.inr rfl) ho))) _

theorem atom_expand {ι : Type} [Fintype ι] [DecidableEq ι] (M : Mat ι) :
    M = ∑ i, ∑ j, M i j • atom i j := by
  ext a b
  simp [Matrix.sum_apply, atom, ite_and]

theorem motion_hidden {s t : Slot} {U : Mat Quad} (h : Motion s t U) (X : Mat Pair)
    (hx : ∀ i, X i i = 0) : Blind (act U (mix ⊗ₖ X)) := by
  rw [atom_expand X, kron_sum, act_sum]
  apply blind_sum
  intro i _
  rw [kron_sum, act_sum]
  apply blind_sum
  intro j _
  rw [Matrix.kronecker_smul, act_smul]
  by_cases he : i = j
  · rw [he, hx, zero_smul]; exact blind_zero
  · exact blind_smul (motion_off h _ _ he) _

