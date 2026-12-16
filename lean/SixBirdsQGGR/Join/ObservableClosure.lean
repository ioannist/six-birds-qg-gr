import Mathlib

noncomputable section
namespace SixBirdsQGGR.Observability

variable {E U : Type*} [AddCommGroup E] [Module ℝ E]

def next (Φ : U → E →ₗ[ℝ] E) (W : Submodule ℝ E) : Submodule ℝ E :=
  W ⊔ ⨆ u, W.map (Φ u)

def stage (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) : ℕ → Submodule ℝ E
  | 0 => W₀
  | n + 1 => next Φ (stage Φ W₀ n)

def closure (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) : Submodule ℝ E :=
  ⨆ n, stage Φ W₀ n

def Invariant (Φ : U → E →ₗ[ℝ] E) (W : Submodule ℝ E) : Prop :=
  ∀ u, W.map (Φ u) ≤ W

theorem stage_le_succ (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) (n : ℕ) :
    stage Φ W₀ n ≤ stage Φ W₀ (n + 1) := le_sup_left

theorem stage_mono (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    Monotone (stage Φ W₀) := monotone_nat_of_le_succ (stage_le_succ Φ W₀)

theorem initial_le_closure (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    W₀ ≤ closure Φ W₀ := le_iSup (stage Φ W₀) 0

theorem closure_invariant (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    Invariant Φ (closure Φ W₀) := by
  intro u
  rw [closure, Submodule.map_iSup]
  apply iSup_le
  intro n
  have hm : (stage Φ W₀ n).map (Φ u) ≤ stage Φ W₀ (n + 1) :=
    (le_iSup (fun v => (stage Φ W₀ n).map (Φ v)) u).trans le_sup_right
  exact hm.trans (le_iSup _ (n + 1))

theorem closure_le (Φ : U → E →ₗ[ℝ] E) (W₀ V : Submodule ℝ E)
    (h₀ : W₀ ≤ V) (hinv : Invariant Φ V) : closure Φ W₀ ≤ V := by
  apply iSup_le
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply sup_le ih
    apply iSup_le
    intro u
    exact (Submodule.map_mono ih).trans (hinv u)

/-- The first fixed stage exists after at most dim(E)-dim(W0) strict growth steps. -/
theorem finite_stabilization [FiniteDimensional ℝ E]
    (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    ∃ n ≤ Module.finrank ℝ E - Module.finrank ℝ W₀,
      stage Φ W₀ n = stage Φ W₀ (n + 1) := by
  by_contra h
  push_neg at h
  let b := Module.finrank ℝ E - Module.finrank ℝ W₀
  have grow : ∀ n, n ≤ b + 1 → Module.finrank ℝ W₀ + n ≤ Module.finrank ℝ (stage Φ W₀ n) := by
    intro n
    induction n with
    | zero => intro _; simp [stage]
    | succ n ih =>
      intro hn
      have hnb : n ≤ b := by omega
      have hs : stage Φ W₀ n < stage Φ W₀ (n + 1) :=
        lt_of_le_of_ne (stage_le_succ Φ W₀ n) (h n hnb)
      have hd := Submodule.finrank_lt_finrank_of_lt hs
      have hi := ih (by omega)
      omega
  have hg := grow (b + 1) le_rfl
  have he := (stage Φ W₀ (b + 1)).finrank_le
  have h₀ := W₀.finrank_le
  dsimp [b] at hg he
  omega

theorem fixed_stage_persistent (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E)
    (n : ℕ) (hfix : stage Φ W₀ n = stage Φ W₀ (n + 1)) :
    ∀ k, stage Φ W₀ (n + k) = stage Φ W₀ n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    change next Φ (stage Φ W₀ (n + k)) = stage Φ W₀ n
    rw [ih]
    exact hfix.symm

/-- Words are chronological. Pull back the later observations first, then apply
the first channel's adjoint to the result. -/
def pullback (Φ : U → E →ₗ[ℝ] E) : List U → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | u :: w => (Φ u).comp (pullback Φ w)

def wordSpace (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) : Submodule ℝ E :=
  ⨆ w : List U, W₀.map (pullback Φ w)

theorem initial_le_wordSpace (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    W₀ ≤ wordSpace Φ W₀ := by
  have h := le_iSup (fun w : List U => W₀.map (pullback Φ w)) []
  simpa [pullback] using h

theorem wordSpace_invariant (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    Invariant Φ (wordSpace Φ W₀) := by
  intro u
  rw [wordSpace, Submodule.map_iSup]
  apply iSup_le
  intro w
  rw [← Submodule.map_comp]
  exact le_iSup (fun v : List U => W₀.map (pullback Φ v)) (u :: w)

theorem wordSpace_le (Φ : U → E →ₗ[ℝ] E) (W₀ V : Submodule ℝ E)
    (h₀ : W₀ ≤ V) (hinv : Invariant Φ V) : wordSpace Φ W₀ ≤ V := by
  apply iSup_le
  intro w
  induction w with
  | nil => simpa [pullback] using h₀
  | cons u w ih =>
    change W₀.map ((Φ u).comp (pullback Φ w)) ≤ V
    rw [Submodule.map_comp]
    exact (Submodule.map_mono ih).trans (hinv u)

theorem closure_eq_wordSpace (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E) :
    closure Φ W₀ = wordSpace Φ W₀ :=
  le_antisymm (closure_le Φ W₀ _ (initial_le_wordSpace Φ W₀) (wordSpace_invariant Φ W₀))
    (wordSpace_le Φ W₀ _ (initial_le_closure Φ W₀) (closure_invariant Φ W₀))

/-- A state-difference linear readout vanishes on W* exactly when every future
word observation vanishes. No target-functional gap is substituted for this. -/
theorem future_readout_iff (Φ : U → E →ₗ[ℝ] E) (W₀ : Submodule ℝ E)
    (difference : E →ₗ[ℝ] ℝ) :
    closure Φ W₀ ≤ difference.ker ↔
      ∀ w x, x ∈ W₀ → difference (pullback Φ w x) = 0 := by
  rw [closure_eq_wordSpace]
  constructor
  · intro h w x hx
    exact h ((le_iSup (fun v : List U => W₀.map (pullback Φ v)) w)
      (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
  · intro h
    apply iSup_le
    intro w y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact h w x hx

end SixBirdsQGGR.Observability
