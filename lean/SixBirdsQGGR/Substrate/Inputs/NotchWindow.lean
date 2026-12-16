import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts

/-! Typed complete preparation-window laws and actual retained-label normal
forms. Arbitrary preparations need not be stationary. The numerical stationary
reference, arrow and cochain have separately checked exact input certificates. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.InputFamily
variable (K : Fin 2122 → Retained.Kernel)
variable (hK : ∀ a i j,0 ≤ K a i j) (hrow : ∀ a i,0 < Retained.rows (K a) i)

def window (a : Fin 2122) (p : Preparation) (w : Fin 32 × Fin 32) : ℝ :=
  p.val w.1*micro K a w.1 w.2

include hK hrow in
theorem complete_window_law (a : Fin 2122) (p : Preparation) :
    GeoSBT.IsDistribution (window K a p) := by
  constructor
  · intro w
    exact mul_nonneg (p.property.1 w.1) ((micro_stochastic K hK hrow a w.1).1 w.2)
  · rw [Fintype.sum_prod_type]
    simp only [window,← Finset.mul_sum,(micro_stochastic K hK hrow a _).2,mul_one]
    exact p.property.2

def reverseWindow (w : Fin 32 × Fin 32) := (w.2,w.1)

theorem window_reversal_involutive : Function.Involutive reverseWindow := fun _ => rfl

def labelFiber (a : Fin 2122) (u : Fin 3) (z : Fin 32) : Finset (Fin 32) :=
  Finset.univ.filter (fun i => retainedLabels a u i=retainedLabels a u z)

theorem label_fiber_nonempty (a : Fin 2122) (u : Fin 3) (z : Fin 32) :
    (labelFiber a u z).Nonempty := ⟨z,by simp [labelFiber]⟩

def normalForm (a : Fin 2122) (u : Fin 3) (z : Fin 32) : Fin 32 :=
  (labelFiber a u z).min' (label_fiber_nonempty a u z)

theorem normal_form_label (a : Fin 2122) (u : Fin 3) (z : Fin 32) :
    retainedLabels a u (normalForm a u z)=retainedLabels a u z := by
  have h := Finset.min'_mem (labelFiber a u z) (label_fiber_nonempty a u z)
  exact (Finset.mem_filter.mp h).2

theorem normal_form_idempotent (a : Fin 2122) (u : Fin 3) (z : Fin 32) :
    normalForm a u (normalForm a u z)=normalForm a u z := by
  have hf : labelFiber a u (normalForm a u z)=labelFiber a u z := by
    ext i
    simp only [labelFiber,Finset.mem_filter,Finset.mem_univ,true_and,normal_form_label]
  change (labelFiber a u (normalForm a u z)).min' _ = (labelFiber a u z).min' _
  congr 1

def clock (a : Fin 2122) (u : Fin 3) (z : Fin 32) : ℝ := (retainedLabels a u z).val

def offset (a : Fin 2122) (u v : Fin 3) (z : Fin 32) : ℝ :=
  clock a v (normalForm a u z)-clock a u z

/-- The actual directed cochain recipe; no antisymmetry or clock compatibility
is inserted. The supplied stationary vector is checked in the input dataset. -/
def omega (a : Fin 2122) (π : Fin 32 → ℝ) (u v : Fin 3) : ℝ := ∑ z,π z*offset a u v z

end SixBirdsQGGR.Substrate.InputFamily
