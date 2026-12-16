import SixBirdsQGGR.Substrate.Inputs.Landing
import BornCalculus.General.Image

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily InputCode

/-- The complete one-step window returns every original preparation by its row marginal. -/
theorem complete_window_row_return (a : Fin 2122) (p : Preparation) (i : Fin 32) :
    (∑ j, window retainedK a p (i,j)) = p.val i := by
  simp only [window, ← Finset.mul_sum,
    (micro_stochastic retainedK retained_nonnegative retained_rows_positive a i).2, mul_one]

theorem actual_causal_injective (a : Fin 2122) : Function.Injective (RetainedNotch.qC a) := by
  intro p q he
  apply Subtype.ext
  funext i
  have hw := congrArg (fun v => v.2.2) he
  have hm := congrArg (fun law => ∑ j : Fin 32, law (i,j)) hw
  change (∑ j : Fin 32,window retainedK a p (i,j))=(∑ j : Fin 32,window retainedK a q (i,j)) at hm
  simpa only [complete_window_row_return] using hm

/-- Full-domain realized-image factorization, in the exact source orientation. -/
theorem any_readout_factors_causal {Y : Type*} (a : Fin 2122) (read : Preparation → Y) :
    ∃ f : Set.range (RetainedNotch.qC a) → Y,
      ∀ p, read p = f ⟨RetainedNotch.qC a p, ⟨p,rfl⟩⟩ := by
  apply (BornCalculus.factor_on_image_iff _ _).mpr
  intro p q he
  exact congrArg read (actual_causal_injective a he)

theorem causal_recovers_join (a : Fin 2122) :
    ∃ f : Set.range (RetainedNotch.qC a) → Preparation,
      ∀ p, join a p = f ⟨RetainedNotch.qC a p, ⟨p,rfl⟩⟩ :=
  any_readout_factors_causal a (join a)

theorem causal_recovers_quantum (a : Fin 2122) :
    ∃ f : Set.range (RetainedNotch.qC a) → BornCalculus.M2,
      ∀ p, qQ a p = f ⟨RetainedNotch.qC a p, ⟨p,rfl⟩⟩ :=
  any_readout_factors_causal a (qQ a)

theorem causal_recovers_geometry (a : Fin 2122) :
    ∃ f : Set.range (RetainedNotch.qC a) →
      (Fin 4 → Fin 4 → ℝ≥0∞) × (Fin 4 → ℝ),
      ∀ p, qG retainedK a p = f ⟨RetainedNotch.qC a p, ⟨p,rfl⟩⟩ :=
  any_readout_factors_causal a (qG retainedK a)

/-- The join is the original preparation, hence returns every declared readout. -/
theorem any_readout_factors_join {Y : Type*} (a : Fin 2122) (read : Preparation → Y) :
    ∃ f : Set.range (join a) → Y,
      ∀ p, read p = f ⟨join a p, ⟨p,rfl⟩⟩ := by
  exact ⟨fun p => read p.val,fun _ => rfl⟩

theorem causal_quantum_join_injective (a : Fin 2122) :
    Function.Injective (fun p : Preparation => (qQ a p,RetainedNotch.qC a p)) := by
  intro p q h
  exact actual_causal_injective a (congrArg Prod.snd h)

end SixBirdsQGGR.Substrate.SiblingCensus
