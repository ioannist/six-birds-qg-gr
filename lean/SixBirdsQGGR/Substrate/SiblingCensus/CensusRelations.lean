import SixBirdsQGGR.Substrate.SiblingCensus.RetainedPairs
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily InputCode

theorem actual_causal_not_through_quantum (a : Fin 2122) :
    ¬ ∃ f : Set.range (qQ a) →
      (WithTop ℝ) × (RetainedNotch.ProtocolEdge → ℝ) × (Fin 32 × Fin 32 → ℝ),
      ∀ p,RetainedNotch.qC a p=f ⟨qQ a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  have hc := h _ _ (actual_quantum_amplitude_pair a)
  have hp := actual_causal_injective a hc
  exact actual_geometry_amplitude_pair retainedK a (congrArg (qG retainedK a) hp)

theorem actual_causal_not_through_geometry (a : Fin 2122) :
    ¬ ∃ f : Set.range (qG retainedK a) →
      (WithTop ℝ) × (RetainedNotch.ProtocolEdge → ℝ) × (Fin 32 × Fin 32 → ℝ),
      ∀ p,RetainedNotch.qC a p=f ⟨qG retainedK a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  have hc := h _ _ (actual_geometry_point_pair retainedK a)
  have hp := actual_causal_injective a hc
  exact actual_quantum_point_pair a (congrArg (qQ a) hp)

theorem actual_join_not_through_quantum (a : Fin 2122) :
    ¬ ∃ f : Set.range (qQ a) → Preparation,
      ∀ p,join a p=f ⟨qQ a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  have hp := h _ _ (actual_quantum_amplitude_pair a)
  exact actual_geometry_amplitude_pair retainedK a (congrArg (qG retainedK a) hp)

theorem actual_join_not_through_geometry (a : Fin 2122) :
    ¬ ∃ f : Set.range (qG retainedK a) → Preparation,
      ∀ p,join a p=f ⟨qG retainedK a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  have hp := h _ _ (actual_geometry_point_pair retainedK a)
  exact actual_quantum_point_pair a (congrArg (qQ a) hp)

/-- A kernel-only geometry is constant on the original whole simplex, hence
cannot be a strict sibling of any parent. -/
theorem actual_kernel_only_nonsibling {Y : Type*} (a : Fin 2122) (parent : Preparation → Y) :
    ∃ f : Set.range parent → (Fin 4 → Fin 4 → ℝ≥0∞),
      ∀ p : Preparation,distance retainedK a=f ⟨parent p,⟨p,rfl⟩⟩ :=
  kernel_only_metric_factors_any_parent retainedK a parent

/-- Source coherence requires unboundedly many macro states in its refinement
family. Every lens on this fixed 32-state carrier has at most 32 realized atoms. -/
theorem fixed_carrier_lens_range_bound {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : Fin 32 → Y) : Fintype.card (Set.range f) ≤ 32 := by
  simpa only [Fintype.card_fin] using (Fintype.card_range_le f)

end SixBirdsQGGR.Substrate.SiblingCensus
