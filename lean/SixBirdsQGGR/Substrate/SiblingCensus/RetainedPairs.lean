import SixBirdsQGGR.Substrate.SiblingCensus.RetainedData
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily InputCode BornCalculus.Census

theorem point_measure (i : Fin 32) (x : Fin 4) :
    measure (BornCalculus.simplexPoint i) x = if primaryLens i=x then 1 else 0 :=
  BornCalculus.General.record_point primaryLens i x

theorem actual_geometry_point_pair (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) :
    qG K a (BornCalculus.simplexPoint 0)=qG K a (BornCalculus.simplexPoint (selectedJ a)) := by
  apply Prod.ext
  · rfl
  · funext x
    change measure (BornCalculus.simplexPoint 0) x=measure (BornCalculus.simplexPoint (selectedJ a)) x
    rw [point_measure,point_measure,selected_point_lens_equal]

theorem actual_quantum_point_pair (a : Fin 2122) :
    qQ a (BornCalculus.simplexPoint 0) ≠ qQ a (BornCalculus.simplexPoint (selectedJ a)) := by
  exact BornCalculus.frame_points_density_ne _ _ _ (selected_frame_weight_ne a)

theorem actual_quantum_not_through_geometry (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) :
    ¬ ∃ f : Set.range (qG K a) → BornCalculus.M2,
      ∀ p, qQ a p=f ⟨qG K a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  exact actual_quantum_point_pair a (h _ _ (actual_geometry_point_pair K a))

/-- Every retained original-domain case has both opposite split pairs. -/
theorem all_retained_opposite_split_pairs (a : Fin 2122) :
    (∃ p q : Preparation,qQ a p=qQ a q ∧ qG retainedK a p ≠ qG retainedK a q) ∧
    (∃ p q : Preparation,qG retainedK a p=qG retainedK a q ∧ qQ a p ≠ qQ a q) :=
  ⟨⟨perturbedPreparation (retainedAnchors a),uniformPreparation,
    actual_quantum_amplitude_pair a,actual_geometry_amplitude_pair retainedK a⟩,
    ⟨BornCalculus.simplexPoint 0,BornCalculus.simplexPoint (selectedJ a),
    actual_geometry_point_pair retainedK a,actual_quantum_point_pair a⟩⟩

end SixBirdsQGGR.Substrate.SiblingCensus
