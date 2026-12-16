import SixBirdsQGGR.Join.QuantumProtocols

noncomputable section
open scoped InnerProductSpace
namespace SixBirdsQGGR.QuantumObservability

variable {ι X U : Type*} [Fintype ι] [DecidableEq X]

theorem closure_eq_initial_of_invariant
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) (labels : ι → X)
    (hinv : Observability.Invariant (heisenberg Ψ) (LinearMap.range (HS.pinch labels))) :
    Observability.closure (heisenberg Ψ) (LinearMap.range (HS.pinch labels)) =
      LinearMap.range (HS.pinch labels) :=
  le_antisymm (Observability.closure_le _ _ _ le_rfl hinv)
    (Observability.initial_le_closure _ _)

/-- Adjoint invariance of the native observables excludes hidden-to-native dynamics. -/
theorem pinching_comp_eq_pinching_comp_pinching
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) (labels : ι → X)
    (hinv : Observability.Invariant (heisenberg Ψ) (LinearMap.range (HS.pinch labels)))
    (u : U) :
    HS.pinchContinuous labels ∘L Ψ u =
      HS.pinchContinuous labels ∘L Ψ u ∘L HS.pinchContinuous labels := by
  ext ρ : 1
  apply ext_inner_right ℝ
  intro x
  have hm : (Ψ u).adjoint (HS.pinch labels x) ∈ LinearMap.range (HS.pinch labels) :=
    hinv u (Submodule.mem_map.mpr ⟨HS.pinch labels x, ⟨x, rfl⟩, rfl⟩)
  have hfix : HS.pinch labels ((Ψ u).adjoint (HS.pinch labels x)) =
      (Ψ u).adjoint (HS.pinch labels x) := by
    rcases hm with ⟨y, hy⟩
    rw [← hy]
    exact LinearMap.congr_fun (HS.pinch_idempotent labels) y
  change inner ℝ (HS.pinch labels (Ψ u ρ)) x =
    inner ℝ (HS.pinch labels (Ψ u (HS.pinch labels ρ))) x
  rw [HS.pinch_symmetric, HS.pinch_symmetric]
  rw [← (Ψ u).adjoint_inner_right, ← (Ψ u).adjoint_inner_right]
  rw [HS.pinch_symmetric, hfix]

theorem invariant_channel_matrix [DecidableEq ι] (C : U → KrausChannel ι) (labels : ι → X)
    (hinv : Observability.Invariant (heisenberg (fun u => (C u).onHS))
      (LinearMap.range (HS.pinch labels))) (u : U) (ρ : Density ι) :
    pinching labels (krausMap (C u).operator ρ.matrix) =
      pinching labels (krausMap (C u).operator (pinching labels ρ.matrix)) := by
  have h := pinching_comp_eq_pinching_comp_pinching (fun u => (C u).onHS) labels hinv u
  have hh := congrArg (fun f : HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι =>
    HS.toMatrix (f (stateOfDensity ρ))) h
  simpa [HS.pinchContinuous, KrausChannel.onHS] using hh

end SixBirdsQGGR.QuantumObservability
