import SixBirdsQGGR.Foundation.Channel
import SixBirdsQGGR.Join.PredictiveQuotient

noncomputable section
namespace SixBirdsQGGR.QuantumObservability

variable {ι X U : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

def forwardDensity (C : U → KrausChannel ι) : List U → Density ι → Density ι
  | [], ρ => ρ
  | u :: w, ρ => forwardDensity C w ((C u).apply ρ)

theorem stateOfDensity_apply (C : KrausChannel ι) (ρ : Density ι) :
    stateOfDensity (C.apply ρ) = C.onHS (stateOfDensity ρ) := by
  apply HS.toMatrix_injective
  rfl

theorem stateOfDensity_forward (C : U → KrausChannel ι) (w : List U) (ρ : Density ι) :
    stateOfDensity (forwardDensity C w ρ) =
      forward (fun u => (C u).onHS) w (stateOfDensity ρ) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons u w ih =>
    change stateOfDensity (forwardDensity C w ((C u).apply ρ)) =
      forward (fun u => (C u).onHS) w ((C u).onHS (stateOfDensity ρ))
    rw [ih, stateOfDensity_apply]

/-- All finite physical protocols preserve density states by construction. Agreement
on W* is equivalent to equality of every actual future sector-pinched density matrix. -/
theorem closure_iff_future_density (C : U → KrausChannel ι) (labels : ι → X)
    (ρ σ : Density ι) :
    Observability.closure (heisenberg (fun u => (C u).onHS))
        (LinearMap.range (HS.pinch labels)) ≤
      (stateDifference (stateOfDensity ρ) (stateOfDensity σ)).ker ↔
    ∀ w, pinching labels (forwardDensity C w ρ).matrix =
      pinching labels (forwardDensity C w σ).matrix := by
  have h := closure_iff_future_matrices (fun u => (C u).onHS) labels
    (stateOfDensity ρ) (stateOfDensity σ)
  simpa only [← stateOfDensity_forward, toMatrix_stateOfDensity] using h

end SixBirdsQGGR.QuantumObservability
