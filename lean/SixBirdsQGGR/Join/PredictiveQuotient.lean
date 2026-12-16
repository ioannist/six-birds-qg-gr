import SixBirdsQGGR.Foundation.HilbertSchmidt
import SixBirdsQGGR.Join.ObservableClosure

noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace SixBirdsQGGR.QuantumObservability

variable {ι X U : Type*} [Fintype ι] [DecidableEq X]

/-- Schrödinger maps act on the real Hermitian HS space; their actual HS adjoints
act on observables. Complete positivity is unnecessary for this linear equivalence. -/
def heisenberg (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) :
    U → HS.HermitianSpace ι →ₗ[ℝ] HS.HermitianSpace ι :=
  fun u => (Ψ u).adjoint.toLinearMap

/-- A chronological protocol applies the head operation first. -/
def forward (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) :
    List U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι
  | [] => ContinuousLinearMap.id ℝ _
  | u :: w => forward Ψ w ∘L Ψ u

def stateDifference (ρ σ : HS.HermitianSpace ι) : HS.HermitianSpace ι →ₗ[ℝ] ℝ :=
  (innerSL ℝ (ρ - σ)).toLinearMap

theorem word_pairing (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι)
    (w : List U) (ρ x : HS.HermitianSpace ι) :
    inner ℝ (forward Ψ w ρ) x = inner ℝ ρ (Observability.pullback (heisenberg Ψ) w x) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons u w ih =>
    change inner ℝ (forward Ψ w (Ψ u ρ)) x =
      inner ℝ ρ ((Ψ u).adjoint (Observability.pullback (heisenberg Ψ) w x))
    rw [ih]
    exact ((Ψ u).adjoint_inner_right _ _).symm

/-- Agreement on every native observable is precisely equality of the pinched matrices. -/
theorem native_readout_iff (labels : ι → X) (ρ σ : HS.HermitianSpace ι) :
    HS.pinch labels ρ = HS.pinch labels σ ↔
      ∀ x, x ∈ LinearMap.range (HS.pinch labels) → stateDifference ρ σ x = 0 := by
  constructor
  · intro h x hx
    rcases hx with ⟨y, rfl⟩
    change inner ℝ (ρ - σ) (HS.pinch labels y) = 0
    rw [← HS.pinch_symmetric]
    have hz : HS.pinch labels (ρ - σ) = 0 := by rw [map_sub, h, sub_self]
    rw [hz, inner_zero_left]
  · intro h
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply ext_inner_right ℝ
    intro y
    rw [inner_zero_left, HS.pinch_symmetric]
    exact h (HS.pinch labels y) ⟨y, rfl⟩

theorem difference_after_forward
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) (w : List U)
    (ρ σ x : HS.HermitianSpace ι) :
    stateDifference (forward Ψ w ρ) (forward Ψ w σ) x =
      stateDifference ρ σ (Observability.pullback (heisenberg Ψ) w x) := by
  change inner ℝ (forward Ψ w ρ - forward Ψ w σ) x = _
  rw [← map_sub, word_pairing]
  rfl

/-- The least Heisenberg-invariant refinement is equivalent to all future q-readouts,
for every finite chronological word and every pair of Hermitian inputs. -/
theorem closure_iff_future_pinched
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι)
    (labels : ι → X) (ρ σ : HS.HermitianSpace ι) :
    Observability.closure (heisenberg Ψ) (LinearMap.range (HS.pinch labels)) ≤
        (stateDifference ρ σ).ker ↔
      ∀ w, HS.pinch labels (forward Ψ w ρ) = HS.pinch labels (forward Ψ w σ) := by
  rw [Observability.future_readout_iff]
  constructor
  · intro h w
    apply (native_readout_iff labels _ _).mpr
    intro x hx
    rw [difference_after_forward]
    exact h w x hx
  · intro h w x hx
    rw [← difference_after_forward]
    exact (native_readout_iff labels _ _).mp (h w) x hx

theorem closure_iff_future_matrices
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι)
    (labels : ι → X) (ρ σ : HS.HermitianSpace ι) :
    Observability.closure (heisenberg Ψ) (LinearMap.range (HS.pinch labels)) ≤
        (stateDifference ρ σ).ker ↔
      ∀ w, pinching labels (HS.toMatrix (forward Ψ w ρ)) =
        pinching labels (HS.toMatrix (forward Ψ w σ)) := by
  rw [closure_iff_future_pinched]
  apply forall_congr'
  intro w
  constructor
  · intro h
    simpa only [HS.toMatrix_pinch] using congrArg HS.toMatrix h
  · intro h
    apply HS.toMatrix_injective
    simpa only [HS.toMatrix_pinch] using h

theorem quantum_stabilization
    (Ψ : U → HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι) (labels : ι → X) :
    ∃ n ≤ Fintype.card ι ^ 2 - Module.finrank ℝ (LinearMap.range (HS.pinch labels)),
      Observability.stage (heisenberg Ψ) (LinearMap.range (HS.pinch labels)) n =
      Observability.stage (heisenberg Ψ) (LinearMap.range (HS.pinch labels)) (n + 1) := by
  simpa only [HS.finrank_hermitianSpace] using
    Observability.finite_stabilization (heisenberg Ψ) (LinearMap.range (HS.pinch labels))

/-- The positivity and Hermiticity of density states are proved by their native matrix data. -/
def stateOfDensity (ρ : Density ι) : HS.HermitianSpace ι :=
  HS.hermitianEquiv ι ⟨ρ.matrix, ρ.positive.isHermitian⟩

@[simp] theorem toMatrix_stateOfDensity (ρ : Density ι) :
    HS.toMatrix (stateOfDensity ρ) = ρ.matrix := rfl

end SixBirdsQGGR.QuantumObservability
