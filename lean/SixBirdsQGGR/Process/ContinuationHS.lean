import SixBirdsQGGR.Process.Continuation
import SixBirdsQGGR.Process.SectorReadouts
import SixBirdsQGGR.Join.QuantumProtocols

/-! Full-process continuation on the actual Hermitian HS carrier. Raw trace-four
processes and trace-one matrix densities have separate maps and explicit scale
returns. No raw Born tester is identified with a plain control marginal. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ContinuationHS
open FinalOperations QuantumObservability

def controlLabel (i : Wire) : Qubit := i.2.2.2.2.2

def native : Submodule ℝ (HS.HermitianSpace Wire) := LinearMap.range (HS.pinch controlLabel)

theorem pinching_return (W : CMatrix Wire Wire) : pinching controlLabel W = dephase W := rfl

def rawState (W : CMatrix Wire Wire) (hW : W.IsHermitian) : HS.HermitianSpace Wire :=
  HS.hermitianEquiv Wire ⟨W,hW⟩

theorem raw_state_matrix (W : CMatrix Wire Wire) (hW : W.IsHermitian) :
    HS.toMatrix (rawState W hW) = W := rfl

def schrodinger (C : KrausChannel Final) : HS.HermitianSpace Wire →L[ℝ] HS.HermitianSpace Wire :=
  (liftChannel C).onHS

theorem forward_matrix (u : List (KrausChannel Final)) (W : HS.HermitianSpace Wire) :
    HS.toMatrix (forward schrodinger u W) = Continuation.run (HS.toMatrix W) u := by
  induction u generalizing W with
  | nil => rfl
  | cons C u ih =>
    change HS.toMatrix (forward schrodinger u (schrodinger C W)) = _
    rw [ih]
    change Continuation.run (HS.toMatrix ((liftChannel C).onHS W)) u = _
    rw [lift_channel_matrix]
    rfl

theorem apply_smul {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (c : ℝ) (W : CMatrix Wire Wire) : apply K (c • W) = c • apply K W := by
  rw [apply_lift,apply_lift]
  exact (HS.krausLinear (fun r => lift (K r))).map_smul c W

theorem run_smul (c : ℝ) (W : CMatrix Wire Wire) (u : List (KrausChannel Final)) :
    Continuation.run (c • W) u = c • Continuation.run W u := by
  induction u generalizing W with
  | nil => rfl
  | cons C u ih =>
    change Continuation.run (apply C.operator (c • W)) u = _
    rw [apply_smul,ih]
    rfl

def normalizedDensity (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ht : Matrix.trace W = 4) :
    Density Wire where
  matrix := (1/4 : ℝ) • W
  positive := hp.smul (by norm_num)
  trace_one := by rw [Matrix.trace_smul,ht]; norm_num

theorem density_forward_matrix (u : List (KrausChannel Final)) (ρ : Density Wire) :
    (forwardDensity liftChannel u ρ).matrix = Continuation.run ρ.matrix u := by
  calc
    _ = HS.toMatrix (stateOfDensity (forwardDensity liftChannel u ρ)) := rfl
    _ = _ := by
      rw [stateOfDensity_forward]
      change HS.toMatrix (forward schrodinger u (stateOfDensity ρ)) = _
      exact forward_matrix u _

theorem normalized_forward_matrix (u : List (KrausChannel Final))
    (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ht : Matrix.trace W = 4) :
    (forwardDensity liftChannel u (normalizedDensity W hp ht)).matrix =
      (1/4 : ℝ) • Continuation.run W u := by
  rw [density_forward_matrix]
  exact run_smul (1/4) W u

theorem born_real_scale (M N : Choi) (E : CMatrix Final Final) (W : CMatrix Wire Wire) :
    (bornFinal M N E W).re = 4 * (bornFinal M N E ((1/4 : ℝ) • W)).re := by
  simp [bornFinal,Matrix.submatrix_smul,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul]
  <;> ring

end SixBirdsQGGR.Process.ContinuationHS
