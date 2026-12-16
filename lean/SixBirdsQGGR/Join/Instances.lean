import SixBirdsQGGR.Join.QuantumProtocols
import SixBirdsQGGR.Adequacy.FamilyA

noncomputable section
open scoped InnerProductSpace
namespace SixBirdsQGGR.Recombination
open QuantumObservability

inductive Op where
  | cz | h
  deriving DecidableEq, Fintype

def protocol : Op → KrausChannel (Fin 8)
  | .cz => QubitGates.czChannel
  | .h => QubitGates.hChannel

def word : List Op := [.cz, .h]

def nativeZZ : HS.HermitianSpace (Fin 8) :=
  HS.hermitianEquiv (Fin 8) ⟨QubitGates.zz, by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [QubitGates.zz, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.ext_iff]⟩

def xObservable : HS.HermitianSpace (Fin 8) := Adequacy.FamilyAProbe.observable

theorem nativeZZ_mem : nativeZZ ∈ LinearMap.range (HS.pinch FamilyA.sector) := by
  apply (HS.mem_range_pinch_iff _ _).mpr
  intro i j hij
  have hne : i ≠ j := fun h => hij (congrArg FamilyA.sector h)
  change QubitGates.zz i j = 0
  simp [QubitGates.zz, Matrix.diagonal_apply, hne]

theorem matrix_adjoint_isometry (V : CMatrix (Fin 8) (Fin 8)) (hV : IsEncoding V)
    (A : HS.HermitianSpace (Fin 8)) :
    HS.toMatrix ((KrausChannel.ofIsometry V hV).onHS.adjoint A) =
      V.conjTranspose * HS.toMatrix A * V := by
  rw [KrausChannel.heisenberg_formula, HS.toMatrix_kraus]
  simp [KrausChannel.ofIsometry, krausMap]

theorem ordered_pullback :
    Observability.pullback (heisenberg (fun u => (protocol u).onHS)) word nativeZZ =
      xObservable := by
  apply HS.toMatrix_injective
  change HS.toMatrix (QubitGates.czChannel.onHS.adjoint
    (QubitGates.hChannel.onHS.adjoint nativeZZ)) = QubitGates.xg
  simp only [QubitGates.czChannel, QubitGates.hChannel, matrix_adjoint_isometry]
  change QubitGates.cz.conjTranspose *
      ((QubitGates.hadamard Code8.edgeCoefficient).conjTranspose * QubitGates.zz *
        QubitGates.hadamard Code8.edgeCoefficient) * QubitGates.cz = _
  rw [QubitGates.hadamard_pullback_zz _ Code8.edgeCoefficient_norm,
    QubitGates.cz_pullback_xgza]

theorem x_in_closure : xObservable ∈
    Observability.closure (heisenberg (fun u => (protocol u).onHS))
      (LinearMap.range (HS.pinch FamilyA.sector)) := by
  rw [← ordered_pullback, Observability.closure_eq_wordSpace]
  exact (le_iSup (fun w : List Op =>
    (LinearMap.range (HS.pinch FamilyA.sector)).map
      (Observability.pullback (heisenberg (fun u => (protocol u).onHS)) w)) word)
    (Submodule.mem_map.mpr ⟨nativeZZ, nativeZZ_mem, rfl⟩)

theorem x_not_native : xObservable ∉ LinearMap.range (HS.pinch FamilyA.sector) := by
  intro h
  have hz := (HS.mem_range_pinch_iff _ _).mp h (0 : Fin 8) (4 : Fin 8) (by decide)
  change (1 : ℂ) = 0 at hz
  exact one_ne_zero hz

/-- A genuinely generated future q-observable lies outside the initial native space. -/
theorem strict_closure : LinearMap.range (HS.pinch FamilyA.sector) <
    Observability.closure (heisenberg (fun u => (protocol u).onHS))
      (LinearMap.range (HS.pinch FamilyA.sector)) := by
  refine lt_of_le_of_ne (Observability.initial_le_closure _ _) ?_
  intro h
  apply x_not_native
  rw [h]
  exact x_in_closure

theorem difference_x (t s : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1)
    (hs0 : -1 ≤ s) (hs1 : s ≤ 1) :
    stateDifference (stateOfDensity (FamilyA.state t ht0 ht1))
      (stateOfDensity (FamilyA.state s hs0 hs1)) xObservable = t - s := by
  change inner ℝ (stateOfDensity (FamilyA.state t ht0 ht1) -
    stateOfDensity (FamilyA.state s hs0 hs1)) xObservable = _
  rw [HS.inner_eq_trace]
  change (Matrix.trace (((FamilyA.state t ht0 ht1).matrix -
    (FamilyA.state s hs0 hs1).matrix) * QubitGates.xg)).re = _
  rw [FamilyA.state_matrix, FamilyA.state_matrix, Matrix.sub_mul, Matrix.trace_sub,
    FamilyA.coherence_expectation, FamilyA.coherence_expectation]
  simp

theorem equal_initial_readout (t s : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1)
    (hs0 : -1 ≤ s) (hs1 : s ≤ 1) :
    pinching FamilyA.sector (FamilyA.state t ht0 ht1).matrix =
      pinching FamilyA.sector (FamilyA.state s hs0 hs1).matrix := by
  rw [FamilyA.state_matrix, FamilyA.state_matrix,
    FamilyA.pinched_constant, FamilyA.pinched_constant]

/-- The actual chronological CZ/H protocol separates every distinct pair in this family. -/
theorem future_separates (t s : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1)
    (hs0 : -1 ≤ s) (hs1 : s ≤ 1) (hne : t ≠ s) :
    pinching FamilyA.sector (forwardDensity protocol word (FamilyA.state t ht0 ht1)).matrix ≠
      pinching FamilyA.sector (forwardDensity protocol word (FamilyA.state s hs0 hs1)).matrix := by
  intro h
  have hh : HS.pinch FamilyA.sector
      (forward (fun u => (protocol u).onHS) word (stateOfDensity (FamilyA.state t ht0 ht1))) =
    HS.pinch FamilyA.sector
      (forward (fun u => (protocol u).onHS) word (stateOfDensity (FamilyA.state s hs0 hs1))) := by
    apply HS.toMatrix_injective
    simpa only [HS.toMatrix_pinch, ← stateOfDensity_forward, toMatrix_stateOfDensity] using h
  have hz := (native_readout_iff _ _ _).mp hh nativeZZ nativeZZ_mem
  rw [difference_after_forward, ordered_pullback, difference_x] at hz
  exact hne (sub_eq_zero.mp hz)

end SixBirdsQGGR.Recombination
