import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.ControlDescent
import SixBirdsQGGR.Substrate.CanonicalPackages
import SixBirdsQGGR.Operational.NominalPackage
import SixBirdsQGGR.Process.CausalDecomposition

/-! Original L5.DESCENT source delivery. The full complex-operator criterion,
actual native continuation squares and the declared parent packages retain
separate types. No dynamics-inclusive D1 alphabet is silently substituted for
the selected F51 preparation routes. All proofs still require a new check. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Shadows
open Process

/-- ALL complex control operators and ANY update, with no Hermitian surrogate. -/
theorem full_control_operator_criterion
    (T : CMatrix Qubit Qubit → CMatrix Qubit Qubit) :
    (∃ F : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
      ∀ R, F (diagonalControl R) = diagonalControl (T R)) ↔
      diagonalControl ∘ T = diagonalControl ∘ T ∘ diagonalControl :=
  (_root_.SixBirdsQGGR.Process.ControlDescent.full_control_descent T).1.trans (_root_.SixBirdsQGGR.Process.ControlDescent.full_control_descent T).2

/-- Exact coarse-vector readout counterpart on the entire complex domain. -/
theorem control_readout_criterion (T : CMatrix Qubit Qubit → CMatrix Qubit Qubit) :
    (∃ F : (Qubit → ℂ) → (Qubit → ℂ),
      ∀ R, F (_root_.SixBirdsQGGR.Process.ControlDescent.controlReadout R) = _root_.SixBirdsQGGR.Process.ControlDescent.controlReadout (T R)) ↔
      diagonalControl ∘ T = diagonalControl ∘ T ∘ diagonalControl :=
  _root_.SixBirdsQGGR.Process.ControlDescent.control_readout_descent_iff T

theorem full_switch_operator_criterion (T : CMatrix Wire Wire → CMatrix Wire Wire) :
    (∃ F : CMatrix Wire Wire → CMatrix Wire Wire,
      ∀ W, F (dephase W) = dephase (T W)) ↔
      dephase ∘ T = dephase ∘ T ∘ dephase := _root_.SixBirdsQGGR.Process.ControlDescent.full_process_descent T

/-- The same criterion on the actual continuation-stable native state carrier. -/
theorem native_criterion (T : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) :
    (∃ F : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State, ∀ s, F (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (T s)) ↔
      _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ T = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ T ∘ _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q :=
  (_root_.SixBirdsQGGR.Process.ControlDescent.descent_iff_fibers _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_idempotent T).trans
    (_root_.SixBirdsQGGR.Process.ControlDescent.fibers_iff_composition _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_idempotent T)

/-- A proved operator law returns through the ACTUAL representation square.
The premise is a representation equation, not a supplied descent conclusion. -/
theorem native_descent_of_operator
    (T : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) (U : CMatrix Wire Wire → CMatrix Wire Wire)
    (hreturn : ∀ s, _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (T s) = U (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s))
    (hU : dephase ∘ U = dephase ∘ U ∘ dephase) :
    _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ T = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ T ∘ _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q := by
  funext s
  apply _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix_injective
  change _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (T s)) = _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (T (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s)))
  calc
    _ = dephase (U (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s)) :=
      (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix (T s)).trans
        (congrArg dephase (hreturn s))
    _ = dephase (U (dephase (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s))) :=
      congrFun hU (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s)
    _ = dephase (U (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix
        (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s))) :=
      congrArg (fun z => dephase (U z))
        (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix s).symm
    _ = _ := ((_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix
        (T (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s))).trans
          (congrArg dephase (hreturn (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s)))).symm

/-- Literally |0><+|,|1><-|: completeness, all-output diagonality and failure. -/
theorem x_control_return :
    (∑ b, (_root_.SixBirdsQGGR.Process.ControlDescent.xKraus b).conjTranspose * _root_.SixBirdsQGGR.Process.ControlDescent.xKraus b) = 1 ∧
      (∀ R, diagonalControl (_root_.SixBirdsQGGR.Process.ControlDescent.xRecord R) = _root_.SixBirdsQGGR.Process.ControlDescent.xRecord R) ∧
      ¬ (∃ F : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
        ∀ R, F (diagonalControl R) = diagonalControl (_root_.SixBirdsQGGR.Process.ControlDescent.xRecord R)) :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.x_complete, _root_.SixBirdsQGGR.Process.ControlDescent.x_outputs_diagonal, _root_.SixBirdsQGGR.Process.ControlDescent.x_not_descending⟩

/-- diag(1,i) passes on EVERY complex matrix, not only diagonal inputs. -/
theorem phase_control_return :
    IsEncoding _root_.SixBirdsQGGR.Process.ControlDescent.phaseControl ∧
      (∀ R, diagonalControl (_root_.SixBirdsQGGR.Process.ControlDescent.phaseMap R) = diagonalControl R) ∧
      diagonalControl ∘ _root_.SixBirdsQGGR.Process.ControlDescent.phaseMap = diagonalControl ∘ _root_.SixBirdsQGGR.Process.ControlDescent.phaseMap ∘ diagonalControl :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.phase_complete, _root_.SixBirdsQGGR.Process.ControlDescent.phase_all_operators, _root_.SixBirdsQGGR.Process.ControlDescent.phase_descending⟩

/-- SAME channels on actual final control: no independent lookalike update. -/
theorem native_channel_squares (s : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) :
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s) = _root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s) ∧
      _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s) :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.native_x_square s, _root_.SixBirdsQGGR.Process.ControlDescent.native_phase_square s⟩

theorem local_to_final_operators :
    (∀ b, _root_.SixBirdsQGGR.Process.ControlDescent.xFinalKraus b = (1 : CMatrix Qubit Qubit) ⊗ₖ _root_.SixBirdsQGGR.Process.ControlDescent.xKraus b) ∧
      _root_.SixBirdsQGGR.Process.ControlDescent.phaseFinal = (1 : CMatrix Qubit Qubit) ⊗ₖ _root_.SixBirdsQGGR.Process.ControlDescent.phaseControl :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.x_final_tensor, _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_tensor⟩

/-- Complete channels preserve the full seven-projector validity predicate. -/
theorem both_continuations_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    ProjectorValid (_root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap W) ∧ ProjectorValid (_root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap W) :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.x_final_valid W hW, _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_valid W hW⟩

theorem both_continuations_reachable (W : CMatrix Wire Wire)
    (hW : Continuation.Reachable W) :
    Continuation.Reachable (_root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap W) ∧
      Continuation.Reachable (_root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap W) :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.x_final_reachable W hW, _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_reachable W hW⟩

/-- On genuine normalized switch sources both future process probabilities
satisfy the native validity theorem; selected events are not normalized here. -/
theorem both_switch_probability_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) :
    ProbabilityValid (_root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap (switch ψ ρ.matrix)) ∧
      ProbabilityValid (_root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap (switch ψ ρ.matrix)) := by
  have h := both_continuations_reachable (switch ψ ρ.matrix)
    (Continuation.seed_reachable ψ hψ ρ)
  exact ⟨Continuation.reachable_probability_valid _ h.1,
    Continuation.reachable_probability_valid _ h.2⟩

/-- The bad map has diagonal OUTPUTS even on full native continuation states. -/
theorem native_x_output_fixed (s : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) : _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s) = _root_.SixBirdsQGGR.Process.ControlDescent.nativeX s := by
  apply _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix_injective
  calc
    _ = dephase (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix
        (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s)) :=
      _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix _
    _ = dephase (_root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap
        (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s)) :=
      congrArg dephase (_root_.SixBirdsQGGR.Process.ControlDescent.native_x_square s)
    _ = _root_.SixBirdsQGGR.Process.ControlDescent.xFinalMap
        (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s) :=
      _root_.SixBirdsQGGR.Process.ControlDescent.x_final_outputs_dephased _
    _ = _ := (_root_.SixBirdsQGGR.Process.ControlDescent.native_x_square s).symm

/-- The good continuation induces the identity on the actual current q-image. -/
theorem native_phase_q_identity (s : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) : _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s := by
  apply _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix_injective
  calc
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s)) = dephase (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s)) := _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix _
    _ = dephase (_root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s)) := congrArg dephase (_root_.SixBirdsQGGR.Process.ControlDescent.native_phase_square s)
    _ = dephase (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix s) := _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_all_operators _
    _ = _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) := (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix s).symm

theorem native_phase_coarse_law :
    ∃ F : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State, ∀ s, F (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) :=
  ⟨id, fun s => (native_phase_q_identity s).symm⟩

/-- This is the concrete instance of the new operator-to-native bridge. -/
theorem phase_transfer_instance :
    _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ _root_.SixBirdsQGGR.Process.ControlDescent.nativePhase = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q ∘ _root_.SixBirdsQGGR.Process.ControlDescent.nativePhase ∘ _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q :=
  native_descent_of_operator _root_.SixBirdsQGGR.Process.ControlDescent.nativePhase _root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap
    _root_.SixBirdsQGGR.Process.ControlDescent.native_phase_square _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_descending

/-- The original SAME plus/mixed pair; actual native probability, not raw trace. -/
theorem actual_bad_continuation_return :
    _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed ∧
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus) 0 = 1 ∧
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed) 0 = 1 / 2 ∧
      _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus) ≠ _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed) ∧
      ¬ (∃ F : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State, ∀ s, F (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s)) :=
  ⟨_root_.SixBirdsQGGR.Process.ControlDescent.native_equal_refinement, _root_.SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities.1,
    _root_.SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities.2, _root_.SixBirdsQGGR.Process.ControlDescent.native_x_split, _root_.SixBirdsQGGR.Process.ControlDescent.native_x_no_coarse_evolution⟩

/-- Even a scalar coarse predictor cannot recover the bad future-zero probability. -/
theorem bad_future_probability_not_coarse :
    ¬ ∃ f : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → ℝ, ∀ s, f (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s) 0 := by
  rintro ⟨f,hf⟩
  have he : _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus) 0 =
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed) 0 :=
    (hf _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus).symm.trans
      ((congrArg f _root_.SixBirdsQGGR.Process.ControlDescent.native_equal_refinement).trans (hf _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed))
  rw [_root_.SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities.1, _root_.SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities.2] at he
  norm_num at he

/-- The phase return holds for every original supplied lab Choi tester. -/
theorem phase_tester_return (M N' : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N' (sectorEffect c) (_root_.SixBirdsQGGR.Process.ControlDescent.phaseFinalMap W) =
      bornFinal M N' (sectorEffect c) W := _root_.SixBirdsQGGR.Process.ControlDescent.phase_final_sector_readout M N' W c

/-- Both queried parents on ALL continuation states are retained by phase. -/
theorem phase_both_queried_parents (s : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State) :
    _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum s ∧
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry s := by
  constructor
  · calc
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s)) :=
        (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_retains_actual_readouts _).1.symm
      _ = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) := congrArg _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum (native_phase_q_identity s)
      _ = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.quantum s := (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_retains_actual_readouts s).1
  · calc
      _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s)) :=
        (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_retains_actual_readouts _).2.symm
      _ = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) := congrArg _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (native_phase_q_identity s)
      _ = _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry s := (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_retains_actual_readouts s).2

/-- The independent recombination control still fails the same full criterion. -/
theorem recombination_failure :
    ¬ (∃ F : CMatrix Wire Wire → CMatrix Wire Wire,
      ∀ W, F (dephase W) = dephase (Recombination.update W)) :=
  _root_.SixBirdsQGGR.Process.ControlDescent.recombination_no_coarse_evolution

/-- Physical nonselective dephasing returns an actual ordered-process mixture. -/
theorem native_classical_mixture (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.realize ψ hψ ρ).val) =
        (ρ.matrix 0 0).re • branchAB ψ + (1 - (ρ.matrix 0 0).re) • branchBA ψ ∧
      ProjectorCausalSeparable (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.realize ψ hψ ρ).val)) := by
  simp only [_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q_matrix,
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.realize_matrix]
  exact ⟨dephase_real_branch_mixture ψ ρ, dephase_causal_decomposition ψ hψ ρ⟩

/-- A SINGLE branch is recovered only at strictly positive source probability. -/
theorem positive_branch_conditioning (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) (hp : 0 < (ρ.matrix c c).re) :
    conditionalComb (_root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.realize ψ hψ ρ).val) c = branch ψ c := by
  rw [_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.realize_matrix]
  apply conditionalComb_switch_nonzero ψ hψ ρ.matrix c
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.zero_re] at hre
  exact (ne_of_gt hp) hre

theorem zero_branch_control (n : _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Carrier) (c : Qubit) (hz : _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.geometry n c = 0) :
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.matrix (_root_.SixBirdsQGGR.Operational.Experiments.Physical.advance n.val _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.flagTree (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.flagLeaf c)) = 0 ∧
      ∀ P' Q' w v r o, _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.quantum n c P' Q' w v r o = 0 :=
  ⟨_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.absent_flag_zero_matrix n c hz, _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.quantum_zero n c hz⟩

/-- Both actual Track A F51 packages and the native Track B package are derived. -/
theorem both_track_packages (a : Fin 2122) :
    (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).PackageJoin ∧ _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.PackageJoin :=
  ⟨_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package_join a, _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package_join⟩

theorem both_track_f51 (a : Fin 2122) : (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.laws a).Exact ∧ _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.laws.Exact :=
  ⟨_root_.SixBirdsQGGR.Substrate.CanonicalPackages.laws_exact a, _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.laws_exact⟩

theorem track_a_parent_return (a : Fin 2122) (p : _root_.SixBirdsQGGR.Substrate.CanonicalPackages.Preparation) :
    Substrate.InputFamily.qQ a ((_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).ER p) = Substrate.InputFamily.qQ a p ∧
      Substrate.InputFamily.qG Substrate.InputCode.retainedK a ((_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).ER p) =
        Substrate.InputFamily.qG Substrate.InputCode.retainedK a p := _root_.SixBirdsQGGR.Substrate.CanonicalPackages.parent_retention a p

theorem track_b_parent_return (n : _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.quantumParent (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.ER n) = _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.quantumParent n ∧
      _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.geometryParent (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.ER n) = _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.geometryParent n := _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package_retention n

theorem track_a_reconstruction_return (a : Fin 2122) (p : _root_.SixBirdsQGGR.Substrate.CanonicalPackages.Preparation) :
    (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).EA ((_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).ER p) = (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).EA p ∧
      (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).EB ((_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).ER p) = (_root_.SixBirdsQGGR.Substrate.CanonicalPackages.package a).EB p := _root_.SixBirdsQGGR.Substrate.CanonicalPackages.reconstruction_retention a p

theorem track_b_reconstruction_return (n : _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.EA (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.ER n) = _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.EA n ∧
      _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.EB (_root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.ER n) = _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package.EB n := _root_.SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.package_reconstruction_retention n

/-- Original-row endpoint: full operator law and BOTH actual continuation returns.
Package dependencies above have concrete constructed proofs, not stored fields. -/
theorem original_descent_continuation_endpoint :
    (∀ T : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
      (∃ F : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
        ∀ R, F (diagonalControl R) = diagonalControl (T R)) ↔
        diagonalControl ∘ T = diagonalControl ∘ T ∘ diagonalControl) ∧
      (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed ∧
        _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus) 0 = 1 ∧
        _root_.SixBirdsQGGR.Operational.History.ContinuationReadouts.geometry (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed) 0 = 1 / 2 ∧
        _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativePlus) ≠ _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX _root_.SixBirdsQGGR.Process.ControlDescent.nativeMixed) ∧
        ¬ (∃ F : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State → _root_.SixBirdsQGGR.Operational.Experiments.Physical.State, ∀ s, F (_root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativeX s))) ∧
      (∀ s : _root_.SixBirdsQGGR.Operational.Experiments.Physical.State, _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q (_root_.SixBirdsQGGR.Process.ControlDescent.nativePhase s) = _root_.SixBirdsQGGR.Operational.History.ContinuationAssembly.q s) :=
  ⟨full_control_operator_criterion, actual_bad_continuation_return, native_phase_q_identity⟩

end SixBirdsQGGR.Process.Shadows

#print axioms SixBirdsQGGR.Process.Shadows.full_control_operator_criterion
#print axioms SixBirdsQGGR.Process.Shadows.full_switch_operator_criterion
#print axioms SixBirdsQGGR.Process.Shadows.native_descent_of_operator
#print axioms SixBirdsQGGR.Process.Shadows.both_switch_probability_valid
#print axioms SixBirdsQGGR.Process.Shadows.actual_bad_continuation_return
#print axioms SixBirdsQGGR.Process.Shadows.bad_future_probability_not_coarse
#print axioms SixBirdsQGGR.Process.Shadows.phase_both_queried_parents
#print axioms SixBirdsQGGR.Process.Shadows.native_classical_mixture
#print axioms SixBirdsQGGR.Process.Shadows.positive_branch_conditioning
#print axioms SixBirdsQGGR.Process.Shadows.both_track_packages
#print axioms SixBirdsQGGR.Process.Shadows.both_track_f51
#print axioms SixBirdsQGGR.Process.Shadows.original_descent_continuation_endpoint

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.Shadows do throwError "P1003 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.Shadows.full_control_operator_criterion, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.control_readout_criterion, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.full_switch_operator_criterion, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_criterion, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_descent_of_operator, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.x_control_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.phase_control_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_channel_squares, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.local_to_final_operators, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.both_continuations_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.both_continuations_reachable, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.both_switch_probability_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_x_output_fixed, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_phase_q_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_phase_coarse_law, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.phase_transfer_instance, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.actual_bad_continuation_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.bad_future_probability_not_coarse, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.phase_tester_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.phase_both_queried_parents, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.recombination_failure, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.native_classical_mixture, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.positive_branch_conditioning, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.zero_branch_control, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.both_track_packages, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.both_track_f51, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.track_a_parent_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.track_b_parent_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.track_a_reconstruction_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.track_b_reconstruction_return, "THEOREM"),
    (`SixBirdsQGGR.Process.Shadows.original_descent_continuation_endpoint, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1003 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P1003 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1003 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P1003 unsafe/partial {n}"
    logInfo m!"P1003_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1003 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1003 unexpected axiom {n}"
  logInfo m!"P1003_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P1003_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1003_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

