import SixBirdsQGGR.Process.RecombinationReadout
import SixBirdsQGGR.Process.FinalBlockChannels

/-! Concrete strict Heisenberg enlargement on the represented continuation
domain. The witness pair is the actual trace-four switch/dephasing pair, and
the distinguishing readout retains the actual laboratory tester. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.HeisenbergClosure
open Recombination ContinuationHS QuantumObservability

def coherentState : HS.HermitianSpace Wire := rawState WitnessModel.coherent
  (switch_positive WitnessModel.target WitnessModel.control).isHermitian

def classicalState : HS.HermitianSpace Wire := rawState WitnessModel.classical
  (dephase_switch_positive WitnessModel.target WitnessModel.control).isHermitian

theorem initial_native_equal : HS.pinch controlLabel coherentState = HS.pinch controlLabel classicalState := by
  apply HS.toMatrix_injective
  exact WitnessModel.equal_dephasing

theorem future_native_different :
    HS.pinch controlLabel (forward schrodinger [channel] coherentState) ≠
      HS.pinch controlLabel (forward schrodinger [channel] classicalState) := by
  intro he
  apply future_dephase_split
  have hm := congrArg HS.toMatrix he
  simpa only [HS.toMatrix_pinch,forward_matrix,coherentState,classicalState,raw_state_matrix,
    pinching_return,Continuation.run,update] using hm

def futureSpan : Submodule ℝ (HS.HermitianSpace Wire) :=
  Observability.closure (heisenberg schrodinger) native

/-- A constructed strict instance of the existing all-future readout theorem.
No future-separation premise is stored in an input record. -/
theorem strict_enlargement : native < futureSpan := by
  refine lt_of_le_of_ne (Observability.initial_le_closure (heisenberg schrodinger) native) ?_
  intro heq
  have hc : futureSpan ≤ (stateDifference coherentState classicalState).ker := by
    rw [← heq]
    intro x hx
    exact (native_readout_iff controlLabel coherentState classicalState).mp initial_native_equal x hx
  have hf := (closure_iff_future_pinched schrodinger controlLabel coherentState classicalState).mp hc
  exact future_native_different (hf [channel])

theorem pair_and_future_reachable :
    Continuation.Reachable WitnessModel.coherent ∧ Continuation.Reachable WitnessModel.classical ∧
    Continuation.Reachable (update WitnessModel.coherent) ∧
    Continuation.Reachable (update WitnessModel.classical) :=
  ⟨coherent_reachable,classical_reachable,update_reachable _ coherent_reachable,
    update_reachable _ classical_reachable⟩

theorem normalized_coherent_tester :
    (bornFinal identityChoi identityChoi (sectorEffect 0) ((1/4 : ℝ) • update WitnessModel.coherent)).re = 1/4 := by
  have h := born_real_scale identityChoi identityChoi (sectorEffect 0) (update WitnessModel.coherent)
  rw [coherent_future_one] at h
  norm_num at h
  linarith

theorem normalized_classical_tester :
    (bornFinal identityChoi identityChoi (sectorEffect 0) ((1/4 : ℝ) • update WitnessModel.classical)).re = 1/8 := by
  have h := born_real_scale identityChoi identityChoi (sectorEffect 0) (update WitnessModel.classical)
  rw [classical_future_half] at h
  norm_num at h
  linarith

theorem normalized_tester_gap :
    (bornFinal identityChoi identityChoi (sectorEffect 0) ((1/4 : ℝ) • update WitnessModel.coherent)).re -
      (bornFinal identityChoi identityChoi (sectorEffect 0) ((1/4 : ℝ) • update WitnessModel.classical)).re = 1/8 := by
  rw [normalized_coherent_tester,normalized_classical_tester]
  norm_num

theorem hadamard_not_block : ¬ BlockKraus.BlockDiagonal Prod.snd finalH := by
  intro h
  have hz := h (0,0) (0,1) (by decide)
  simp [finalH,hadamard,Matrix.kroneckerMap_apply,Matrix.one_apply] at hz
  nlinarith [Operational.History.Wiring.quarter_scale_squared]

end SixBirdsQGGR.Process.HeisenbergClosure
