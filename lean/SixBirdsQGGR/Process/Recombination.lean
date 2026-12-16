import SixBirdsQGGR.Process.Continuation
import SixBirdsQGGR.Operational.HistoryCanonical

/-! Actual qubit Hadamard on the final order flag, with the final target
retained. The complete operator gives a lawful full-process continuation. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Recombination
open Operational.History.Wiring FinalOperations

def hadamard : CMatrix Qubit Qubit := fun a b =>
  if a=1 ∧ b=1 then -(quarterScale : ℂ) else quarterScale

theorem hadamard_complete : hadamard.conjTranspose * hadamard = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [hadamard,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
      Matrix.one_apply,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [quarter_scale_squared]

def finalH : CMatrix Final Final := (1 : CMatrix Qubit Qubit) ⊗ₖ hadamard

theorem final_h_complete : finalH.conjTranspose * finalH = 1 := by
  simp only [finalH,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,hadamard_complete]
  simp

def channel : KrausChannel Final := KrausChannel.ofIsometry finalH final_h_complete

def update (W : CMatrix Wire Wire) : CMatrix Wire Wire := apply channel.operator W

theorem update_entry (W : CMatrix Wire Wire) (i j : Lab) (f g : Final) :
    update W (attach i f) (attach j g) =
      (finalH * block W i j * finalH.conjTranspose) f g := by
  simp [update,apply_entry,channel,KrausChannel.ofIsometry,krausMap]

theorem update_reachable (W : CMatrix Wire Wire) (hW : Continuation.Reachable W) :
    Continuation.Reachable (update W) := by
  exact Continuation.reachable_word W hW [channel]

theorem update_projector_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    ProjectorValid (update W) := apply_projector_valid _ channel.complete W hW

theorem coherent_reachable : Continuation.Reachable WitnessModel.coherent :=
  Continuation.seed_reachable _ WitnessModel.target_normalized _

theorem classical_reachable : Continuation.Reachable WitnessModel.classical := by
  rw [WitnessModel.classical,WitnessModel.coherent,dephase_switch]
  exact Continuation.seed_reachable _ WitnessModel.target_normalized (diagonalDensity _)

end SixBirdsQGGR.Process.Recombination
