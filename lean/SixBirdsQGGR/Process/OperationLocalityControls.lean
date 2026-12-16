import SixBirdsQGGR.Process.OperationCalibration

/-! Same total effect does not determine the actual CP operation. The full
Choi quotient separates a concrete pair and closes the lawful word square. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation.Controls
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

def bitFlip : CMatrix Qubit Qubit := fun x i => if x=i then 0 else 1
def identityHistory : History Qubit Qubit := ofFamily (fun _ : Unit => (1:CMatrix Qubit Qubit))
def flipHistory : History Qubit Qubit := ofFamily (fun _ : Unit => bitFlip)

theorem identity_complete : identityHistory.complete := by
  change identityHistory.effect=1
  rw [identityHistory,ofFamily_effect]
  simp

theorem flip_complete : flipHistory.complete := by
  change flipHistory.effect=1
  rw [flipHistory,ofFamily_effect]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlip,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply]

theorem same_effect : identityHistory.effect=flipHistory.effect :=
  identity_complete.trans flip_complete.symm

def zeroState : CMatrix Qubit Qubit := Matrix.single 0 0 1

theorem zero_positive : zeroState.PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (fun i : Qubit => if i=0 then (1:ℂ) else 0) using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zeroState,Matrix.single_apply,Matrix.vecMulVec]

theorem zero_trace : Matrix.trace zeroState=1 := by
  norm_num [zeroState,Matrix.trace,Fin.sum_univ_two]

theorem identity_zero : identityHistory.output zeroState 0 0=1 := by
  rw [identityHistory,ofFamily_output]
  simp [krausMap,zeroState]

theorem flip_zero : flipHistory.output zeroState 0 0=0 := by
  rw [flipHistory,ofFamily_output]
  norm_num [krausMap,zeroState,bitFlip,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem outputs_ne : identityHistory.output≠flipHistory.output := by
  intro h
  have he := congrArg (fun f => f zeroState 0 0) h
  dsimp only at he
  rw [identity_zero,flip_zero] at he
  norm_num at he

theorem signatures_ne : identityHistory.signature≠flipHistory.signature := by
  intro h
  exact outputs_ne (funext ((signature_eq_iff_output _ _).mp h))

theorem effect_obstruction : LocalityObstruction History.effect History.output
    (identityHistory,flipHistory) := ⟨same_effect,outputs_ne⟩

theorem effect_not_local : ¬LocalToDomain (History.effect (I:=Qubit) (O:=Qubit)) History.output := by
  rintro ⟨bar,hbar⟩
  have hi := congrFun hbar identityHistory
  have hf := congrFun hbar flipHistory
  exact outputs_ne (hi.symm.trans ((congrArg bar same_effect).trans hf))

theorem complete_words_retain_effect (gs : List (History Qubit Qubit))
    (hg : ∀ g∈gs, g.complete) :
    (postWord gs identityHistory).effect=(postWord gs flipHistory).effect := by
  rw [word_effect gs identityHistory hg,word_effect gs flipHistory hg,same_effect]

end SixBirdsQGGR.Process.LocalOperation.Controls
