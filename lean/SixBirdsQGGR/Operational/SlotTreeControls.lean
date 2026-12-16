import SixBirdsQGGR.Operational.SlotTreeExperiment

/-! A constructed Bool instrument retains a zero-probability public branch.
Slot order and report identities are checked on the original syntax, before
any process representation or selected-event normalization. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree.Controls
open Process Process.LocalOperation

def zeroHistory : History Final Final := ofFamily (fun _ : Fin 0 => (0:CMatrix Final Final))

theorem zero_output (X : CMatrix Final Final) : zeroHistory.output X=0 := by
  rw [zeroHistory,ofFamily_output]
  simp [krausMap]

theorem zero_effect : zeroHistory.effect=0 := by
  rw [zeroHistory,ofFamily_effect]
  simp

def reports (b : Bool) : History Final Final := if b then zeroHistory else Controller.identityHistory Final

theorem reports_complete : (forget reports).complete := by
  change (forget reports).effect=1
  rw [forget_effect]
  simp only [Fintype.sum_bool,reports,ite_true,ite_false,zero_effect,zero_add,add_zero]
  exact Controller.identity_complete

def core : Tree Qubit Qubit .before Final :=
  .first (fun _ => .second (fun _ => .finish (Controller.identityHistory Final) Controller.identity_complete))

def tree : Tree Qubit Qubit .before Final := .step reports reports_complete (fun _ => core)

def missingPath (a b : Qubit) : Paths tree a b := ⟨true,()⟩
def livePath (a b : Qubit) : Paths tree a b := ⟨false,()⟩

theorem paths_distinct (a b : Qubit) : missingPath a b≠livePath a b := by
  intro he
  have h := congrArg Sigma.fst he
  change true=false at h
  cases h

theorem zero_path (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix Final Final) :
    pathOutput tree a b (missingPath a b) h k X=0 := by
  simp only [tree,missingPath,core,pathOutput,reports,ite_true,zero_output,Controller.identity_output]
  simp [History.output,krausMap]

theorem coded_zero_path (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix Final Final) :
    compiledPathOutput .before (extract tree) a b
      ((codeEquiv tree a b).symm (missingPath a b)) h k X=0 := by
  rw [code_path_return,(codeEquiv tree a b).apply_symm_apply,zero_path]

theorem no_reversed_visits (a b : Qubit) : visits tree a b (livePath a b)≠[Slot.b,Slot.a] := by
  rw [visits_return]
  simp [required]

end SixBirdsQGGR.Operational.SlotTree.Controls
