import SixBirdsQGGR.Operational.DynamicCutData
import SixBirdsQGGR.Operational.DynamicTreeCodes

/-! The physical compiler retains prefix, middle and final public reports.
Counterfactual A-tagged middle reports have zero output but remain in the
declared alphabet. Recorded output codes contain the actual compatible path. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicCut
open Process Process.LocalOperation
variable {I:Type} [Fintype I] [DecidableEq I] (C:Prefix I)

abbrev FullCodes := (a:Qubit) × (b:Qubit) × DynamicTree.Codes (s:=.before) (I:=I) C a b

instance fullCodesFintype : Fintype (FullCodes C) := by
  dsimp [FullCodes,DynamicTree.Codes]
  infer_instance
instance fullCodesDecidableEq : DecidableEq (FullCodes C) := Classical.decEq _

def recordedLast (b:Qubit) : History (DependentCut.BPort (D:=Memory C)) (Final×FullCodes C) :=
  DependentMemory.controlled DependentCut.BFibre (fun p =>
    RecordMemory.retain ((C.rest p.1 p.2.1).tail p.2.2 b).leaf
      (fun t => (⟨p.2.1,b,p.1,p.2.2,t⟩:FullCodes C)))

theorem recorded_last_complete (b:Qubit) : (recordedLast C b).complete :=
  DependentMemory.controlled_complete _ _ (fun _ =>
    RecordMemory.retain_complete _ _ (tail_complete _))

def compiledRecordedOutput (ρ:Density I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) : CMatrix (Final×FullCodes C) (Final×FullCodes C) :=
  (recordedLast C b).output ((DependentMemory.slot (DependentCut.BMemory (D:=Memory C)) k).output
    ((DependentCut.link (toData C ρ) a).output ((DependentMemory.slot C.E h).output
      ((DependentCut.prefixChannel (toData C ρ)).output X))))

def recordedOutput (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    CMatrix (Final×FullCodes C) (Final×FullCodes C) :=
  ∑ p:DynamicTree.Codes (s:=.before) (I:=I) C a b,
    PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullCodes C)*
      DynamicTree.codeOutput (s:=.before) (I:=I) C a b p h k X*
        (PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullCodes C)).conjTranspose

theorem recorded_return (ρ:Density I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) : compiledRecordedOutput C ρ a b h k X=recordedOutput C a b h k X := by
  classical
  simp only [compiledRecordedOutput,DependentCut.prefixChannel,DependentMemory.retain_output,
    PublicRecord.output_sum,DependentMemory.slot_embed,DependentCut.link,
    DependentMemory.controlled_embed,DependentCut.middle_output,recordedLast,
    RecordMemory.retain_output,toData,Fintype.sum_sigma]
  simp only [recordedOutput,DynamicTree.Codes,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single a]
  · simp only [middle_live,DynamicTree.codeOutput]
  · intro c _ hc
    simp only [middle,if_neg hc,zero_output,output_zero,
      Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]
  · simp

theorem recorded_erasure (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    (PublicRecord.erase (O:=Final) (A:=FullCodes C)).output (recordedOutput C a b h k X)=
      C.evaluate a b h k X := by
  classical
  rw [recordedOutput,PublicRecord.output_sum]
  simp only [PublicRecord.erase_tagged]
  exact DynamicTree.code_forget (s:=.before) (I:=I) C a b h k X

end SixBirdsQGGR.Operational.DynamicCut
