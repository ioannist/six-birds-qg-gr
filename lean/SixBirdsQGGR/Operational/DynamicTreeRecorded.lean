import SixBirdsQGGR.Operational.DynamicCutRecorded

/-! Actual complete relabeling returns the full quantum×original-history
matrix. This includes every final public report, not merely the erased state. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
variable {I:Type} [Fintype I] [DecidableEq I]

abbrev FullPaths (T:Tree .before I) := (a:Qubit) × (b:Qubit) × Paths T a b
instance fullPathsFintype (T:Tree .before I) : Fintype (FullPaths T) :=
  inferInstanceAs (Fintype ((a:Qubit) × (b:Qubit) × Paths T a b))
instance fullPathsDecidableEq (T:Tree .before I) : DecidableEq (FullPaths T) := Classical.decEq _

def fullEquiv (T:Tree .before I) : DynamicCut.FullCodes (extract T) ≃ FullPaths T :=
  Equiv.sigmaCongrRight (fun a => Equiv.sigmaCongrRight (fun b => codeEquiv T a b))

def relabel (T:Tree .before I) :
    History (Final×DynamicCut.FullCodes (extract T)) (Final×FullPaths T) :=
  PublicRecord.controlled (fun p => PublicRecord.tagged (fullEquiv T p))

theorem relabel_complete (T:Tree .before I) : (relabel T).complete :=
  PublicRecord.controlled_complete _ (fun _ => PublicRecord.tagged_complete _)

def recordedOutput (T:Tree .before I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) : CMatrix (Final×FullPaths T) (Final×FullPaths T) :=
  ∑ p:Paths T a b,PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullPaths T)*
    pathOutput T a b p h k X*(PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullPaths T)).conjTranspose

theorem recorded_return (T:Tree .before I) (ρ:Density I) (a b:Qubit)
    (h k:History Qubit Qubit) (X:CMatrix I I) :
    (relabel T).output (DynamicCut.compiledRecordedOutput (extract T) ρ a b h k X)=
      recordedOutput T a b h k X := by
  rw [DynamicCut.recorded_return]
  simp only [DynamicCut.recordedOutput,PublicRecord.output_sum,relabel,
    PublicRecord.controlled_tagged,PublicRecord.tagged_output]
  have he := path_readout_return T a b h k X (fun p Y =>
    PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullPaths T)*Y*
      (PublicRecord.tag (O:=Final) (⟨a,b,p⟩:FullPaths T)).conjTranspose)
  simpa only [fullEquiv,Equiv.sigmaCongrRight,Equiv.coe_fn_mk,recordedOutput] using he

theorem recorded_erasure (T:Tree .before I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) :
    (PublicRecord.erase (O:=Final) (A:=FullPaths T)).output (recordedOutput T a b h k X)=
      evaluate T a b h k X := by
  simp only [recordedOutput,PublicRecord.output_sum,PublicRecord.erase_tagged,path_forget]

theorem future_return {O:Type} [Fintype O] [DecidableEq O]
    (T:Tree .before I) (g:History (Final×FullPaths T) O) (ρ:Density I) (a b:Qubit)
    (h k:History Qubit Qubit) (X:CMatrix I I) :
    g.output ((relabel T).output (DynamicCut.compiledRecordedOutput (extract T) ρ a b h k X))=
      g.output (recordedOutput T a b h k X) := by rw [recorded_return]

end SixBirdsQGGR.Operational.DynamicTree
