import SixBirdsQGGR.Process.DependentCut

/-! Full chronological and original-label returns for the dependent-memory
experiment. Every matrix equation holds on arbitrary complex initial inputs
and arbitrary CP slot histories; no selected outcome is renormalized. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.DependentCut
open LocalOperation
variable {I R : Type} {S E : R → Type} {D : (r:R) → S r → Type}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [∀ r,Fintype (S r)] [∀ r,DecidableEq (S r)]
  [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]
  [∀ r s,Fintype (D r s)] [∀ r s,DecidableEq (D r s)]
  (N : Data I R S E D)

theorem middle_output (r:R) (a:Qubit) (X:CMatrix (AFibre (E:=E) r) (AFibre (E:=E) r)) :
    (middleChannel N r a).output X=
      ∑ s,DependentMemory.embed BFibre ⟨r,s⟩ ((N.middle r a s).output X) := by
  simp only [middleChannel,forget_output,compose_output,DependentMemory.tagged_output]

theorem output_return (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    compiledOutput N a b h k X=rawOutput N a b h k X := by
  simp only [compiledOutput,prefixChannel,DependentMemory.retain_output,
    PublicRecord.output_sum,DependentMemory.slot_embed,link,DependentMemory.controlled_embed,
    middle_output,last,rawOutput,branchOutput]

theorem context_output_return (a b:Qubit) (h k:History Qubit Qubit) :
    Feedback.output (context N) a b (DependentMemory.slot E h)
      (DependentMemory.slot BMemory k)=rawOutput N a b h k N.initial.matrix :=
  output_return N a b h k _

def recordedLast (a b:Qubit) : History (BPort (D:=D)) (Final×Report (S:=S)) :=
  DependentMemory.controlled BFibre (fun p => compose (PublicRecord.tagged p) (N.last p.1 p.2 a b))

theorem recorded_last_complete (a b:Qubit) : (recordedLast N a b).complete :=
  DependentMemory.controlled_complete _ _ (fun p =>
    compose_complete _ _ (PublicRecord.tagged_complete p) (N.last_complete p.1 p.2 a b))

def compiledRecordedOutput (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    CMatrix (Final×Report (S:=S)) (Final×Report (S:=S)) :=
  (recordedLast N a b).output ((DependentMemory.slot BMemory k).output ((link N a).output
    ((DependentMemory.slot E h).output ((prefixChannel N).output X))))

def recordedOutput (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    CMatrix (Final×Report (S:=S)) (Final×Report (S:=S)) :=
  ∑ r,∑ s,PublicRecord.tag (O:=Final) (⟨r,s⟩:Report (S:=S))*branchOutput N r s a b h k X*
    (PublicRecord.tag (O:=Final) (⟨r,s⟩:Report (S:=S))).conjTranspose

theorem recorded_return (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    compiledRecordedOutput N a b h k X=recordedOutput N a b h k X := by
  simp only [compiledRecordedOutput,prefixChannel,DependentMemory.retain_output,
    PublicRecord.output_sum,DependentMemory.slot_embed,link,DependentMemory.controlled_embed,
    middle_output,recordedLast,compose_output,PublicRecord.tagged_output,recordedOutput,branchOutput]

theorem recorded_erasure (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    (PublicRecord.erase (O:=Final) (A:=Report (S:=S))).output (recordedOutput N a b h k X)=
      rawOutput N a b h k X := by
  simp only [recordedOutput,PublicRecord.output_sum,PublicRecord.erase_tagged,rawOutput]

theorem effect_return (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I)
    (G:CMatrix Final Final) :
    Matrix.trace (G*compiledOutput N a b h k X)=Matrix.trace (G*rawOutput N a b h k X) := by
  rw [output_return]

theorem recorded_future_return {O:Type} [Fintype O] [DecidableEq O]
    (g:History (Final×Report (S:=S)) O) (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    g.output (compiledRecordedOutput N a b h k X)=g.output (recordedOutput N a b h k X) := by
  rw [recorded_return]

end SixBirdsQGGR.Process.DependentCut
