import SixBirdsQGGR.Process.StrategyCut

/-! Full chronological cut/plug return on arbitrary complex initial matrices
and arbitrary CP slot histories. Internal control reports remain memory across
the external visits, and are summed incoherently only at explicit forgetting. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut
open LocalOperation
variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]
  [DecidableEq I] [DecidableEq E] [DecidableEq D] (N : Data I E D)

def compiledOutput (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) : CMatrix Final Final :=
  (last N b).output ((slotB N k).output ((link N a).output
    ((slotA N h).output ((prefixChannel N).output X))))

def middleOutput (p : First N) (a : Qubit) (l : Operational.Controller.Reports (N.link p a))
    (h : History Qubit Qubit) (X : CMatrix I I) : CMatrix (Qubit×D) (Qubit×D) :=
  (Operational.Controller.leaf (N.link p a) l).output ((AssignedPorts.withMemory (E:=E) h).output
    ((Operational.Controller.leaf N.prepare p).output X))

theorem after_link_return (a : Qubit) (h : History Qubit Qubit) (X : CMatrix I I) :
    (link N a).output ((slotA N h).output ((prefixChannel N).output X))=
      ∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
        PublicRecord.tag (O:=Qubit×D) (⟨p,a,l⟩ : Middle N)*middleOutput N p a l h X*
          (PublicRecord.tag (O:=Qubit×D) (⟨p,a,l⟩ : Middle N)).conjTranspose := by
  simp only [prefixChannel,RecordMemory.retain_output,slotA,PublicRecord.output_sum,
    RecordMemory.lift_tagged,link,PublicRecord.controlled_tagged,middleChannel,
    RecordMemory.retain_output,middleOutput,id_eq]

theorem output_return (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    compiledOutput N a b h k X=rawOutput N a b h k X := by
  rw [compiledOutput,after_link_return]
  simp only [slotB,PublicRecord.output_sum,RecordMemory.lift_tagged,last,
    PublicRecord.controlled_tagged,Operational.Controller.output_return]
  rfl

theorem context_output_return (a b : Qubit) (h k : History Qubit Qubit) :
    Feedback.output (context N) a b (slotA N h) (slotB N k)=
      rawOutput N a b h k N.initial.matrix := output_return N a b h k _

theorem arbitrary_effect_return (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) (G : CMatrix Final Final) :
    Matrix.trace (G*compiledOutput N a b h k X)=Matrix.trace (G*rawOutput N a b h k X) := by
  rw [output_return]

theorem slot_words_return (a b : Qubit) (h k : History Qubit Qubit)
    (gs hs : List (History Qubit Qubit)) (X : CMatrix I I) :
    compiledOutput N a b (postWord gs h) (postWord hs k) X=
      rawOutput N a b (postWord gs h) (postWord hs k) X := output_return N a b _ _ X

theorem output_positive (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) (hX : X.PosSemidef) : (rawOutput N a b h k X).PosSemidef := by
  rw [← output_return]
  exact krausMap_positive _ _ (krausMap_positive _ _ (krausMap_positive _ _
    (krausMap_positive _ _ (krausMap_positive _ _ hX))))

end SixBirdsQGGR.Process.StrategyCut
