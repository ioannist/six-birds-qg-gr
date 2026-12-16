import SixBirdsQGGR.Process.WitnessMeasurement
import SixBirdsQGGR.Process.FeedbackOrders
import SixBirdsQGGR.Operational.HistoryOutputReturn

/-! Primitive closed two-slot quantum combs in the original FO+LL branch.
Source, complete channels and actual subsystem coordinates are chosen before
the tested operations. The two slots are used once; no external outcome wire
feeds a channel. Internal quantum/classical memory belongs to E and D.
No process, order equation, cone membership or desired return is a data field.
This module interprets primitive sequential combs; the full original protocol
and probability-selector return is assembled separately. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation

structure Data (P₀ P₁ P₂ P₃ F E D : Type)
    [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
    [Fintype E] [Fintype D]
    [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
    [DecidableEq F] [DecidableEq E] [DecidableEq D] where
  initial : Density P₀
  between : History P₁ P₂
  between_complete : between.complete
  closing : History P₃ F
  closing_complete : closing.complete
  firstIn : UnitaryPorts.Frame P₀ (Qubit×E)
  firstOut : UnitaryPorts.Frame P₁ (Qubit×E)
  secondIn : UnitaryPorts.Frame P₂ (Qubit×D)
  secondOut : UnitaryPorts.Frame P₃ (Qubit×D)
  finalCoordinates : UnitaryPorts.Frame F Final

variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]

def context (C:Data P₀ P₁ P₂ P₃ F E D) : UnitaryPorts.Context P₀ P₁ P₂ P₃ F E D where
  aIn := C.firstIn
  aOut := C.firstOut
  bIn := C.secondIn
  bOut := C.secondOut
  finalPort := C.finalCoordinates
  source := C.initial
  link := C.between
  link_complete := C.between_complete
  last := C.closing
  last_complete := C.closing_complete

def ofContext (C:UnitaryPorts.Context P₀ P₁ P₂ P₃ F E D) : Data P₀ P₁ P₂ P₃ F E D where
  initial := C.source
  between := C.link
  between_complete := C.link_complete
  closing := C.last
  closing_complete := C.last_complete
  firstIn := C.aIn
  firstOut := C.aOut
  secondIn := C.bIn
  secondOut := C.bOut
  finalCoordinates := C.finalPort

theorem context_ofContext (C:UnitaryPorts.Context P₀ P₁ P₂ P₃ F E D) :
    context (ofContext C)=C := rfl

theorem ofContext_context (C:Data P₀ P₁ P₂ P₃ F E D) : ofContext (context C)=C := rfl

variable (C:Data P₀ P₁ P₂ P₃ F E D)

/-- Independent chronology in physical coordinates, before compilation. -/
def chronology (first second:History Qubit Qubit) (X:CMatrix P₀ P₀) : CMatrix F F :=
  C.closing.output ((UnitaryPorts.physicalLift C.secondIn C.secondOut second).output
    (C.between.output ((UnitaryPorts.physicalLift C.firstIn C.firstOut first).output X)))

def native (reverse:Bool) (a b:History Qubit Qubit) : CMatrix F F :=
  if reverse then chronology C b a C.initial.matrix else chronology C a b C.initial.matrix

def output (reverse:Bool) (a b:History Qubit Qubit) : CMatrix Final Final :=
  C.finalCoordinates.action (native C reverse a b)

def matrix (reverse:Bool) : CMatrix Wire Wire :=
  if reverse then Comb.exchange (UnitaryPorts.matrix (context C))
    else UnitaryPorts.matrix (context C)

theorem chronology_context (a b:History Qubit Qubit) :
    chronology C a b C.initial.matrix=UnitaryPorts.physicalOutput (context C)
      (UnitaryPorts.physicalLift C.firstIn C.firstOut a)
      (UnitaryPorts.physicalLift C.secondIn C.secondOut b) := rfl

theorem chronology_pairing (a b:History Qubit Qubit) (G:CMatrix Final Final) :
    Matrix.trace (G*C.finalCoordinates.action (chronology C a b C.initial.matrix))=
      bornFinal a.signature.val b.signature.val G (UnitaryPorts.matrix (context C)) := by
  have he := UnitaryPorts.action_pairing C.finalCoordinates
    (C.finalCoordinates.symm.action G) (chronology C a b C.initial.matrix)
  rw [UnitaryPorts.inverse_action] at he
  rw [he,chronology_context]
  have hp := UnitaryPorts.physical_born_return (context C) a b (C.finalCoordinates.symm.action G)
  simpa only [context,UnitaryPorts.inverse_action] using hp

theorem matrix_positive (reverse:Bool) : (matrix C reverse).PosSemidef := by
  cases reverse
  · exact UnitaryPorts.matrix_positive (context C)
  · exact Comb.exchange_positive _ (UnitaryPorts.matrix_positive (context C))

theorem matrix_order (reverse:Bool) : OrderedAB (matrix C reverse) ∨ OrderedBA (matrix C reverse) := by
  cases reverse
  · exact Or.inl (UnitaryPorts.matrix_ordered (context C))
  · exact Or.inr (Comb.exchange_order _ (UnitaryPorts.matrix_ordered (context C)))

theorem matrix_trace (reverse:Bool) : Matrix.trace (matrix C reverse)=4 := by
  cases reverse
  · exact UnitaryPorts.matrix_trace (context C)
  · exact (Comb.exchange_trace _).trans (UnitaryPorts.matrix_trace (context C))

theorem matrix_cone (reverse:Bool) : CausalCone (matrix C reverse) := by
  cases reverse
  · exact UnitaryPorts.matrix_cone (context C)
  · exact ⟨0,matrix C true,Matrix.PosSemidef.zero,Comb.ordered_zero.1,
      matrix_positive C true,Comb.exchange_order _ (UnitaryPorts.matrix_ordered (context C)),by simp⟩

/-- One process for all selected CP maps and every complex final readout. -/
theorem native_pairing (reverse:Bool) (a b:History Qubit Qubit) (G:CMatrix Final Final) :
    Matrix.trace (G*output C reverse a b)=bornFinal a.signature.val b.signature.val G (matrix C reverse) := by
  cases reverse
  · exact chronology_pairing C a b G
  · simpa only [output,native,matrix,if_true,Feedback.born_exchange] using chronology_pairing C b a G

/-- Equality of every final matrix entry, before selection or normalization. -/
theorem full_output_return (reverse:Bool) (a b:History Qubit Qubit) :
    output C reverse a b=Operational.History.Output.processOutput a.signature.val b.signature.val
      (matrix C reverse) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro G
  rw [native_pairing,← Operational.History.Output.process_output_pairing]

theorem future_return {O:Type} [Fintype O] [DecidableEq O]
    (g:History Final O) (reverse:Bool) (a b:History Qubit Qubit) :
    g.output (output C reverse a b)=g.output
      (Operational.History.Output.processOutput a.signature.val b.signature.val (matrix C reverse)) := by
  rw [full_output_return]

theorem native_positive (reverse:Bool) (a b:History Qubit Qubit) : (native C reverse a b).PosSemidef := by
  cases reverse <;> dsimp [native,chronology] <;>
    exact krausMap_positive _ _ (krausMap_positive _ _
      (krausMap_positive _ _ (krausMap_positive _ _ C.initial.positive)))

end SixBirdsQGGR.Process.OriginalClosedComb
