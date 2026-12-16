import SixBirdsQGGR.Process.UnitaryFrames

/-! Actual physical sequential contexts in arbitrary unitary subsystem frames.
Primitive source and channels, selected local actions and final measurements
are interpreted before their canonical process representation is constructed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.UnitaryPorts
open LocalOperation

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]

structure Context (A₀ A₁ B₀ B₁ F E D : Type)
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
    [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
    [DecidableEq E] [DecidableEq D] where
  aIn : Frame A₀ (Qubit×E)
  aOut : Frame A₁ (Qubit×E)
  bIn : Frame B₀ (Qubit×D)
  bOut : Frame B₁ (Qubit×D)
  finalPort : Frame F Final
  source : Density A₀
  link : History A₁ B₀
  link_complete : link.complete
  last : History B₁ F
  last_complete : last.complete

def physicalLift {I O M PI PO : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq I] [DecidableEq O] [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (I×M)) (pout : Frame PO (O×M)) (h : History I O) : History PI PO :=
  transport (AssignedPorts.withMemory h) pin.symm pout.symm

theorem lift_return {I O M PI PO : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq I] [DecidableEq O] [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (I×M)) (pout : Frame PO (O×M)) (h : History I O) (X : CMatrix PI PI) :
    pout.action ((physicalLift pin pout h).output X)=
      (AssignedPorts.withMemory h).output (pin.action X) := by
  rw [physicalLift,transport_output,inverse_action]
  congr 1
  simp only [Frame.action,Frame.symm,Matrix.conjTranspose_conjTranspose]

theorem lift_complete {I O M PI PO : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq I] [DecidableEq O] [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (I×M)) (pout : Frame PO (O×M)) (h : History I O) (hh : h.complete) :
    (physicalLift pin pout h).complete :=
  transport_complete _ _ _ (AssignedPorts.memory_complete h hh)

theorem lift_signature_congr {I O M PI PO : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq I] [DecidableEq O] [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (I×M)) (pout : Frame PO (O×M)) (h k : History I O)
    (hk : h.signature=k.signature) :
    (physicalLift pin pout h).signature=(physicalLift pin pout k).signature :=
  transport_signature_congr _ _ _ _ (AssignedPorts.memory_signature_congr h k hk)

variable (C : Context A₀ A₁ B₀ B₁ F E D)

def canonical : AssignedPorts.Context (Qubit×E) (Qubit×E) (Qubit×D) (Qubit×D) Final E D where
  aIn := Equiv.refl _
  aOut := Equiv.refl _
  bIn := Equiv.refl _
  bOut := Equiv.refl _
  finalPort := Equiv.refl _
  source := density C.source C.aIn
  link := transport C.link C.aOut C.bIn
  link_complete := transport_complete _ _ _ C.link_complete
  last := transport C.last C.bOut C.finalPort
  last_complete := transport_complete _ _ _ C.last_complete

def matrix : CMatrix Wire Wire := ControllerNetwork.matrix (AssignedPorts.compiled (canonical C))

def physicalOutput (a : History A₀ A₁) (b : History B₀ B₁) : CMatrix F F :=
  C.last.output (b.output (C.link.output (a.output C.source.matrix)))

def canonicalOutput (a b : History Qubit Qubit) : CMatrix Final Final :=
  (transport C.last C.bOut C.finalPort).output ((AssignedPorts.withMemory (E:=D) b).output
    ((transport C.link C.aOut C.bIn).output
      ((AssignedPorts.withMemory (E:=E) a).output (density C.source C.aIn).matrix)))

theorem physical_output_return (a b : History Qubit Qubit) :
    C.finalPort.action (physicalOutput C (physicalLift C.aIn C.aOut a) (physicalLift C.bIn C.bOut b))=
      canonicalOutput C a b := by
  rw [physicalOutput,← transport_forward C.last C.bOut C.finalPort,lift_return,
    ← transport_forward C.link C.aOut C.bIn,lift_return]
  rfl

theorem reindex_refl_output {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (h : History I O) (X : CMatrix I I) :
    (AssignedPorts.changeBasis h (Equiv.refl I) (Equiv.refl O)).output X=h.output X := by
  simpa only [Equiv.refl_symm,Equiv.coe_refl,Matrix.submatrix_id_id] using
    AssignedPorts.change_basis_output h (Equiv.refl I) (Equiv.refl O) X

theorem canonical_output_return (a b : History Qubit Qubit) :
    canonicalOutput C a b=AssignedPorts.canonicalOutput (canonical C) a b := by
  unfold canonicalOutput AssignedPorts.canonicalOutput canonical
  simp only [reindex_refl_output,AssignedPorts.density,Equiv.refl_symm,
    Equiv.coe_refl,Matrix.submatrix_id_id]

theorem physical_born_return (a b : History Qubit Qubit) (G : CMatrix F F) :
    Matrix.trace (G*physicalOutput C (physicalLift C.aIn C.aOut a) (physicalLift C.bIn C.bOut b))=
      bornFinal a.signature.val b.signature.val (C.finalPort.action G) (matrix C) := by
  rw [← action_pairing C.finalPort,physical_output_return,canonical_output_return,
    AssignedPorts.canonical_born_return]
  rfl

theorem event_device_born_return (da : History Qubit Qubit → History A₀ A₁)
    (db : History Qubit Qubit → History B₀ B₁) (a b : History Qubit Qubit)
    (ha : (da a).output=(physicalLift C.aIn C.aOut a).output)
    (hb : (db b).output=(physicalLift C.bIn C.bOut b).output) (G : CMatrix F F) :
    Matrix.trace (G*physicalOutput C (da a) (db b))=
      bornFinal a.signature.val b.signature.val (C.finalPort.action G) (matrix C) := by
  unfold physicalOutput
  rw [ha,hb]
  exact physical_born_return C a b G

theorem matrix_positive : (matrix C).PosSemidef := AssignedPorts.compiled_positive _
theorem matrix_ordered : OrderedAB (matrix C) := AssignedPorts.compiled_ordered _
theorem matrix_trace : Matrix.trace (matrix C)=4 := AssignedPorts.compiled_trace _
theorem matrix_cone : CausalCone (matrix C) := AssignedPorts.compiled_cone _

end SixBirdsQGGR.Process.UnitaryPorts
