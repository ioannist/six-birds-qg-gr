import SixBirdsQGGR.Process.AssignedCalibration

/-! A physical two-slot sequential context with explicit subsystem maps.
Its source and channels live on arbitrary physical carriers. Compilation
transports those data to the canonical quantum-memory wires; no process or
causal-order conclusion is assumed. Actual device outputs are evaluated first.
-/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]

structure Context (A₀ A₁ B₀ B₁ F E D : Type)
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F]
    [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] where
  aIn : A₀ ≃ Qubit×E
  aOut : A₁ ≃ Qubit×E
  bIn : B₀ ≃ Qubit×D
  bOut : B₁ ≃ Qubit×D
  finalPort : F ≃ Final
  source : Density A₀
  link : History A₁ B₀
  link_complete : link.complete
  last : History B₁ F
  last_complete : last.complete

variable (C : Context A₀ A₁ B₀ B₁ F E D)

def compiled : ControllerNetwork.Data E D where
  source := density C.source C.aIn
  link := .halt (changeBasis C.link C.aOut C.bIn) (change_basis_complete _ _ _ C.link_complete)
  last := .halt (changeBasis C.last C.bOut C.finalPort) (change_basis_complete _ _ _ C.last_complete)

def physicalOutput (a : History A₀ A₁) (b : History B₀ B₁) : CMatrix F F :=
  C.last.output (b.output (C.link.output (a.output C.source.matrix)))

def canonicalOutput (a b : History Qubit Qubit) : CMatrix Final Final :=
  (changeBasis C.last C.bOut C.finalPort).output
    ((withMemory (E:=D) b).output ((changeBasis C.link C.aOut C.bIn).output
      ((withMemory (E:=E) a).output (density C.source C.aIn).matrix)))

theorem change_basis_any_output {I O J P : Type} [Fintype I] [Fintype O] [Fintype J] [Fintype P]
    [DecidableEq I] [DecidableEq O] [DecidableEq J] [DecidableEq P]
    (h : History I O) (ei : I ≃ J) (eo : O ≃ P) (X : CMatrix I I) :
    (h.output X).submatrix eo.symm eo.symm=
      (changeBasis h ei eo).output (X.submatrix ei.symm ei.symm) :=
  (change_basis_output h ei eo X).symm

theorem physical_lift_return {I O E PI PO : Type}
    [Fintype I] [Fintype O] [Fintype E] [Fintype PI] [Fintype PO]
    [DecidableEq I] [DecidableEq O] [DecidableEq E] [DecidableEq PI] [DecidableEq PO]
    (pin : PI ≃ I×E) (pout : PO ≃ O×E) (h : History I O) (X : CMatrix PI PI) :
    ((physicalLift pin pout h).output X).submatrix pout.symm pout.symm=
      (withMemory (E:=E) h).output (X.submatrix pin.symm pin.symm) := by
  have h0 := change_basis_output (withMemory (E:=E) h) pin.symm pout.symm (X.submatrix pin.symm pin.symm)
  simp only [Equiv.symm_symm,basis_inverse] at h0
  rw [physicalLift,h0]
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

theorem physical_output_return (a b : History Qubit Qubit) :
    (physicalOutput C (physicalLift C.aIn C.aOut a) (physicalLift C.bIn C.bOut b)).submatrix
      C.finalPort.symm C.finalPort.symm=canonicalOutput C a b := by
  rw [physicalOutput,change_basis_any_output C.last C.bOut C.finalPort]
  rw [physical_lift_return C.bIn C.bOut b]
  rw [change_basis_any_output C.link C.aOut C.bIn]
  rw [physical_lift_return C.aIn C.aOut a]
  rfl

theorem actual_device_return (da : History Qubit Qubit → History A₀ A₁)
    (db : History Qubit Qubit → History B₀ B₁)
    (ha : LabLocalTrusted C.aIn C.aOut da) (hb : LabLocalTrusted C.bIn C.bOut db)
    (a b : History Qubit Qubit) :
    (physicalOutput C (da a) (db b)).submatrix C.finalPort.symm C.finalPort.symm=canonicalOutput C a b := by
  unfold physicalOutput
  rw [ha a,hb b]
  exact physical_output_return C a b

theorem compiled_positive : (ControllerNetwork.matrix (compiled C)).PosSemidef :=
  ControllerNetwork.positive _
theorem compiled_ordered : OrderedAB (ControllerNetwork.matrix (compiled C)) := ControllerNetwork.ordered _
theorem compiled_trace : Matrix.trace (ControllerNetwork.matrix (compiled C))=4 := ControllerNetwork.trace_four _
theorem compiled_cone : CausalCone (ControllerNetwork.matrix (compiled C)) := ControllerNetwork.cone _

end SixBirdsQGGR.Process.AssignedPorts
