import SixBirdsQGGR.Foundation.RecordFrames

/-! Construct source and report-dependent complete channels from actual finite
controller programs on both sides of each lab cut. Prefix reports and middle
reports survive the next external visit as explicit memory registers. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut
open LocalOperation

structure Data (I E D : Type) [Fintype I] [Fintype E] [Fintype D]
    [DecidableEq I] [DecidableEq E] [DecidableEq D] where
  initial : Density I
  prepare : Operational.Controller.Program I (Qubit×E)
  link : Operational.Controller.Reports prepare → Qubit → Operational.Controller.Program (Qubit×E) (Qubit×D)
  last : (p : Operational.Controller.Reports prepare) → (a : Qubit) → Operational.Controller.Reports (link p a) → Qubit →
    Operational.Controller.Program (Qubit×D) Final

variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]
  [DecidableEq I] [DecidableEq E] [DecidableEq D] (N : Data I E D)

abbrev First := Operational.Controller.Reports N.prepare
abbrev Middle := (p : First N) × (a : Qubit) × Operational.Controller.Reports (N.link p a)

instance middleFintype : Fintype (Middle N) := inferInstanceAs
  (Fintype ((p : First N) × (a : Qubit) × Operational.Controller.Reports (N.link p a)))
instance middleDecidableEq : DecidableEq (Middle N) := Classical.decEq _

abbrev APort := (Qubit×E)×First N
abbrev BPort := (Qubit×D)×Middle N

def prefixChannel : History I (APort N) := RecordMemory.retain (Operational.Controller.leaf N.prepare) id

theorem prefix_complete : (prefixChannel N).complete :=
  RecordMemory.retain_complete _ _ (Operational.Controller.total_complete N.prepare)

def source : Density (APort N) where
  matrix := (prefixChannel N).output N.initial.matrix
  positive := krausMap_positive _ _ N.initial.positive
  trace_one := (trace_krausMap _ (prefix_complete N) _).trans N.initial.trace_one

def middleChannel (p : First N) (a : Qubit) : History (Qubit×E) (BPort N) :=
  RecordMemory.retain (Operational.Controller.leaf (N.link p a)) (fun l => (⟨p,a,l⟩ : Middle N))

theorem middle_complete (p : First N) (a : Qubit) : (middleChannel N p a).complete :=
  RecordMemory.retain_complete _ _ (Operational.Controller.total_complete (N.link p a))

def link (a : Qubit) : History (APort N) (BPort N) :=
  PublicRecord.controlled (fun p => middleChannel N p a)

theorem link_complete (a : Qubit) : (link N a).complete :=
  PublicRecord.controlled_complete _ (fun p => middle_complete N p a)

def last (b : Qubit) : History (BPort N) Final :=
  PublicRecord.controlled (fun w : Middle N => Operational.Controller.total (N.last w.1 w.2.1 w.2.2 b))

theorem last_complete (b : Qubit) : (last N b).complete :=
  PublicRecord.controlled_complete _ (fun w => Operational.Controller.total_complete _)

def context : Feedback.Context (APort N) (APort N) (BPort N) (BPort N) Final
    (E×First N) (D×Middle N) where
  aIn := RecordMemory.recordFrame E (First N)
  aOut := RecordMemory.recordFrame E (First N)
  bIn := RecordMemory.recordFrame D (Middle N)
  bOut := RecordMemory.recordFrame D (Middle N)
  finalPort := UnitaryPorts.Frame.refl Final
  source := source N
  link := link N
  link_complete := link_complete N
  last := fun _ b => last N b
  last_complete := fun _ b => last_complete N b

def slotA (h : History Qubit Qubit) : History (APort N) (APort N) :=
  RecordMemory.lift (R:=First N) (AssignedPorts.withMemory (E:=E) h)
def slotB (h : History Qubit Qubit) : History (BPort N) (BPort N) :=
  RecordMemory.lift (R:=Middle N) (AssignedPorts.withMemory (E:=D) h)

theorem slot_a_trusted : UnitaryPorts.DeclaredTrusted (context N).aIn (context N).aOut (slotA N) :=
  RecordMemory.recorded_slot_trusted E (First N)
theorem slot_b_trusted : UnitaryPorts.DeclaredTrusted (context N).bIn (context N).bOut (slotB N) :=
  RecordMemory.recorded_slot_trusted D (Middle N)

/-- Independent chronology: no compiled context or desired process occurs here. -/
def rawOutput (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) : CMatrix Final Final :=
  ∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
    Operational.Controller.evaluate (N.last p a l b) ((AssignedPorts.withMemory (E:=D) k).output
      ((Operational.Controller.leaf (N.link p a) l).output ((AssignedPorts.withMemory (E:=E) h).output
        ((Operational.Controller.leaf N.prepare p).output X))))

end SixBirdsQGGR.Process.StrategyCut
