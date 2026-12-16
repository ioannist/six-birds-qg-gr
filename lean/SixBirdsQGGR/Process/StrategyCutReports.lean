import SixBirdsQGGR.Process.StrategyCutReturn

/-! Complete public controller histories remain actual final output records.
The full retained density return precedes erasure to the witness interface.
No label is normalized away, including zero-mass paths. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut
open LocalOperation
variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]
  [DecidableEq I] [DecidableEq E] [DecidableEq D] (N : Data I E D)

abbrev FullReport := (w : Middle N) × (b : Qubit) ×
  Operational.Controller.Reports (N.last w.1 w.2.1 w.2.2 b)
instance fullReportFintype : Fintype (FullReport N) := inferInstanceAs
  (Fintype ((w : Middle N) × (b : Qubit) × Operational.Controller.Reports (N.last w.1 w.2.1 w.2.2 b)))
instance fullReportDecidableEq : DecidableEq (FullReport N) := Classical.decEq _

def lastRecorded (b : Qubit) : History (BPort N) (Final×FullReport N) :=
  PublicRecord.controlled (fun w : Middle N => RecordMemory.retain
    (Operational.Controller.leaf (N.last w.1 w.2.1 w.2.2 b))
    (fun m => (⟨w,b,m⟩ : FullReport N)))

theorem last_recorded_complete (b : Qubit) : (lastRecorded N b).complete :=
  PublicRecord.controlled_complete _ (fun w => RecordMemory.retain_complete _ _
    (Operational.Controller.total_complete _))

def pathOutput (p : First N) (a : Qubit) (l : Operational.Controller.Reports (N.link p a))
    (b : Qubit) (m : Operational.Controller.Reports (N.last p a l b))
    (h k : History Qubit Qubit) (X : CMatrix I I) : CMatrix Final Final :=
  (Operational.Controller.leaf (N.last p a l b) m).output
    ((AssignedPorts.withMemory (E:=D) k).output (middleOutput N p a l h X))

def rawRecordedOutput (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    CMatrix (Final×FullReport N) (Final×FullReport N) :=
  ∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
    ∑ m : Operational.Controller.Reports (N.last p a l b),
      PublicRecord.tag (O:=Final) (⟨⟨p,a,l⟩,b,m⟩ : FullReport N)*pathOutput N p a l b m h k X*
        (PublicRecord.tag (O:=Final) (⟨⟨p,a,l⟩,b,m⟩ : FullReport N)).conjTranspose

def compiledRecordedOutput (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :=
  (lastRecorded N b).output ((slotB N k).output ((link N a).output
    ((slotA N h).output ((prefixChannel N).output X))))

theorem recorded_output_return (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    compiledRecordedOutput N a b h k X=rawRecordedOutput N a b h k X := by
  rw [compiledRecordedOutput,after_link_return]
  simp only [slotB,PublicRecord.output_sum,RecordMemory.lift_tagged,lastRecorded,
    PublicRecord.controlled_tagged,RecordMemory.retain_output]
  rfl

theorem recorded_output_erasure (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    (PublicRecord.erase (O:=Final) (A:=FullReport N)).output (rawRecordedOutput N a b h k X)=
      rawOutput N a b h k X := by
  simp only [rawRecordedOutput,PublicRecord.output_sum,PublicRecord.erase_tagged,pathOutput,
    Operational.Controller.report_forget,middleOutput,rawOutput]

theorem retained_effect_return (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I)
    (G : CMatrix (Final×FullReport N) (Final×FullReport N)) :
    Matrix.trace (G*compiledRecordedOutput N a b h k X)=
      Matrix.trace (G*rawRecordedOutput N a b h k X) := by
  rw [recorded_output_return]

theorem path_positive (p : First N) (a : Qubit) (l : Operational.Controller.Reports (N.link p a))
    (b : Qubit) (m : Operational.Controller.Reports (N.last p a l b))
    (h k : History Qubit Qubit) (X : CMatrix I I) (hX : X.PosSemidef) :
    (pathOutput N p a l b m h k X).PosSemidef :=
  krausMap_positive _ _ (krausMap_positive _ _ (krausMap_positive _ _
    (krausMap_positive _ _ (krausMap_positive _ _ hX))))

end SixBirdsQGGR.Process.StrategyCut
