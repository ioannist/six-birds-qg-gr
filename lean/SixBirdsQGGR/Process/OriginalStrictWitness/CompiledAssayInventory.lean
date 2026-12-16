import SixBirdsQGGR.Process.OriginalStrictWitness.TerminalAvailability
import SixBirdsQGGR.Operational.AlphabetExtraction

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

/-- Existing declared-letter interpreter, retaining the entire actual tree
and the selected public report. Its correctness is proved by the source compiler. -/
def compiledContext (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit) : PublicState :=
 ProtocolTransport.finalTree
  (ProtocolTransport.closeLabs (ProtocolTransport.localWord
   (ProtocolTransport.fresh (ProtocolTransport.Source.ofPreparation (context n r).preparation))
   ((context n r).schedule.left.map ProtocolTransport.LocalLetter.left ++
    (context n r).schedule.right.map ProtocolTransport.LocalLetter.right)))
  (context n r).schedule.final (FinalTomography.leaf r.2.2 f)

theorem compiled_context_exact (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit) :
 compiledContext n r f=⟨context n r,FinalTomography.leaf r.2.2 f⟩ :=
 ProtocolTransport.every_native_from_declared_letters _ _

def compiledLeftReport (n:PositiveCarrier) (r:ProductFrame.Settings) (a f:Qubit) :
 LeftReports (compiledContext n r f).experiment :=
 Equiv.cast (congrArg (fun x:PublicState=>LeftReports x.experiment) (compiled_context_exact n r f).symm) (a,())

def compiledRightReport (n:PositiveCarrier) (r:ProductFrame.Settings) (b f:Qubit) :
 RightReports (compiledContext n r f).experiment :=
 Equiv.cast (congrArg (fun x:PublicState=>RightReports x.experiment) (compiled_context_exact n r f).symm) (b,())

private theorem mass_label_transport (x y:PublicState) (he:x=y)
 (w:LeftReports y.experiment) (v:RightReports y.experiment) :
 Operational.Experiments.mass x.experiment
  (Equiv.cast (congrArg (fun z:PublicState=>LeftReports z.experiment) he.symm) w)
  (Equiv.cast (congrArg (fun z:PublicState=>RightReports z.experiment) he.symm) v) x.report =
 Operational.Experiments.mass y.experiment w v y.report := by
 cases he
 rfl

theorem compiled_mass_return (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) :
 Operational.Experiments.mass (compiledContext n r f).experiment
  (compiledLeftReport n r a f) (compiledRightReport n r b f) (compiledContext n r f).report=
 contextMass n r a b f :=
 mass_label_transport _ _ (compiled_context_exact n r f) (a,()) (b,())

/-- Typed calls carry the actual preparation, local letters and final instrument
from the compiled experiment; the terminal readout takes its selected-output trace. -/
inductive ContextCall
 | prepare (p:Preparation)
 | left (s:TrustedLab.Symbol)
 | right (s:TrustedLab.Symbol)
 | jointFinal (r:LocalFrame.Setting) (tree:InstrumentTrees.Protocol)
 | readout

def actualCalls (x:PublicState) (finalSetting:LocalFrame.Setting) : List ContextCall :=
 [.prepare x.experiment.preparation] ++ x.schedule.left.map ContextCall.left ++
 x.schedule.right.map ContextCall.right ++ [.jointFinal finalSetting x.schedule.final,.readout]

def chargeCode : ContextCall→Option CalibratedWitness.Assay.Primitive
 | .prepare _ => some .prepare
 | .left (.tomography r) => some (.left r)
 | .right (.tomography r) => some (.right r)
 | .jointFinal r _ => some (.final r)
 | .readout => some .readout
 | _ => none

theorem compiled_call_payloads (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit) :
 actualCalls (compiledContext n r f) r.2.2 =
 [.prepare (source n.val),.left (.tomography r.1),.right (.tomography r.2.1),
  .jointFinal r.2.2 (FinalTomography.protocol r.2.2),.readout] := by
 rw [compiled_context_exact]
 rfl

theorem compiled_five_calls (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit) :
 (actualCalls (compiledContext n r f) r.2.2).length=5 := by rw [compiled_call_payloads];rfl

theorem every_compiled_call_charged (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit)
 (k:ContextCall) (hk:k∈actualCalls (compiledContext n r f) r.2.2) :
 ∃p:CalibratedWitness.Assay.Primitive,chargeCode k=some p := by
 rw [compiled_call_payloads] at hk
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
 rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem compiled_inventory_exact (n:PositiveCarrier) (r:ProductFrame.Settings) (f:Qubit) :
 (actualCalls (compiledContext n r f) r.2.2).filterMap chargeCode=CalibratedWitness.Assay.contextProgram r := by
 rw [compiled_call_payloads]
 rfl

theorem compiled_inventory_all_reports (n:PositiveCarrier) (r:ProductFrame.Settings) (f g:Qubit) :
 actualCalls (compiledContext n r f) r.2.2=actualCalls (compiledContext n r g) r.2.2 := by
 rw [compiled_call_payloads,compiled_call_payloads]

/-- The representative f=0 selects the identical complete call inventory,
not a success branch: all f have the same instrument payload and charges. -/
def compiledBatchCalls (n:PositiveCarrier) : List ContextCall :=
 [.prepare (source n.val)] ++ CalibratedWitness.Assay.contexts.flatMap
  (fun r=>actualCalls (compiledContext n r 0) r.2.2)

theorem compiled_batch_inventory (n:PositiveCarrier) :
 (compiledBatchCalls n).filterMap chargeCode=executedProgram := by
 simp only [compiledBatchCalls,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
  chargeCode,Option.toList_some,List.cons_append,List.nil_append,List.filterMap_flatMap]
 simp_rw [compiled_inventory_exact]
 rfl

theorem compiled_batch_no_unbilled_call (n:PositiveCarrier) (k:ContextCall)
 (hk:k∈compiledBatchCalls n) : ∃p:CalibratedWitness.Assay.Primitive,chargeCode k=some p := by
 simp only [compiledBatchCalls,List.mem_append,List.mem_singleton,List.mem_flatMap] at hk
 rcases hk with rfl|⟨r,_,hr⟩
 · exact ⟨_,rfl⟩
 · exact every_compiled_call_charged n r 0 k hr

theorem compiled_batch_cost (n:PositiveCarrier) :
 (compiledBatchCalls n).length=20481 := by
 rw [compiledBatchCalls,List.length_append,List.length_singleton,List.length_flatMap]
 simp only [compiled_five_calls,List.map_const',List.sum_replicate,CalibratedWitness.Assay.context_count]
 rfl

theorem candidate_cost_is_compiled_batch (n:PositiveCarrier) :
 Nominal.Join.Funded.candidate.cost (Nominal.Join.schedule n)=(compiledBatchCalls n).length := by
 rw [Nominal.Join.Funded.cost_return,compiled_batch_cost]

end SixBirdsQGGR.Process.OriginalStrictWitness
