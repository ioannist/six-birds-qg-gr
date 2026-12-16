import SixBirdsQGGR.Process.DescriptorResponse
import SixBirdsQGGR.Operational.SamplerProtocolReturn

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open Operational Operational.Experiments Operational.TrustedLab Operational.History.Output
open DescriptorDevice

/-- The actual native source is fixed before either tested local setting. -/
def sourceOfPreparation (p : Preparation) : DescriptorDevice.Source :=
  ⟨p.target,p.normalized,p.control⟩

/-- The whole original local word is supplied once as its complete instrument.
Its public report type is exactly Outcomes P, with no common-arity premise. -/
def wordInstrument (P : List Symbol) : DescriptorDevice.Instrument (Outcomes P) where
  operation w := ⟨wordChoi P w,word_choi_positive P w⟩
  complete := word_total_tp P

theorem wordInstrument_labels (P : List Symbol) (w : Outcomes P) :
    ((wordInstrument P).operation w).val = wordChoi P w := rfl

/-- This evaluates the independently defined guarded A/B runtime transitions. -/
def executeWords (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) : Raw :=
  execute (sourceOfPreparation p) (wordInstrument P) (wordInstrument Q) w v

theorem executeWords_process (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    executeWords p P Q w v = processOutput (wordChoi P w) (wordChoi Q v) p.seed :=
  execute_return (sourceOfPreparation p) (wordInstrument P) (wordInstrument Q) w v

/-- One actual runtime family equals the one global dependent all-word sampler. -/
theorem executeWords_sampler (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    executeWords p P Q w v =
      (DependentReports.wordSampler p.target p.normalized p.control).output P Q w v := by
  rw [executeWords_process,DependentReports.wordSampler_output]
  rfl

theorem executeWords_native (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    executeWords p P Q w v = Operational.History.Output.word p.data p.target P Q w v := by
  rw [executeWords_sampler]
  exact DependentReports.wordSampler_native p P Q w v

def executeTree (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) : Raw :=
  treeLeaf T l (executeWords p P Q w v)

theorem execute_every_native (e : Experiment) (w : LeftReports e) (v : RightReports e) (l : FinalReports e) :
    executeTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l = output e w v l := by
  rw [executeTree,executeWords_native]
  rfl

theorem execute_native_probability (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (E : CMatrix Final Final) :
    (Matrix.trace (E * executeTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l)).re =
      probability e w v l E := by
  rw [execute_every_native]
  rfl

theorem execute_native_complete {F : Type*} [Fintype F] (e : Experiment)
    (E : F → CMatrix Final Final) (hE : ∑ f, E f = 1) :
    (∑ w : LeftReports e, ∑ v : RightReports e, ∑ l : FinalReports e, ∑ f,
      (Matrix.trace (E f * executeTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l)).re) = 1 := by
  simp_rw [execute_native_probability]
  exact probability_normalized e E hE

theorem execute_native_zero (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (hz : Experiments.mass e w v l = 0) :
    executeTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l = 0 := by
  rw [execute_every_native]
  exact zero_mass_output e w v l hz

theorem execute_declared_draft (d : ProtocolTransport.Draft) (w : Outcomes d.left) (v : Outcomes d.right) :
    executeWords d.preparation d.left d.right w v = ProtocolTransport.samplerOutput d w v :=
  executeWords_sampler d.preparation d.left d.right w v

theorem execute_declared_tree (d : ProtocolTransport.Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    executeTree d.preparation d.left d.right w v T l = ProtocolTransport.samplerTree d w v T l := by
  rw [executeTree,ProtocolTransport.samplerTree,execute_declared_draft]

/-- Order is sampled before local inputs; the weight may change only with a
new prepared source, not with local words or final choices. -/
theorem execute_order_marginal (p : Preparation) (ab : Bool) (P Q : List Symbol) :
    (∑ w : Outcomes P, ∑ v : Outcomes Q,
      (Matrix.trace (orderedOutput (sourceOfPreparation p) ab (wordInstrument P) (wordInstrument Q) w v)).re) =
      orderWeight (sourceOfPreparation p) ab :=
  actual_order_marginal (sourceOfPreparation p) ab (wordInstrument P) (wordInstrument Q)

theorem execute_once_A (s : Memory) (P : List Symbol) (w : Outcomes P) (q : ℝ) (t : Memory)
    (h : callA s (wordInstrument P) w = some (q,t)) (Q : List Symbol) (v : Outcomes Q) :
    callA t (wordInstrument Q) v = none := callA_once s _ w q t h _ v

theorem execute_once_B (s : Memory) (P : List Symbol) (w : Outcomes P) (q : ℝ) (t : Memory)
    (h : callB s (wordInstrument P) w = some (q,t)) (Q : List Symbol) (v : Outcomes Q) :
    callB t (wordInstrument Q) v = none := callB_once s _ w q t h _ v

/-- Actual final-letter compilation is retained independently of the finite
runtime memory; it preserves the original public output labels. -/
theorem execute_native_letters (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (u : List InstrumentBranchObservability.Letter) :
    ProtocolTransport.finalOutput
      (executeTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l) u =
      output (ProtocolTransport.finalWord ⟨e,l⟩ u).experiment
        (ProtocolTransport.finalLeftReport ⟨e,l⟩ u w)
        (ProtocolTransport.finalRightReport ⟨e,l⟩ u v)
        (ProtocolTransport.finalWord ⟨e,l⟩ u).report := by
  rw [execute_every_native]
  exact (ProtocolTransport.finalWord_native_output ⟨e,l⟩ u w v).symm

end SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
