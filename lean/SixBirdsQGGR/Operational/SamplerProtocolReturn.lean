import SixBirdsQGGR.Operational.AlphabetExtraction
import SixBirdsQGGR.Process.DependentCausalReports

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.ProtocolTransport
open Process TrustedLab InstrumentTrees Experiments
open CausalCompletion.DependentReports

/-- This is the independently constructed causal device family's output,
indexed by the actual complete word instruments and their original reports. -/
def samplerOutput (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right) : History.Output.Raw :=
  (wordSampler d.preparation.target d.preparation.normalized d.preparation.control).output
    d.left d.right w v

theorem samplerOutput_native (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right) :
    samplerOutput d w v = output d.experiment w v () := by
  rw [samplerOutput,wordSampler_output]
  exact (seal_output d w v).symm

/-- Actual selected final-letter interpreter applied to the one pre-F state. -/
def samplerWord (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (u : List InstrumentBranchObservability.Letter) : History.Output.Raw :=
  finalOutput (samplerOutput d w v) u

theorem samplerWord_append (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (u t : List InstrumentBranchObservability.Letter) :
    samplerWord d w v (u++t) = finalOutput (samplerWord d w v u) t := finalOutput_append _ u t

theorem samplerWord_native (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (u : List InstrumentBranchObservability.Letter) :
    samplerWord d w v u = output (finalWord (closeLabs d) u).experiment
      (finalLeftReport (closeLabs d) u w) (finalRightReport (closeLabs d) u v) (finalWord (closeLabs d) u).report := by
  rw [samplerWord,samplerOutput_native]
  exact (finalWord_native_output (closeLabs d) u w v).symm

def samplerTree (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (T : Protocol) (l : Leaves T) : History.Output.Raw :=
  History.Output.treeLeaf T l (samplerOutput d w v)

theorem samplerTree_native (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (T : Protocol) (l : Leaves T) :
    samplerTree d w v T l = output (finalTree (closeLabs d) T l).experiment w v (finalTree (closeLabs d) T l).report := by
  rw [samplerTree,samplerOutput_native]
  exact (finalTree_output_square (closeLabs d) T l w v).symm

theorem samplerTree_letter_path (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (T : Protocol) (l : Leaves T) :
    samplerWord d w v (InstrumentBranchObservability.treeWord T l) = samplerTree d w v T l :=
  finalTree_word_output _ T l

theorem samplerTree_graft (d : Draft) (w : Outcomes d.left) (v : Outcomes d.right)
    (T : Protocol) (U : Leaves T → Protocol) (l : Leaves T) (m : Leaves (U l)) :
    samplerTree d w v (graft T U) (graftLeaf T U l m) =
      History.Output.treeLeaf (U l) m (samplerTree d w v T l) :=
  History.Output.tree_leaf_graft T U l m _

/-- All existing native experiments, including arbitrary varying word/report
alphabets and every selected adaptive final leaf, receive the same actual law. -/
theorem sampler_every_native_experiment (e : Experiment) (w : LeftReports e)
    (v : RightReports e) (l : FinalReports e) :
    samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l =
      output e w v l := by
  rw [samplerTree,samplerOutput,wordSampler_native]
  rfl

theorem sampler_native_future_word (e : Experiment) (w : LeftReports e)
    (v : RightReports e) (l : FinalReports e) (u : List InstrumentBranchObservability.Letter) :
    finalOutput (samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l) u =
      output (finalWord ⟨e,l⟩ u).experiment (finalLeftReport ⟨e,l⟩ u w)
        (finalRightReport ⟨e,l⟩ u v) (finalWord ⟨e,l⟩ u).report := by
  rw [sampler_every_native_experiment]
  exact (finalWord_native_output ⟨e,l⟩ u w v).symm

theorem sampler_native_probability (e : Experiment) (w : LeftReports e)
    (v : RightReports e) (l : FinalReports e) (E : CMatrix Final Final) :
    (Matrix.trace (E * samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l)).re =
      probability e w v l E := by
  rw [sampler_every_native_experiment]
  rfl

theorem sampler_native_complete {F : Type*} [Fintype F] (e : Experiment)
    (E : F → CMatrix Final Final) (hE : ∑ f, E f = 1) :
    (∑ w : LeftReports e, ∑ v : RightReports e, ∑ l : FinalReports e, ∑ f,
      (Matrix.trace (E f * samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l)).re) = 1 := by
  simp_rw [sampler_native_probability]
  exact probability_normalized e E hE

theorem sampler_native_zero_report (e : Experiment) (w : LeftReports e)
    (v : RightReports e) (l : FinalReports e) (hz : Experiments.mass e w v l = 0) :
    samplerTree ⟨e.preparation,e.schedule.left,e.schedule.right⟩ w v e.schedule.final l = 0 := by
  rw [sampler_every_native_experiment]
  exact zero_mass_output e w v l hz

/-- A preparation letter supplies its actual new source parameters to the
same global word-device construction; it does not use an old process seed. -/
theorem fresh_sampler_parameters (s : Source) :
    wordSampler (fresh s).preparation.target (fresh s).preparation.normalized
      (fresh s).preparation.control = wordSampler s.target s.normalized s.control := by
  rw [fresh_control]
  rfl

/-- Abstract q-probe retuning is a fresh counterfactual tested experiment with
new local words and the SAME source plus full final-prefix/tree/report metadata.
It does not issue a second local operation on an already consumed runtime slot. -/
def retunedSamplerOutput (x : PublicState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) : History.Output.Raw :=
  samplerTree ⟨x.experiment.preparation,P,Q⟩ w v x.experiment.schedule.final x.report

theorem retunedSamplerOutput_return (x : PublicState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) :
    retunedSamplerOutput x P Q w v =
      History.Output.processOutput (wordChoi P w) (wordChoi Q v) x.raw := by
  exact (sampler_every_native_experiment (Physical.retune x.experiment P Q) w v x.report).trans
    (output_return (Physical.retune x.experiment P Q) w v x.report).symm

theorem retuned_native_schedule (x : PublicState) (P Q : List Symbol) :
    (Physical.retune x.experiment P Q).schedule = ⟨P,Q,x.experiment.schedule.final⟩ := rfl

def retunedObservation (x : PublicState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) : ℝ :=
  (Matrix.trace (LocalFrame.finalEffect r o * retunedSamplerOutput x P Q w v)).re

theorem retunedObservation_native (x : PublicState) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    retunedObservation x P Q w v r o = Physical.observe x P Q w v r o := by
  rw [retunedObservation,retunedSamplerOutput_return,Physical.observe_return,
    History.Output.process_output_pairing]

/-- P,Q remain universally quantified AFTER every abstract final update word.
This theorem imposes no frozen-local-setting restriction on future q probes. -/
theorem retunedObservation_after_word (x : PublicState)
    (u : List InstrumentBranchObservability.Letter) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    retunedObservation (finalWord x u) P Q w v r o =
      (bornFinal (wordChoi P w) (wordChoi Q v) (LocalFrame.finalEffect r o)
        (InstrumentBranchObservability.run x.raw u)).re := by
  rw [retunedObservation_native,Physical.observe_return,finalWord_raw]

theorem retunedObservation_after_tree (x : PublicState) (T : Protocol) (l : Leaves T)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    retunedObservation (finalTree x T l) P Q w v r o =
      (bornFinal (wordChoi P w) (wordChoi Q v) (LocalFrame.finalEffect r o)
        (InstrumentTrees.branch T l x.raw)).re := by
  rw [retunedObservation_native,Physical.observe_return,finalTree_raw]

theorem runtime_single_use_and_counterfactual_probe (x : PublicState) (a : LocalLetter)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    step (.final x) (.lab a) = none ∧
      retunedObservation x P Q w v r o = Physical.observe x P Q w v r o :=
  ⟨rfl,retunedObservation_native x P Q w v r o⟩

end SixBirdsQGGR.Operational.ProtocolTransport
