import SixBirdsQGGR.Process.EscapeRuntimeNative

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open Operational Operational.Experiments Operational.TrustedLab Operational.History.Output
open DescriptorDevice LocalOperation

/-- Full source-convention CP signature of the selected original final path. -/
def treeHistory (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) : History Final Final :=
  ofFamily (InstrumentTrees.operator T l)

/-- CP signature equality returns each entire complex FinalOperations block. -/
theorem final_apply_signature (h k : History Final Final) (he : h.signature = k.signature) (W : CMatrix Wire Wire) :
    FinalOperations.apply h.operator W = FinalOperations.apply k.operator W := by
  ext i j
  exact congrArg (fun X : CMatrix Final Final => X (finalIndex i) (finalIndex j))
    ((signature_eq_iff_output h k).mp he (FinalOperations.block W (labIndex i) (labIndex j)))

theorem treeHistory_apply (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) (W : CMatrix Wire Wire) :
    FinalOperations.apply (treeHistory T l).operator W = InstrumentTrees.branch T l W := by
  ext i j
  exact congrArg (fun X : CMatrix Final Final => X (finalIndex i) (finalIndex j))
    (ofFamily_output (InstrumentTrees.operator T l) (FinalOperations.block W (labIndex i) (labIndex j)))

theorem realized_tree_apply (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) (W : CMatrix Wire Wire) :
    FinalOperations.apply (realize (treeHistory T l).signature).operator W = InstrumentTrees.branch T l W := by
  exact (final_apply_signature (realize (treeHistory T l).signature) (treeHistory T l)
    (realize_signature _) W).trans (treeHistory_apply T l W)

/-- A finite source/CP-prefix state is constructed from each actual native
PublicState. Its full schedule remains an external original label. -/
def publicResponse (x : PublicState) : ResponseState :=
  ⟨sourceOfPreparation x.experiment.preparation,(treeHistory x.experiment.schedule.final x.report).signature⟩

theorem publicResponse_matrix (x : PublicState) : responseMatrix (publicResponse x) = x.raw := by
  change FinalOperations.apply (realize (treeHistory x.experiment.schedule.final x.report).signature).operator
    x.experiment.preparation.seed = x.raw
  rw [realized_tree_apply]
  rfl

def labelledResponse (x : PublicState) : Schedule × CMatrix Wire Wire :=
  (x.schedule,responseMatrix (publicResponse x))

theorem labelledResponse_return (x : PublicState) : labelledResponse x = (x.schedule,x.raw) := by
  rw [labelledResponse,publicResponse_matrix]

theorem publicResponse_output (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    responseOutput (publicResponse x) (wordInstrument P) (wordInstrument Q) w v =
      ProtocolTransport.retunedSamplerOutput x P Q w v := by
  rw [response_output_return,publicResponse_matrix]
  exact (ProtocolTransport.retunedSamplerOutput_return x P Q w v).symm

def responseObservation (q : ResponseState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : ℝ :=
  (Matrix.trace (LocalFrame.finalEffect r o * responseOutput q (wordInstrument P) (wordInstrument Q) w v)).re

theorem publicResponse_observe (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) :
    responseObservation (publicResponse x) P Q w v r o = Physical.observe x P Q w v r o := by
  rw [responseObservation,publicResponse_output]
  exact ProtocolTransport.retunedObservation_native x P Q w v r o

/-- A real physical final CP update of the finite prefix descriptor has the
same represented matrix as the exact original adaptive tree update. -/
theorem response_tree_matrix (q : ResponseState) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    responseMatrix (updateResponse q (treeHistory T l)) = InstrumentTrees.branch T l (responseMatrix q) := by
  rw [response_representation_update,treeHistory_apply]

theorem response_tree_output (x : PublicState) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    responseOutput (updateResponse (publicResponse x) (treeHistory T l)) (wordInstrument P) (wordInstrument Q) w v =
      ProtocolTransport.retunedSamplerOutput (ProtocolTransport.finalTree x T l) P Q w v := by
  rw [response_output_return,response_tree_matrix,publicResponse_matrix]
  rw [← ProtocolTransport.finalTree_raw x T l]
  exact (ProtocolTransport.retunedSamplerOutput_return (ProtocolTransport.finalTree x T l) P Q w v).symm

def letterHistory (a : InstrumentBranchObservability.Letter) : History Final Final :=
  ofFamily (a.instrument.operator a.report)

theorem response_letter_matrix (q : ResponseState) (a : InstrumentBranchObservability.Letter) :
    responseMatrix (updateResponse q (letterHistory a)) = a.instrument.branch a.report (responseMatrix q) := by
  rw [response_representation_update]
  ext i j
  exact congrArg (fun X : CMatrix Final Final => X (finalIndex i) (finalIndex j))
    (ofFamily_output (a.instrument.operator a.report)
      (FinalOperations.block (responseMatrix q) (labIndex i) (labIndex j)))

def responseLetters (q : ResponseState) (u : List InstrumentBranchObservability.Letter) : ResponseState :=
  responseWord q (u.map letterHistory)

theorem responseLetters_matrix (q : ResponseState) (u : List InstrumentBranchObservability.Letter) :
    responseMatrix (responseLetters q u) = InstrumentBranchObservability.run (responseMatrix q) u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change responseMatrix (responseLetters (updateResponse q (letterHistory a)) u) = _
    rw [ih,response_letter_matrix]
    rfl

theorem responseLetters_output (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    responseOutput (responseLetters (publicResponse x) u) (wordInstrument P) (wordInstrument Q) w v =
      ProtocolTransport.retunedSamplerOutput (ProtocolTransport.finalWord x u) P Q w v := by
  rw [response_output_return,responseLetters_matrix,publicResponse_matrix]
  rw [← ProtocolTransport.finalWord_raw x u]
  exact (ProtocolTransport.retunedSamplerOutput_return (ProtocolTransport.finalWord x u) P Q w v).symm

theorem responseLetters_observe (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    responseObservation (responseLetters (publicResponse x) u) P Q w v r o =
      Physical.observe (ProtocolTransport.finalWord x u) P Q w v r o := by
  rw [responseObservation,responseLetters_output]
  exact ProtocolTransport.retunedObservation_native (ProtocolTransport.finalWord x u) P Q w v r o

theorem response_tree_observe (x : PublicState) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    responseObservation (updateResponse (publicResponse x) (treeHistory T l)) P Q w v r o =
      Physical.observe (ProtocolTransport.finalTree x T l) P Q w v r o := by
  rw [responseObservation,response_tree_output]
  exact ProtocolTransport.retunedObservation_native (ProtocolTransport.finalTree x T l) P Q w v r o

theorem runtime_single_use_and_response (s : Memory) (hs : s.phase = .final) (g : History Final Final)
    (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) :
    callA (conditionFinal s g) (wordInstrument P) w = none ∧
    callB (conditionFinal s g) (wordInstrument Q) v = none ∧
    responseObservation (publicResponse x) P Q w v r o = Physical.observe x P Q w v r o := by
  exact ⟨(final_forbids_labs s hs g (wordInstrument P) (wordInstrument Q) w v).1,(final_forbids_labs s hs g (wordInstrument P) (wordInstrument Q) w v).2,
    publicResponse_observe x P Q w v r o⟩


theorem fresh_publicResponse (p : Preparation) :
    publicResponse (Physical.initialPublic p) = freshResponse (sourceOfPreparation p) := rfl

theorem preparation_response_reset (q : ResponseState) (p : Preparation) :
    resetResponse q (sourceOfPreparation p) = publicResponse (Physical.initialPublic p) :=
  (fresh_publicResponse p).symm

theorem preparation_response_reset_twice (q : ResponseState) (p r : Preparation) :
    resetResponse (resetResponse q (sourceOfPreparation p)) (sourceOfPreparation r) =
      publicResponse (Physical.initialPublic r) := by
  rw [resetResponse_composition]
  exact preparation_response_reset q r

end SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
