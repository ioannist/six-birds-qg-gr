import SixBirdsQGGR.Process.EscapeResponseNative

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open Operational Operational.Experiments Operational.TrustedLab Operational.History.Output
open DescriptorDevice LocalOperation
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Evaluate actual guarded final calls, retaining their emitted mass. -/
def continueRuntime (s : Memory) (u : List (History Final Final)) : Raw :=
  match runFinal s u with
  | none => 0
  | some (q,t) => q • t.finalState.matrix

theorem continueRuntime_return (s : Memory) (hs : s.phase = .final) (u : List (History Final Final)) :
    continueRuntime s u = wordLinear u s.finalState.matrix := by
  rw [continueRuntime,runFinal_word s hs u]
  exact finalWord_return s u

/-- The actual chronological A/B calls followed by the actual guarded F calls.
No primitive probability or desired output-return field is used here. -/
def runABFull (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) : Raw :=
  match callA (prepare p true) I a with
  | none => 0
  | some (qa,s) => match callB s J b with
    | none => 0
    | some (qb,t) => (qa*qb) • continueRuntime t u

def runBAFull (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) : Raw :=
  match callB (prepare p false) J b with
  | none => 0
  | some (qb,s) => match callA s I a with
    | none => 0
    | some (qa,t) => (qb*qa) • continueRuntime t u

theorem runABFull_return (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) :
    runABFull p I J a b u = wordLinear u (runAB p I J a b) := by
  simp only [runABFull,AB_first_input,AB_second_input]
  rw [continueRuntime_return _ rfl,runAB_formula]
  exact ((wordLinear u).map_smul _ _).symm

theorem runBAFull_return (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) :
    runBAFull p I J a b u = wordLinear u (runBA p I J a b) := by
  simp only [runBAFull,BA_first_input,BA_second_input]
  rw [continueRuntime_return _ rfl,runBA_formula]
  exact ((wordLinear u).map_smul _ _).symm

def executeFull (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) : Raw :=
  orderWeight p true • runABFull p I J a b u + orderWeight p false • runBAFull p I J a b u

theorem executeFull_return (p : DescriptorDevice.Source) (I : DescriptorDevice.Instrument A) (J : DescriptorDevice.Instrument B)
    (a : A) (b : B) (u : List (History Final Final)) :
    executeFull p I J a b u = wordLinear u (execute p I J a b) := by
  rw [executeFull,runABFull_return,runBAFull_return,execute]
  simp only [map_add,map_smul]

theorem wordLinear_letters (u : List InstrumentBranchObservability.Letter) (X : Raw) :
    wordLinear (u.map letterHistory) X = ProtocolTransport.finalOutput X u := by
  induction u generalizing X with
  | nil => rfl
  | cons a u ih =>
    change wordLinear (u.map letterHistory) ((letterHistory a).output X) = _
    rw [ih]
    have he : (letterHistory a).output X = evolve (a.instrument.operator a.report) X := by
      rw [letterHistory,ofFamily_output,evolve_return]
    rw [he]
    rfl

/-- Every selected path uses its actual original final letters and reports.
The complete adaptive tree remains in the external native schedule. -/
def executeActualTree (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) : Raw :=
  executeFull (sourceOfPreparation p) (wordInstrument P) (wordInstrument Q) w v
    ((InstrumentBranchObservability.treeWord T l).map letterHistory)

theorem executeActualTree_return (p : Preparation) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    executeActualTree p P Q w v T l = executeTree p P Q w v T l := by
  rw [executeActualTree,executeFull_return,wordLinear_letters]
  exact ProtocolTransport.finalTree_word_output _ T l

theorem executeActual_every_native (e : Experiment) (w : LeftReports e) (v : RightReports e) (l : FinalReports e) :
    executeActualTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l = output e w v l := by
  rw [executeActualTree_return,execute_every_native]

theorem executeActual_probability (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (E : CMatrix Final Final) :
    (Matrix.trace (E * executeActualTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l)).re =
      probability e w v l E := by
  rw [executeActual_every_native]
  rfl

theorem executeActual_complete {F : Type*} [Fintype F] (e : Experiment)
    (E : F → CMatrix Final Final) (hE : ∑ f, E f = 1) :
    (∑ w : LeftReports e, ∑ v : RightReports e, ∑ l : FinalReports e, ∑ f,
      (Matrix.trace (E f * executeActualTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l)).re) = 1 := by
  simp_rw [executeActual_probability]
  exact probability_normalized e E hE

theorem executeActual_zero (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (hz : Experiments.mass e w v l = 0) :
    executeActualTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l = 0 := by
  rw [executeActual_every_native]
  exact zero_mass_output e w v l hz

/-- The original declared-letter compiler reconstructs every native schedule;
the actual guarded runtime then returns every original labelled outcome. -/
theorem declared_letters_actual_native (e : Experiment) (l : FinalReports e) :
    ProtocolTransport.finalTree
      (ProtocolTransport.closeLabs (ProtocolTransport.localWord
        (ProtocolTransport.fresh (ProtocolTransport.Source.ofPreparation e.preparation))
        (e.schedule.left.map ProtocolTransport.LocalLetter.left ++ e.schedule.right.map ProtocolTransport.LocalLetter.right)))
      e.schedule.final l = (⟨e,l⟩ : PublicState) ∧
    ∀ (w : LeftReports e) (v : RightReports e),
      executeActualTree e.preparation e.schedule.left e.schedule.right w v e.schedule.final l = output e w v l :=
  ⟨ProtocolTransport.every_native_from_declared_letters e l,fun w v => executeActual_every_native e w v l⟩

end SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
