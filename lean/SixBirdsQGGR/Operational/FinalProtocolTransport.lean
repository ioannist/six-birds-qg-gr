import SixBirdsQGGR.Operational.LocalWordCompiler

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.ProtocolTransport
open Process TrustedLab InstrumentTrees Experiments

/-- Physical state plus its actual retained protocol syntax. The quotient alone
forgets schedules; this labelled carrier deliberately retains both coordinates. -/
def labelled (x : PublicState) : Schedule × CMatrix Wire Wire := (x.schedule,x.raw)

/-- One actual final report letter extends the complete reported experiment;
the complete instrument and all its other reports remain in the schedule. -/
def finalStep (x : PublicState) (a : InstrumentBranchObservability.Letter) : PublicState :=
  x.advance (fun _ => InstrumentBranchObservability.wordTree [a]) (InstrumentBranchObservability.wordLeaf [a])

theorem finalStep_raw (x : PublicState) (a : InstrumentBranchObservability.Letter) :
    (finalStep x a).raw = a.instrument.branch a.report x.raw := by
  rw [finalStep,PublicState.advance_raw,← InstrumentBranchObservability.tree_word_return,InstrumentBranchObservability.word_tree_return]
  rfl

theorem finalStep_schedule (x : PublicState) (a : InstrumentBranchObservability.Letter) :
    (finalStep x a).schedule =
      {x.schedule with final := graft x.schedule.final (fun _ => InstrumentBranchObservability.wordTree [a])} := rfl

theorem finalStep_labelled_square (x : PublicState) (a : InstrumentBranchObservability.Letter) :
    labelled (finalStep x a) =
      ({x.schedule with final := graft x.schedule.final (fun _ => InstrumentBranchObservability.wordTree [a])},
       a.instrument.branch a.report x.raw) := by
  rw [labelled,finalStep_raw,finalStep_schedule]

def finalWord (x : PublicState) : List InstrumentBranchObservability.Letter → PublicState
  | [] => x
  | a::u => finalWord (finalStep x a) u

theorem finalWord_append (x : PublicState) (u v : List InstrumentBranchObservability.Letter) :
    finalWord x (u++v) = finalWord (finalWord x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (finalStep x a)

theorem finalWord_raw (x : PublicState) (u : List InstrumentBranchObservability.Letter) :
    (finalWord x u).raw = InstrumentBranchObservability.run x.raw u := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    change (finalWord (finalStep x a) u).raw = _
    rw [ih,finalStep_raw]
    rfl

theorem finalWord_labs (x : PublicState) (u : List InstrumentBranchObservability.Letter) :
    (finalWord x u).schedule.left = x.schedule.left ∧
      (finalWord x u).schedule.right = x.schedule.right := by
  induction u generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih => exact ih (finalStep x a)

theorem finalWord_current (x : PublicState) (u : List InstrumentBranchObservability.Letter) :
    (finalWord x u).current = dephase (InstrumentBranchObservability.run x.raw u) := by
  rw [PublicState.current,finalWord_raw]

theorem finalWord_physical (x : PublicState) (u : List InstrumentBranchObservability.Letter) :
    Physical.matrix (Physical.state (finalWord x u)) = InstrumentBranchObservability.run x.raw u := finalWord_raw x u

/-- Actual selected-output interpreter of every final letter, before matrix
representation. The chronological CP maps act on the full F output. -/
def finalOutput (Q : History.Output.Raw) : List InstrumentBranchObservability.Letter → History.Output.Raw
  | [] => Q
  | a::u => finalOutput (History.Output.evolve (a.instrument.operator a.report) Q) u

theorem finalOutput_append (Q : History.Output.Raw) (u v : List InstrumentBranchObservability.Letter) :
    finalOutput Q (u++v) = finalOutput (finalOutput Q u) v := by
  induction u generalizing Q with
  | nil => rfl
  | cons a u ih => exact ih _

theorem finalOutput_raw_square (M N : Choi) (W : CMatrix Wire Wire) (u : List InstrumentBranchObservability.Letter) :
    History.Output.processOutput M N (InstrumentBranchObservability.run W u) = finalOutput (History.Output.processOutput M N W) u := by
  induction u generalizing W with
  | nil => rfl
  | cons a u ih =>
    change History.Output.processOutput M N (InstrumentBranchObservability.run (a.instrument.branch a.report W) u) = _
    rw [ih]
    change finalOutput (History.Output.processOutput M N
      (FinalOperations.apply (a.instrument.operator a.report) W)) u = _
    rw [History.Output.process_output_update]
    rfl

theorem finalWord_output_square (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (w : LeftReports x.experiment) (v : RightReports x.experiment) :
    History.Output.processOutput (wordChoi x.schedule.left w) (wordChoi x.schedule.right v)
      (finalWord x u).raw =
        finalOutput (output x.experiment w v x.report) u := by
  rw [finalWord_raw,finalOutput_raw_square]
  exact congrArg (fun Q => finalOutput Q u) (output_return x.experiment w v x.report)

/-- Dependent public report transport across an unchanged local schedule. -/
theorem wordChoi_transport (P Q : List Symbol) (h : P=Q) (w : Outcomes P) :
    wordChoi Q (Equiv.cast (congrArg Outcomes h) w) = wordChoi P w := by
  cases h
  rfl

def finalLeftReport (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (w : LeftReports x.experiment) : LeftReports (finalWord x u).experiment :=
  Equiv.cast (congrArg Outcomes (finalWord_labs x u).1.symm) w

def finalRightReport (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (v : RightReports x.experiment) : RightReports (finalWord x u).experiment :=
  Equiv.cast (congrArg Outcomes (finalWord_labs x u).2.symm) v

theorem finalWord_native_output (x : PublicState) (u : List InstrumentBranchObservability.Letter)
    (w : LeftReports x.experiment) (v : RightReports x.experiment) :
    output (finalWord x u).experiment (finalLeftReport x u w) (finalRightReport x u v)
      (finalWord x u).report = finalOutput (output x.experiment w v x.report) u := by
  rw [← output_return (finalWord x u).experiment (finalLeftReport x u w)
    (finalRightReport x u v) (finalWord x u).report]
  have hl := wordChoi_transport x.schedule.left (finalWord x u).schedule.left
    (finalWord_labs x u).1.symm w
  have hr := wordChoi_transport x.schedule.right (finalWord x u).schedule.right
    (finalWord_labs x u).2.symm v
  change History.Output.processOutput
    (wordChoi (finalWord x u).schedule.left (Equiv.cast (congrArg Outcomes (finalWord_labs x u).1.symm) w))
    (wordChoi (finalWord x u).schedule.right (Equiv.cast (congrArg Outcomes (finalWord_labs x u).2.symm) v))
    (finalWord x u).raw = _
  rw [hl,hr]
  exact finalWord_output_square x u w v

def finalTree (x : PublicState) (T : Protocol) (l : Leaves T) : PublicState :=
  x.advance (fun _ => T) l

theorem finalTree_raw (x : PublicState) (T : Protocol) (l : Leaves T) :
    (finalTree x T l).raw = InstrumentTrees.branch T l x.raw := PublicState.advance_raw x (fun _ => T) l

theorem finalTree_schedule (x : PublicState) (T : Protocol) (l : Leaves T) :
    (finalTree x T l).schedule =
      {x.schedule with final := graft x.schedule.final (fun _ => T)} := rfl

/-- Extracting an actual adaptive tree path gives precisely the original final
letter word. The whole tree remains in the separate retained schedule. -/
theorem finalTree_word_raw (x : PublicState) (T : Protocol) (l : Leaves T) :
    (finalWord x (InstrumentBranchObservability.treeWord T l)).raw = (finalTree x T l).raw := by
  rw [finalWord_raw,InstrumentBranchObservability.tree_word_return,finalTree_raw]

theorem finalTree_word_output (Q : History.Output.Raw) (T : Protocol) (l : Leaves T) :
    finalOutput Q (InstrumentBranchObservability.treeWord T l) = History.Output.treeLeaf T l Q := by
  induction T generalizing Q with
  | stop =>
    change Q = History.Output.evolve (fun _ : Unit => (1 : CMatrix Final Final)) Q
    rw [History.Output.evolve_return]
    simp [krausMap]
  | step I next ih =>
    rcases l with ⟨o,l⟩
    change finalOutput (History.Output.evolve (I.operator o) Q) (InstrumentBranchObservability.treeWord (next o) l) = _
    rw [ih]
    simp only [History.Output.treeLeaf,History.Output.evolve_return,InstrumentTrees.operator,InstrumentTrees.Hidden]
    exact (kraus_comp (I.operator o) (operator (next o) l) Q).symm

theorem finalTree_output_square (x : PublicState) (T : Protocol) (l : Leaves T)
    (w : LeftReports x.experiment) (v : RightReports x.experiment) :
    output (finalTree x T l).experiment w v (finalTree x T l).report =
      History.Output.treeLeaf T l (output x.experiment w v x.report) := continue_output _ _ _ _ _ _

/-- Report-dependent composition uses the source graft bijection, with no
outcome deletion and with the entire continuation schedule retained. -/
theorem finalTree_graft_raw (x : PublicState) (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) :
    (finalTree x (graft T U) (graftLeaf T U l m)).raw =
      (finalTree (finalTree x T l) (U l) m).raw := by
  rw [finalTree_raw,finalTree_raw,finalTree_raw,branch_graft]

theorem finalTree_public_report_bijection (T : Protocol) (U : Leaves T → Protocol) :
    Function.Bijective (fun p : (l : Leaves T) × Leaves (U l) => graftLeaf T U p.1 p.2) :=
  (graftLeavesEquiv T U).bijective

end SixBirdsQGGR.Operational.ProtocolTransport
