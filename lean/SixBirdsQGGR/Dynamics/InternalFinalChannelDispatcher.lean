import SixBirdsQGGR.Operational.L0.TotalDomain

/-! P3085 UNEXECUTED SOURCE. The actual generated native complete-channel
carrier has an internal stored finite program, terminal channel, phase, clock
and executed schedule. A fixed step dispatches the real native update; word,
matrix, full matrix-parent and separate contextual native-query returns are
proved. The two parent interpretations are not silently identified on all
continued states. No larger alphabet or full original D1 claim. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher
open Process Operational.History

universe ua ub uc va vb vc

/-- Only native generated-carrier membership and actual controller data are
stored; no validity, autonomy, output, parent or return law is a field. -/
structure State where
  point : ContinuationDomains.TotalCarrier
  program : List (KrausChannel Final)
  terminal : KrausChannel Final
  phase : ℕ
  elapsed : ℕ
  schedule : List (KrausChannel Final)

def matrix (s : State) : CMatrix Wire Wire := (ContinuationDomains.representTotal s.point).val

/-- Lookup is internal. After the finite program, the stored terminal channel
continues; it belongs to the SAME complete-final-channel alphabet. -/
def instruction (s : State) : KrausChannel Final := s.program.getD s.phase s.terminal

def step (s : State) : State :=
  ⟨ContinuationDomains.completeUpdate s.point (instruction s),s.program,s.terminal,
    s.phase+1,s.elapsed+1,s.schedule++[instruction s]⟩

noncomputable def run : ℕ → State → State
  | 0,s => s
  | n+1,s => step (run n s)

theorem run_zero (s : State) : run 0 s=s := rfl

theorem run_add (n k : ℕ) (s : State) : run (n+k) s=run k (run n s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

noncomputable def emitted : ℕ → State → List (KrausChannel Final)
  | 0,_ => []
  | n+1,s => emitted n s++[instruction (run n s)]

theorem run_program (n : ℕ) (s : State) : (run n s).program=s.program := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem run_terminal (n : ℕ) (s : State) : (run n s).terminal=s.terminal := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem run_phase (n : ℕ) (s : State) : (run n s).phase=s.phase+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (run n s).phase+1=s.phase+(n+1); omega

theorem run_elapsed (n : ℕ) (s : State) : (run n s).elapsed=s.elapsed+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (run n s).elapsed+1=s.elapsed+(n+1); omega

theorem run_schedule (n : ℕ) (s : State) : (run n s).schedule=s.schedule++emitted n s := by
  induction n with
  | zero => exact (List.append_nil s.schedule).symm
  | succ n ih =>
    change (run n s).schedule++[instruction (run n s)]=
      s.schedule++(emitted n s++[instruction (run n s)])
    rw [ih,List.append_assoc]

theorem instruction_run (n : ℕ) (s : State) :
    instruction (run n s)=s.program.getD (s.phase+n) s.terminal := by
  change (run n s).program.getD (run n s).phase (run n s).terminal=_
  rw [run_program,run_phase,run_terminal]

/-- Future channel selection is determined by retained controller data,
independently of the quantum process and any external time argument. -/
theorem emitted_controller_only (n : ℕ) (s t : State)
    (hp : s.program=t.program) (hf : s.terminal=t.terminal) (hq : s.phase=t.phase) :
    emitted n s=emitted n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change emitted n s++[instruction (run n s)]=emitted n t++[instruction (run n t)]
    rw [ih,instruction_run,instruction_run,hp,hf,hq]

theorem step_matrix (s : State) :
    matrix (step s)=FinalOperations.apply (instruction s).operator (matrix s) :=
  ContinuationDomains.complete_update_square s.point (instruction s)

/-- Actual process equality for the SAME internal dispatch and recorded word. -/
theorem run_matrix (n : ℕ) (s : State) :
    matrix (run n s)=Continuation.run (matrix s) (emitted n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change matrix (step (run n s))=
      Continuation.run (matrix s) (emitted n s++[instruction (run n s)])
    rw [step_matrix,Continuation.run_append]
    change FinalOperations.apply (instruction (run n s)).operator (matrix (run n s))=
      FinalOperations.apply (instruction (run n s)).operator (Continuation.run (matrix s) (emitted n s))
    exact congrArg (FinalOperations.apply (instruction (run n s)).operator) ih

/-- The point itself, not only a chosen matrix surrogate, is the actual
original native wordUpdate. Injectivity is the existing proved native bridge. -/
theorem run_native_point (n : ℕ) (s : State) :
    (run n s).point=ContinuationDomains.wordUpdate s.point (emitted n s) := by
  apply ContinuationDomains.represent_total_injective
  apply Subtype.ext
  exact (run_matrix n s).trans (ContinuationDomains.complete_word_square s.point (emitted n s)).symm

theorem run_reachable (n : ℕ) (s : State) : Continuation.Reachable (matrix (run n s)) :=
  ContinuationDomains.total_reachable (run n s).point

theorem run_valid (n : ℕ) (s : State) :
    ProjectorValid (matrix (run n s)) ∧ Matrix.trace (matrix (run n s))=4 ∧
      ProbabilityValid.{ua,ub,uc,va,vb,vc} (matrix (run n s)) := by
  have hr := run_reachable n s
  exact ⟨Continuation.reachable_projector_valid _ hr,
    (Continuation.reachable_projector_valid _ hr).2.1,
    Continuation.reachable_probability_valid _ hr⟩

noncomputable def blocks (u : List ℕ) (s : State) : State :=
  u.foldl (fun s n => run n s) s

theorem blocks_sum (u : List ℕ) (s : State) : blocks u s=run u.sum s := by
  induction u generalizing s with
  | nil => rfl
  | cons n u ih =>
    change blocks u (run n s)=run (n+u.sum) s
    rw [ih]
    exact (run_add n u.sum s).symm

theorem blocks_append (u v : List ℕ) (s : State) : blocks (u++v) s=blocks v (blocks u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons n u ih =>
    change blocks (u++v) (run n s)=blocks v (blocks u (run n s))
    exact ih (run n s)

def «initialize» (p : ContinuationDomains.TotalCarrier) (u : List (KrausChannel Final))
    (terminal : KrausChannel Final) (t : ℕ) : State := ⟨p,u,terminal,0,t,[]⟩

/-- Every actual reachable full matrix is covered by a native point through
the existing proved totalEquiv, not by declaring its matrix image as a target. -/
def fromMatrix (W : CMatrix Wire Wire) (hW : Continuation.Reachable W)
    (u : List (KrausChannel Final)) (terminal : KrausChannel Final) (t : ℕ) : State :=
  «initialize» (ContinuationDomains.totalEquiv.symm ⟨W,hW⟩) u terminal t

theorem fromMatrix_return (W : CMatrix Wire Wire) (hW : Continuation.Reachable W)
    (u : List (KrausChannel Final)) (terminal : KrausChannel Final) (t : ℕ) :
    matrix (fromMatrix W hW u terminal t)=W :=
  congrArg Subtype.val (ContinuationDomains.totalEquiv.apply_symm_apply ⟨W,hW⟩)

theorem initialized_instruction (p : ContinuationDomains.TotalCarrier) (u : List (KrausChannel Final))
    (terminal : KrausChannel Final) (t n : ℕ) (hn : n<u.length) :
    instruction (run n («initialize» p u terminal t))=u[n] := by
  rw [instruction_run]
  change u.getD (0+n) terminal=u[n]
  simp [List.getElem?_eq_getElem hn]

theorem initialized_emitted_prefix (p : ContinuationDomains.TotalCarrier) (u : List (KrausChannel Final))
    (terminal : KrausChannel Final) (t n : ℕ) (hn : n≤u.length) :
    emitted n («initialize» p u terminal t)=u.take n := by
  revert hn
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change emitted n («initialize» p u terminal t)++[instruction (run n («initialize» p u terminal t))]=_
    rw [ih (by omega),initialized_instruction p u terminal t n (by omega)]
    exact List.take_append_getElem (by omega)

/-- ALL finite words of the original complete Final-channel alphabet are
executed by one fixed dispatcher with the whole exact native/clock/log return. -/
theorem every_native_word (p : ContinuationDomains.TotalCarrier) (u : List (KrausChannel Final))
    (terminal : KrausChannel Final) (t : ℕ) :
    (run u.length («initialize» p u terminal t)).point=ContinuationDomains.wordUpdate p u ∧
    matrix (run u.length («initialize» p u terminal t))=Continuation.run (ContinuationDomains.representTotal p).val u ∧
    (run u.length («initialize» p u terminal t)).program=u ∧
    (run u.length («initialize» p u terminal t)).terminal=terminal ∧
    (run u.length («initialize» p u terminal t)).phase=u.length ∧
    (run u.length («initialize» p u terminal t)).elapsed=t+u.length ∧
    (run u.length («initialize» p u terminal t)).schedule=u := by
  have he : emitted u.length («initialize» p u terminal t)=u := by
    rw [initialized_emitted_prefix p u terminal t u.length le_rfl,List.take_length]
  refine ⟨?_,?_,run_program _ _,run_terminal _ _,?_,run_elapsed _ _,?_⟩
  · rw [run_native_point,he]
    rfl
  · rw [run_matrix,he]
    rfl
  · exact (run_phase u.length («initialize» p u terminal t)).trans (Nat.zero_add _)
  · rw [run_schedule,he]
    rfl

/-- Literal full matrix parents, retaining all entries and the original absent
sector zero convention. No equality with contextual native query tables. -/
def matrixQuantum (s : State) := conditionalComb (matrix s)
def matrixGeometry (s : State) := sectorWeight (matrix s)
def matrixRefinement (s : State) := dephase (matrix s)

theorem actual_native_refinement_return (s : State) :
    matrixRefinement s=Operational.Experiments.Physical.matrix
      (Operational.Experiments.Physical.Nominal.dephasePhysical s.point.val) :=
  (Operational.Experiments.Physical.Nominal.dephase_physical_matrix s.point.val).symm

theorem full_matrix_parent_return (n : ℕ) (s : State) :
    matrixQuantum (run n s)=conditionalComb (Continuation.run (matrix s) (emitted n s)) ∧
    matrixGeometry (run n s)=sectorWeight (Continuation.run (matrix s) (emitted n s)) ∧
    matrixRefinement (run n s)=dephase (Continuation.run (matrix s) (emitted n s)) :=
  ⟨congrArg conditionalComb (run_matrix n s),congrArg sectorWeight (run_matrix n s),
    congrArg dephase (run_matrix n s)⟩

theorem native_query_parent_return (n : ℕ) (s : State) :
    ContinuationReadouts.quantum (run n s).point.val=ContinuationReadouts.processQuantum (Continuation.run (matrix s) (emitted n s)) ∧
    ContinuationReadouts.geometry (run n s).point.val=ContinuationReadouts.processGeometry (Continuation.run (matrix s) (emitted n s)) :=
  ⟨(ContinuationReadouts.quantum_return (run n s).point.val).trans (congrArg ContinuationReadouts.processQuantum (run_matrix n s)),
    (ContinuationReadouts.geometry_return (run n s).point.val).trans (congrArg ContinuationReadouts.processGeometry (run_matrix n s))⟩

def seed (target : Qubit → ℂ) (ht : Normalized target) (control : Density Qubit)
    (u : List (KrausChannel Final)) (terminal : KrausChannel Final) (t : ℕ) : State :=
  fromMatrix (switch target control.matrix) (Continuation.seed_reachable target ht control) u terminal t

theorem seed_full_parents (target : Qubit → ℂ) (ht : Normalized target) (control : Density Qubit)
    (u : List (KrausChannel Final)) (terminal : KrausChannel Final) (t : ℕ) :
    matrixQuantum (seed target ht control u terminal t)=
      (fun c => if control.matrix c c=0 then 0 else branch target c) ∧
    matrixGeometry (seed target ht control u terminal t)=(fun c => control.matrix c c) := by
  have hm : matrix (seed target ht control u terminal t)=switch target control.matrix :=
    fromMatrix_return _ _ _ _ _
  constructor
  · funext c
    change conditionalComb (matrix (seed target ht control u terminal t)) c=_
    rw [hm]
    exact conditionalComb_switch target ht control.matrix c
  · funext c
    change sectorWeight (matrix (seed target ht control u terminal t)) c=_
    rw [hm]
    exact sectorWeight_switch target ht control.matrix c

end SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher

#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_zero
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_add
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_program
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_terminal
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_phase
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_elapsed
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_schedule
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.instruction_run
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.emitted_controller_only
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.step_matrix
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_matrix
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_native_point
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_reachable
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.run_valid
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.blocks_sum
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.blocks_append
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.fromMatrix_return
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.initialized_instruction
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.initialized_emitted_prefix
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.every_native_word
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.actual_native_refinement_return
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.full_matrix_parent_return
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.native_query_parent_return
#print axioms SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher.seed_full_parents
end
