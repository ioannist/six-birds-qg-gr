import SixBirdsQGGR.Dynamics.InternalFinalChannelDispatcher
import SixBirdsQGGR.Dynamics.TrackBOperationalParentWitnesses
import SixBirdsQGGR.Dynamics.D1MixingLabelControl
import SixBirdsQGGR.Process.ControlDescent

/-! SOURCE ONLY. The actual finite native D1 application: retained controller
common join, original nominal parent/section restriction, physical autonomous
action and separate whole operational-parent witnesses. The pending imported
operational witness and all provider qualifications require Root acceptance.
ProtocolTrap and the original L6 census remain separate obligations. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker

namespace SixBirdsQGGR.Dynamics.NativeDynamicsApplication
open Process Packages Operational.History Operational.Experiments
open InternalFinalChannelDispatcher

universe ua ub uc va vb vc

structure Metadata where
  program : List (KrausChannel Final)
  terminal : KrausChannel Final
  phase : ℕ
  elapsed : ℕ
  schedule : List (KrausChannel Final)

def metadata (s : State) : Metadata :=
  ⟨s.program,s.terminal,s.phase,s.elapsed,s.schedule⟩

def nativeJoin (s : State) : Metadata × ContinuationDomains.TotalCarrier :=
  (metadata s,s.point)

def assemble (j : Metadata × ContinuationDomains.TotalCarrier) : State :=
  ⟨j.2,j.1.program,j.1.terminal,j.1.phase,j.1.elapsed,j.1.schedule⟩

def nativeJoinEquiv : State ≃ Metadata × ContinuationDomains.TotalCarrier where
  toFun := nativeJoin
  invFun := assemble
  left_inv s := by cases s; rfl
  right_inv j := by rcases j with ⟨m,p⟩; cases m; rfl

abbrev JoinView := Metadata × ContinuationDomains.TotalPoint
abbrev QuantumView := Metadata × ContinuationReadouts.QueryTable
abbrev GeometryView := Metadata × (Qubit → ℝ)

def joinEquiv : State ≃ JoinView :=
  nativeJoinEquiv.trans
    (Equiv.prodCongr (Equiv.refl Metadata) ContinuationDomains.totalEquiv)

def joinView (s : State) : JoinView := joinEquiv s

def quantumView (s : State) : QuantumView :=
  (metadata s,ContinuationReadouts.quantum s.point.val)

def geometryView (s : State) : GeometryView :=
  (metadata s,ContinuationReadouts.geometry s.point.val)

def quantumProjection (j : JoinView) : QuantumView :=
  (j.1,ContinuationReadouts.processQuantum j.2.val)

def geometryProjection (j : JoinView) : GeometryView :=
  (j.1,ContinuationReadouts.processGeometry j.2.val)

theorem join_injective : Function.Injective joinView := joinEquiv.injective

theorem quantum_square (s : State) : quantumProjection (joinView s) = quantumView s :=
  Prod.ext rfl (ContinuationReadouts.quantum_return s.point.val).symm

theorem geometry_square (s : State) : geometryProjection (joinView s) = geometryView s :=
  Prod.ext rfl (ContinuationReadouts.geometry_return s.point.val).symm

theorem original_common_join : CommonRefinement quantumView geometryView joinView :=
  ⟨fun j => (quantumProjection j,geometryProjection j),
    fun s => Prod.ext (quantum_square s) (geometry_square s)⟩

theorem native_common_join : CommonRefinement quantumView geometryView nativeJoin :=
  ⟨fun j => ((j.1,ContinuationReadouts.quantum j.2.val),
      (j.1,ContinuationReadouts.geometry j.2.val)),fun _ => rfl⟩

def joinSection : ReachedSection joinView where
  lift a := joinEquiv.symm a.val
  section_law a := joinEquiv.apply_symm_apply a.val

theorem join_reconstruct (s : State) : joinSection.reconstruct s = s :=
  joinEquiv.symm_apply_apply s

/-- Actual nominal source/program inclusion, including absent-sector inputs. -/
def nominalPoint (n : Physical.Nominal.Carrier) : ContinuationDomains.TotalCarrier :=
  ⟨n.val,Physical.Nominal.source n,[],Physical.Nominal.source_state n⟩

def nominalState (m : Metadata) (n : Physical.Nominal.Carrier) : State :=
  assemble (m,nominalPoint n)

theorem nominal_native_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    (nominalState m n).point.val = n.val := rfl

theorem nominal_join_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    (joinView (nominalState m n)).1 = m ∧
      (joinView (nominalState m n)).2.val = (Physical.Nominal.represent n).val :=
  ⟨rfl,rfl⟩

theorem quantum_nominal_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    quantumView (nominalState m n) = (m,Physical.Nominal.quantum n) :=
  Prod.ext rfl (ContinuationReadouts.nominal_quantum n)

theorem geometry_nominal_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    geometryView (nominalState m n) = (m,Physical.Nominal.geometry n) :=
  Prod.ext rfl (ContinuationReadouts.nominal_geometry n)

theorem original_nominal_projection_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    (quantumView (nominalState m n)).2 =
      FullNominalPackage.quantumProjection (Physical.Nominal.represent n) ∧
    (geometryView (nominalState m n)).2 =
      FullNominalPackage.geometryProjection (Physical.Nominal.represent n) := by
  rw [quantum_nominal_return,geometry_nominal_return,
    FullNominalPackage.quantum_projection,FullNominalPackage.geometry_projection]
  exact ⟨rfl,rfl⟩

/-- On nominal reached values use the ORIGINAL support-preserving section;
else use an actual reached continuation witness. No Cartesian parent source. -/
def quantumSection : ReachedSection quantumView := by
  classical
  refine { lift := fun a => if h : a.val.2 ∈ Set.range Physical.Nominal.quantum then
      nominalState a.val.1 (FullParentSections.quantumSection.lift ⟨a.val.2,h⟩)
      else Classical.choose a.property, section_law := ?_ }
  intro a
  split_ifs with h
  · apply (quantum_nominal_return _ _).trans
    exact Prod.ext rfl (FullParentSections.quantumSection.section_law ⟨a.val.2,h⟩)
  · exact Classical.choose_spec a.property

def geometrySection : ReachedSection geometryView := by
  classical
  refine { lift := fun a => if h : a.val.2 ∈ Set.range Physical.Nominal.geometry then
      nominalState a.val.1 (FullParentSections.geometrySection.lift ⟨a.val.2,h⟩)
      else Classical.choose a.property, section_law := ?_ }
  intro a
  split_ifs with h
  · apply (geometry_nominal_return _ _).trans
    exact Prod.ext rfl (FullParentSections.geometrySection.section_law ⟨a.val.2,h⟩)
  · exact Classical.choose_spec a.property

theorem quantum_section_nominal_value (a : Set.range quantumView) (m : Metadata)
    (b : Set.range Physical.Nominal.quantum) (hval : a.val = (m,b.val)) :
    quantumSection.lift a = nominalState m (FullParentSections.quantumSection.lift b) := by
  classical
  have h : a.val.2 ∈ Set.range Physical.Nominal.quantum := by
    rw [hval]
    exact b.property
  change (if h : a.val.2 ∈ Set.range Physical.Nominal.quantum then
    nominalState a.val.1 (FullParentSections.quantumSection.lift ⟨a.val.2,h⟩)
    else Classical.choose a.property) = _
  rw [dif_pos h]
  have hb : (⟨a.val.2,h⟩ : Set.range Physical.Nominal.quantum) = b :=
    Subtype.ext (congrArg Prod.snd hval)
  rw [hb]
  exact congrArg (fun k => nominalState k (FullParentSections.quantumSection.lift b))
    (congrArg Prod.fst hval)

theorem geometry_section_nominal_value (a : Set.range geometryView) (m : Metadata)
    (b : Set.range Physical.Nominal.geometry) (hval : a.val = (m,b.val)) :
    geometrySection.lift a = nominalState m (FullParentSections.geometrySection.lift b) := by
  classical
  have h : a.val.2 ∈ Set.range Physical.Nominal.geometry := by
    rw [hval]
    exact b.property
  change (if h : a.val.2 ∈ Set.range Physical.Nominal.geometry then
    nominalState a.val.1 (FullParentSections.geometrySection.lift ⟨a.val.2,h⟩)
    else Classical.choose a.property) = _
  rw [dif_pos h]
  have hb : (⟨a.val.2,h⟩ : Set.range Physical.Nominal.geometry) = b :=
    Subtype.ext (congrArg Prod.snd hval)
  rw [hb]
  exact congrArg (fun k => nominalState k (FullParentSections.geometrySection.lift b))
    (congrArg Prod.fst hval)

theorem quantum_section_original_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    quantumSection.reconstruct (nominalState m n) =
      nominalState m (FullParentSections.quantumSection.reconstruct n) :=
  quantum_section_nominal_value _ m ⟨Physical.Nominal.quantum n,n,rfl⟩
    (quantum_nominal_return m n)

theorem geometry_section_original_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    geometrySection.reconstruct (nominalState m n) =
      nominalState m (FullParentSections.geometrySection.reconstruct n) :=
  geometry_section_nominal_value _ m ⟨Physical.Nominal.geometry n,n,rfl⟩
    (geometry_nominal_return m n)

def quantumFormed : Set State := Set.range quantumSection.lift
def geometryFormed : Set State := Set.range geometrySection.lift
def joinFormed : Set State := Set.univ

theorem quantum_formed_fixed (s : State) (hs : s ∈ quantumFormed) :
    quantumSection.reconstruct s = s :=
  (quantumSection.reconstruct_fixed_iff_range s).mpr hs

theorem geometry_formed_fixed (s : State) (hs : s ∈ geometryFormed) :
    geometrySection.reconstruct s = s :=
  (geometrySection.reconstruct_fixed_iff_range s).mpr hs

theorem join_formed_fixed (s : State) (_ : s ∈ joinFormed) :
    joinSection.reconstruct s = s := join_reconstruct s

theorem original_formed_sections_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    (n ∈ FullParentSections.quantumFormed →
      quantumSection.reconstruct (nominalState m n) = nominalState m n) ∧
    (n ∈ FullParentSections.geometryFormed →
      geometrySection.reconstruct (nominalState m n) = nominalState m n) := by
  constructor
  · intro hn
    rw [quantum_section_original_return,FullParentSections.quantum_formed_fixed n hn]
  · intro hn
    rw [geometry_section_original_return,FullParentSections.geometry_formed_fixed n hn]

theorem original_join_section_return (m : Metadata) (n : Physical.Nominal.Carrier) :
    joinSection.reconstruct (nominalState m n) =
      nominalState m (FullParentSections.joinSection.reconstruct n) := by
  rw [join_reconstruct,FullParentSections.join_reconstruct]

theorem original_siblings_lift (m : Metadata) : SiblingReadouts quantumView geometryView := by
  apply (siblings_iff_opposite_splits quantumView geometryView).mpr
  have hs := (siblings_iff_opposite_splits Physical.Nominal.quantum
    Physical.Nominal.geometry).mp FullParentSections.full_nominal_parent_siblings
  constructor
  · obtain ⟨n,v,hq,hg⟩ := hs.1
    refine ⟨nominalState m n,nominalState m v,?_,?_⟩
    · calc
        quantumView (nominalState m n) = (m,Physical.Nominal.quantum n) :=
          quantum_nominal_return m n
        _ = (m,Physical.Nominal.quantum v) :=
          congrArg (fun q : ContinuationReadouts.QueryTable => (m,q)) hq
        _ = quantumView (nominalState m v) := (quantum_nominal_return m v).symm
    · intro h
      exact hg (congrArg Prod.snd ((geometry_nominal_return m n).symm.trans
        (h.trans (geometry_nominal_return m v))))
  · obtain ⟨n,v,hg,hq⟩ := hs.2
    refine ⟨nominalState m n,nominalState m v,?_,?_⟩
    · calc
        geometryView (nominalState m n) = (m,Physical.Nominal.geometry n) :=
          geometry_nominal_return m n
        _ = (m,Physical.Nominal.geometry v) :=
          congrArg (fun g : Qubit → ℝ => (m,g)) hg
        _ = geometryView (nominalState m v) := (geometry_nominal_return m v).symm
    · intro h
      exact hq (congrArg Prod.snd ((quantum_nominal_return m n).symm.trans
        (h.trans (quantum_nominal_return m v))))

theorem full_formed_parent_returns (s : State) :
    quantumView (quantumSection.reconstruct s) = quantumView s ∧
    geometryView (geometrySection.reconstruct s) = geometryView s ∧
    quantumView (joinSection.reconstruct s) = quantumView s ∧
    geometryView (joinSection.reconstruct s) = geometryView s :=
  ⟨quantumSection.observe_reconstruct s,geometrySection.observe_reconstruct s,
    congrArg quantumView (join_reconstruct s),congrArg geometryView (join_reconstruct s)⟩

/-- The action is transported through the actual native/controller equivalence;
the next theorems supply its physical word and metadata returns. -/
def jointRun (n : ℕ) (j : Metadata × ContinuationDomains.TotalCarrier) :=
  nativeJoinEquiv (run n (nativeJoinEquiv.symm j))

theorem joint_run_zero (j : Metadata × ContinuationDomains.TotalCarrier) :
    jointRun 0 j = j := nativeJoinEquiv.apply_symm_apply j

theorem joint_run_add (n k : ℕ) (j : Metadata × ContinuationDomains.TotalCarrier) :
    jointRun (n+k) j = jointRun k (jointRun n j) := by
  unfold jointRun
  rw [nativeJoinEquiv.symm_apply_apply,run_add]

theorem native_action_square (n : ℕ) (s : State) :
    nativeJoin (run n s) = jointRun n (nativeJoin s) := by
  change nativeJoinEquiv (run n s) =
    nativeJoinEquiv (run n (nativeJoinEquiv.symm (nativeJoinEquiv s)))
  rw [nativeJoinEquiv.symm_apply_apply]

theorem joint_native_word_return (n : ℕ) (j : Metadata × ContinuationDomains.TotalCarrier) :
    (jointRun n j).2 = ContinuationDomains.wordUpdate j.2
      (emitted n (nativeJoinEquiv.symm j)) :=
  run_native_point n (nativeJoinEquiv.symm j)

theorem run_metadata (n : ℕ) (s : State) :
    metadata (run n s) =
      ⟨s.program,s.terminal,s.phase+n,s.elapsed+n,s.schedule++emitted n s⟩ := by
  change Metadata.mk (run n s).program (run n s).terminal
    (run n s).phase (run n s).elapsed (run n s).schedule = _
  rw [run_program,run_terminal,run_phase,run_elapsed,run_schedule]

theorem metadata_controls_instruction (s v : State) (h : metadata s = metadata v) :
    instruction s = instruction v :=
  congrArg (fun m : Metadata => m.program.getD m.phase m.terminal) h

theorem join_matrix_word_return (n : ℕ) (s : State) :
    (joinView (run n s)).2.val = Continuation.run (matrix s) (emitted n s) :=
  run_matrix n s

theorem every_declared_word_return (p : ContinuationDomains.TotalCarrier)
    (u : List (KrausChannel Final)) (terminal : KrausChannel Final) (t : ℕ) :
    (nativeJoin (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t))).2 =
      ContinuationDomains.wordUpdate p u ∧
    (joinView (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t))).2.val =
      Continuation.run (ContinuationDomains.representTotal p).val u ∧
    metadata (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)) =
      ⟨u,terminal,u.length,t+u.length,u⟩ := by
  obtain ⟨hp,hm,hu,hf,hq,ht,hs⟩ := every_native_word p u terminal t
  refine ⟨hp,hm,?_⟩
  change Metadata.mk
    (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)).program
    (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)).terminal
    (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)).phase
    (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)).elapsed
    (run u.length (InternalFinalChannelDispatcher.«initialize» p u terminal t)).schedule = _
  rw [hu,hf,hq,ht,hs]

theorem actual_action_valid (n : ℕ) (s : State) :
    ProjectorValid (joinView (run n s)).2.val ∧
    Matrix.trace (joinView (run n s)).2.val = 4 ∧
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (joinView (run n s)).2.val :=
  run_valid n s

theorem all_block_words (u v : List ℕ) (s : State) :
    nativeJoin (blocks (u++v) s) = nativeJoin (blocks v (blocks u s)) ∧
    nativeJoin (blocks u s) = nativeJoin (run u.sum s) :=
  ⟨congrArg nativeJoin (blocks_append u v s),congrArg nativeJoin (blocks_sum u s)⟩

/-- Same Final is (matter target, geometry/control), without an added register.
Every actual finite complete joint Kraus channel is in this declared alphabet. -/
abbrev DeclaredOpcode := KrausChannel (Qubit × Qubit)

theorem declared_native_square (p : ContinuationDomains.TotalCarrier) (C : DeclaredOpcode) :
    Physical.matrix (ContinuationDomains.completeUpdate p C).val =
      FinalOperations.apply C.operator (Physical.matrix p.val) :=
  ContinuationDomains.complete_update_square p C

/-- A target-controlled flip of the geometry flag, on the SAME four labels. -/
def couplingPermutation : Final ≃ Final := Equiv.swap (1,0) (1,1)

def couplingOperator : CMatrix Final Final :=
  D1MixingLabelControl.permutationMatrix couplingPermutation

def couplingChannel : DeclaredOpcode := KrausChannel.ofIsometry couplingOperator
  (D1MixingLabelControl.permutationMatrix_valid couplingPermutation)

theorem coupling_registers (t c : Qubit) :
    (couplingPermutation (t,c)).1 = t ∧
    (couplingPermutation (t,c)).2 =
      if t = 0 then c else D1MixingLabelControl.labelSwap c := by
  fin_cases t <;> fin_cases c <;> decide

theorem coupling_entries :
    couplingOperator (0,0) (0,0) = 1 ∧
    couplingOperator (0,1) (0,0) = 0 ∧
    couplingOperator (1,1) (1,0) = 1 := by
  norm_num [couplingOperator,D1MixingLabelControl.permutationMatrix,
    Matrix.submatrix_apply,Matrix.one_apply,couplingPermutation,Equiv.swap_apply_def]

theorem coupling_not_product :
    ¬ ∃ A B : CMatrix Qubit Qubit, couplingOperator = A ⊗ₖ B := by
  rintro ⟨A,B,h⟩
  have h00 := congrArg (fun T : CMatrix Final Final => T (0,0) (0,0)) h
  have h10 := congrArg (fun T : CMatrix Final Final => T (0,1) (0,0)) h
  have h11 := congrArg (fun T : CMatrix Final Final => T (1,1) (1,0)) h
  change couplingOperator (0,0) (0,0) = (A ⊗ₖ B) (0,0) (0,0) at h00
  change couplingOperator (0,1) (0,0) = (A ⊗ₖ B) (0,1) (0,0) at h10
  change couplingOperator (1,1) (1,0) = (A ⊗ₖ B) (1,1) (1,0) at h11
  rw [coupling_entries.1,Matrix.kroneckerMap_apply] at h00
  rw [coupling_entries.2.1,Matrix.kroneckerMap_apply] at h10
  rw [coupling_entries.2.2,Matrix.kroneckerMap_apply] at h11
  have ha : A 0 0 ≠ 0 := by intro hz; rw [hz,zero_mul] at h00; exact one_ne_zero h00
  have hb : B 1 0 = 0 := (mul_eq_zero.mp h10.symm).resolve_left ha
  rw [hb,mul_zero] at h11
  exact one_ne_zero h11

theorem coupling_native_entry (p : ContinuationDomains.TotalCarrier)
    (a b : Lab) (f g : Final) :
    Physical.matrix (ContinuationDomains.completeUpdate p couplingChannel).val
      (attach a f) (attach b g) =
    Physical.matrix p.val (attach a (couplingPermutation f)) (attach b (couplingPermutation g)) := by
  rw [declared_native_square,FinalOperations.apply_entry]
  have hk : krausMap couplingChannel.operator (FinalOperations.block (Physical.matrix p.val) a b) =
      D1MixingLabelControl.permutationMatrix couplingPermutation *
        FinalOperations.block (Physical.matrix p.val) a b *
        (D1MixingLabelControl.permutationMatrix couplingPermutation)ᴴ := by
    simp [couplingChannel,couplingOperator,KrausChannel.ofIsometry,krausMap]
  rw [hk,D1MixingLabelControl.permutationMatrix_conjugation]
  rfl

/-- Every named control is realized by the SAME internal fixed step, with
the actual clock/log increment, rather than by an unrelated native map. -/
theorem initialized_control_return (p : ContinuationDomains.TotalCarrier)
    (C terminal : DeclaredOpcode) (t : ℕ) :
    (step (InternalFinalChannelDispatcher.«initialize» p [C] terminal t)).point =
      ContinuationDomains.completeUpdate p C ∧
    metadata (step (InternalFinalChannelDispatcher.«initialize» p [C] terminal t)) =
      ⟨[C],terminal,1,t+1,[C]⟩ := ⟨rfl,rfl⟩

def nativeRefine (p : ContinuationDomains.TotalCarrier) : ContinuationDomains.TotalCarrier :=
  ContinuationDomains.completeUpdate p FinalOperations.computationalInstrument.channel

def nativeSwap (p : ContinuationDomains.TotalCarrier) : ContinuationDomains.TotalCarrier :=
  ContinuationDomains.completeUpdate p D1MixingLabelControl.swapChannel

def nativePhasePoint (p : ContinuationDomains.TotalCarrier) : ContinuationDomains.TotalCarrier :=
  ContinuationDomains.completeUpdate p ControlDescent.phaseFinalChannel

theorem native_refine_state (p : ContinuationDomains.TotalCarrier) :
    (nativeRefine p).val = ContinuationAssembly.q p.val := rfl

theorem native_refine_matrix (p : ContinuationDomains.TotalCarrier) :
    Physical.matrix (nativeRefine p).val = dephase (Physical.matrix p.val) :=
  ContinuationAssembly.q_matrix p.val

theorem native_swap_matrix (p : ContinuationDomains.TotalCarrier) :
    Physical.matrix (nativeSwap p).val = D1MixingLabelControl.update (Physical.matrix p.val) :=
  declared_native_square p D1MixingLabelControl.swapChannel

theorem native_phase_matrix (p : ContinuationDomains.TotalCarrier) :
    Physical.matrix (nativePhasePoint p).val = ControlDescent.phaseFinalMap (Physical.matrix p.val) :=
  declared_native_square p ControlDescent.phaseFinalChannel

theorem native_swap_refinement (p : ContinuationDomains.TotalCarrier) :
    nativeRefine (nativeSwap p) = nativeSwap (nativeRefine p) := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [native_refine_matrix,native_swap_matrix,native_swap_matrix,
    native_refine_matrix,D1MixingLabelControl.dephase_square]

theorem native_phase_refinement (p : ContinuationDomains.TotalCarrier) :
    nativeRefine (nativePhasePoint p) = nativeRefine p := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [native_refine_matrix,native_phase_matrix,ControlDescent.phase_final_all_operators,
    native_refine_matrix]

theorem native_phase_parent_returns (p : ContinuationDomains.TotalCarrier) :
    ContinuationReadouts.quantum (nativePhasePoint p).val = ContinuationReadouts.quantum p.val ∧
    ContinuationReadouts.geometry (nativePhasePoint p).val = ContinuationReadouts.geometry p.val := by
  have hq : ContinuationAssembly.q (nativePhasePoint p).val = ContinuationAssembly.q p.val :=
    congrArg Subtype.val (native_phase_refinement p)
  constructor
  · exact (ContinuationAssembly.q_retains_actual_readouts (nativePhasePoint p).val).1.symm.trans
      ((congrArg ContinuationReadouts.quantum hq).trans
        (ContinuationAssembly.q_retains_actual_readouts p.val).1)
  · exact (ContinuationAssembly.q_retains_actual_readouts (nativePhasePoint p).val).2.symm.trans
      ((congrArg ContinuationReadouts.geometry hq).trans
        (ContinuationAssembly.q_retains_actual_readouts p.val).2)

theorem swap_sector_tester (M N : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N (sectorEffect c) (D1MixingLabelControl.update W) =
      bornFinal M N (sectorEffect (D1MixingLabelControl.labelSwap c)) W := by
  rw [bornFinal_sector,D1MixingLabelControl.sectorBlock_square,born_reduction,
    D1MixingLabelControl.update_discard,← born_reduction,bornFinal_sector]

theorem native_swap_geometry_return (p : ContinuationDomains.TotalCarrier) (c : Qubit) :
    ContinuationReadouts.geometry (nativeSwap p).val c =
      ContinuationReadouts.geometry p.val (D1MixingLabelControl.labelSwap c) := by
  change ContinuationReadouts.normalizer (nativeSwap p).val c [] [] 0 =
    ContinuationReadouts.normalizer p.val (D1MixingLabelControl.labelSwap c) [] [] 0
  rw [ContinuationReadouts.normalizer_return,ContinuationReadouts.normalizer_return,
    ContinuationReadouts.process_normalizer_formula,ContinuationReadouts.process_normalizer_formula,
    native_swap_matrix,swap_sector_tester]

def witnessState (p : ContinuationDomains.TotalCarrier) (t : ℕ) : State :=
  InternalFinalChannelDispatcher.«initialize» p [Recombination.channel]
    Operational.Experiments.identityChannel t

theorem witness_metadata (p : ContinuationDomains.TotalCarrier) (t : ℕ) :
    metadata (witnessState p t) =
      ⟨[Recombination.channel],Operational.Experiments.identityChannel,0,t,[]⟩ := rfl

theorem witness_next_metadata (p : ContinuationDomains.TotalCarrier) (t : ℕ) :
    metadata (step (witnessState p t)) =
      ⟨[Recombination.channel],Operational.Experiments.identityChannel,1,t+1,[Recombination.channel]⟩ := rfl

theorem witness_next_point (p : ContinuationDomains.TotalCarrier) (t : ℕ) :
    (step (witnessState p t)).point =
      ContinuationDomains.completeUpdate p Recombination.channel := rfl

theorem current_quantum_equal (t : ℕ) :
    quantumView (witnessState TrackBOperationalParentWitnesses.coherentPoint t) =
      quantumView (witnessState TrackBOperationalParentWitnesses.classicalPoint t) :=
  Prod.ext rfl TrackBOperationalParentWitnesses.initial_quantum_equal

theorem current_geometry_equal (t : ℕ) :
    geometryView (witnessState TrackBOperationalParentWitnesses.coherentPoint t) =
      geometryView (witnessState TrackBOperationalParentWitnesses.classicalPoint t) :=
  Prod.ext rfl TrackBOperationalParentWitnesses.initial_geometry_equal

theorem next_quantum_ne (t : ℕ) :
    quantumView (step (witnessState TrackBOperationalParentWitnesses.coherentPoint t)) ≠
      quantumView (step (witnessState TrackBOperationalParentWitnesses.classicalPoint t)) := by
  intro h
  exact TrackBOperationalParentWitnesses.future_quantum_ne (congrArg Prod.snd h)

theorem next_geometry_ne (t : ℕ) :
    geometryView (step (witnessState TrackBOperationalParentWitnesses.coherentPoint t)) ≠
      geometryView (step (witnessState TrackBOperationalParentWitnesses.classicalPoint t)) := by
  intro h
  exact TrackBOperationalParentWitnesses.future_geometry_ne (congrArg Prod.snd h)

theorem retained_joint_information (t : ℕ) :
    quantumView (witnessState TrackBOperationalParentWitnesses.coherentPoint t) =
      quantumView (witnessState TrackBOperationalParentWitnesses.classicalPoint t) ∧
    geometryView (witnessState TrackBOperationalParentWitnesses.coherentPoint t) =
      geometryView (witnessState TrackBOperationalParentWitnesses.classicalPoint t) ∧
    joinView (witnessState TrackBOperationalParentWitnesses.coherentPoint t) ≠
      joinView (witnessState TrackBOperationalParentWitnesses.classicalPoint t) := by
  refine ⟨current_quantum_equal t,current_geometry_equal t,?_⟩
  intro h
  exact next_quantum_ne t (congrArg (fun s => quantumView (step s)) (join_injective h))

theorem full_quantum_parent_witness (t : ℕ) :
    ∃ s v : State, metadata s = metadata v ∧ quantumView s = quantumView v ∧
      metadata (step s) = metadata (step v) ∧ quantumView (step s) ≠ quantumView (step v) :=
  ⟨witnessState TrackBOperationalParentWitnesses.coherentPoint t,
    witnessState TrackBOperationalParentWitnesses.classicalPoint t,
    rfl,current_quantum_equal t,rfl,next_quantum_ne t⟩

theorem full_geometry_parent_witness (t : ℕ) :
    ∃ s v : State, metadata s = metadata v ∧ geometryView s = geometryView v ∧
      metadata (step s) = metadata (step v) ∧ geometryView (step s) ≠ geometryView (step v) :=
  ⟨witnessState TrackBOperationalParentWitnesses.coherentPoint t,
    witnessState TrackBOperationalParentWitnesses.classicalPoint t,
    rfl,current_geometry_equal t,rfl,next_geometry_ne t⟩

end SixBirdsQGGR.Dynamics.NativeDynamicsApplication

#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.join_injective
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.quantum_square
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.geometry_square
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.original_common_join
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_common_join
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.join_reconstruct
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.nominal_native_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.nominal_join_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.quantum_nominal_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.geometry_nominal_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.original_nominal_projection_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.quantum_section_nominal_value
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.geometry_section_nominal_value
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.quantum_section_original_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.geometry_section_original_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.quantum_formed_fixed
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.geometry_formed_fixed
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.join_formed_fixed
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.original_formed_sections_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.original_join_section_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.original_siblings_lift
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.full_formed_parent_returns
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.joint_run_zero
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.joint_run_add
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_action_square
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.joint_native_word_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.run_metadata
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.metadata_controls_instruction
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.join_matrix_word_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.every_declared_word_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.actual_action_valid
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.all_block_words
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.declared_native_square
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.coupling_registers
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.coupling_entries
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.coupling_not_product
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.coupling_native_entry
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.initialized_control_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_refine_state
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_refine_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_swap_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_phase_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_swap_refinement
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_phase_refinement
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_phase_parent_returns
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.swap_sector_tester
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.native_swap_geometry_return
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.witness_metadata
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.witness_next_metadata
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.witness_next_point
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.current_quantum_equal
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.current_geometry_equal
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.next_quantum_ne
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.next_geometry_ne
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.retained_joint_information
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.full_quantum_parent_witness
#print axioms SixBirdsQGGR.Dynamics.NativeDynamicsApplication.full_geometry_parent_witness
