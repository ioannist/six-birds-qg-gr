import SixBirdsQGGR.Operational.AlphabetExtraction
import SixBirdsQGGR.Operational.NominalJoinReadouts

/-! Original represented L3.FUTURE endpoints. Complete totals and selected
positive events have deliberately different types. The current refinement is
an actual native dephasing operation on every Physical.State. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalFutureLanding
open Operational Operational.Experiments Operational.Experiments.Physical
open ContinuationHS QuantumObservability

abbrev q : State → State := Nominal.dephasePhysical
abbrev W0 := ContinuationHS.native
abbrev Wstar := InstrumentBranchObservability.futureSpan

def qObservation (s : State) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) : ℝ :=
  event (q s) P Q w v r o

/-- Independent source parameters cover every normalized complex target and
control density, including zero-sector boundary sources. -/
theorem universal_native_seeds (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    matrix (Nominal.realize ψ hψ ρ).val = switch ψ ρ.matrix ∧
    Continuation.Reachable (switch ψ ρ.matrix) :=
  ⟨Nominal.realize_matrix ψ hψ ρ,Continuation.seed_reachable ψ hψ ρ⟩

/-- Only complete nonselective totals are asserted to stay normalized trace-four
processes. Their selected public events are positive, without such an assertion. -/
theorem normalized_total_closure (W : CMatrix Wire Wire) (hW : Continuation.Reachable W)
    (u : List (KrausChannel Final)) (T : InstrumentTrees.Protocol) :
    Continuation.Reachable (Continuation.run W u) ∧
    Continuation.Reachable (InstrumentTrees.total T (Continuation.run W u)) ∧
    ProjectorValid (InstrumentTrees.total T (Continuation.run W u)) ∧
    ProbabilityValid (InstrumentTrees.total T (Continuation.run W u)) ∧
    ∀ l : InstrumentTrees.Leaves T, (InstrumentTrees.branch T l (Continuation.run W u)).PosSemidef := by
  have hr := Continuation.reachable_word W hW u
  have ht := InstrumentTrees.total_reachable T _ hr
  exact ⟨hr,ht,Continuation.reachable_projector_valid _ ht,Continuation.reachable_probability_valid _ ht,
    fun l => InstrumentTrees.branch_positive T l _ (Continuation.reachable_projector_valid _ hr).1⟩

theorem native_reported_closure (x : PublicState) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    matrix (advance (state x) T l) = InstrumentTrees.branch T l x.raw ∧
    (matrix (advance (state x) T l)).PosSemidef ∧
    ProjectorValid (process (x.advance (fun _ => T) l).experiment) ∧
    Matrix.trace (process (x.advance (fun _ => T) l).experiment) = 4 ∧
    0 ≤ (Matrix.trace (matrix (advance (state x) T l))).re ∧
    (Matrix.trace (matrix (advance (state x) T l))).re ≤ 4 := by
  let y := x.advance (fun _ => T) l
  have hp (m : FinalReports y.experiment) : 0 ≤ (Matrix.trace (selected y.experiment m)).re :=
    psd_real_trace_nonneg _ (selected_positive y.experiment m)
  have hs : (∑ m : FinalReports y.experiment, (Matrix.trace (selected y.experiment m)).re) = 4 := by
    rw [← Complex.re_sum,← Matrix.trace_sum,forget_selected,(process_valid y.experiment).2.1]
    norm_num
  have hi := Finset.single_le_sum (s:=Finset.univ) (fun m _ => hp m) (Finset.mem_univ y.report)
  rw [hs] at hi
  exact ⟨advance_return (state x) T l,matrix_positive _,x.advance_total_valid (fun _ => T) l,
    (x.advance_total_valid (fun _ => T) l).2.1,
    psd_real_trace_nonneg _ (matrix_positive _),hi⟩

/-- A genuine selected native event has trace two, and cannot be called a
normalized valid process. It remains a positive event in the linear carrier. -/
theorem selected_event_control :
    (InstrumentTrees.branch InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩ WitnessModel.coherent).PosSemidef ∧
    Matrix.trace (InstrumentTrees.branch InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩ WitnessModel.coherent) = 2 ∧
    ¬ ProjectorValid (InstrumentTrees.branch InstrumentBranchObservability.computationalTree ⟨(0 : Qubit),()⟩ WitnessModel.coherent) := by
  refine ⟨InstrumentTrees.branch_positive _ _ _ (switch_positive WitnessModel.target WitnessModel.control),
    InstrumentBranchObservability.computational_selected_trace,?_⟩
  intro hv
  have ht := hv.2.1
  rw [InstrumentBranchObservability.computational_selected_trace] at ht
  norm_num at ht

/-- The named current q is a lawful complete computational-channel update on
ALL physical continuation/event states, and its representation is currentMatrix. -/
theorem native_q_landing (s : State) :
    q s = advance s (InstrumentTrees.channelProtocol FinalOperations.computationalInstrument.channel) ⟨(0 : Fin 1),()⟩ ∧
    matrix (q s) = currentMatrix s ∧ q (q s) = q s := by
  refine ⟨rfl,Nominal.dephase_physical_matrix s,?_⟩
  apply matrix_injective
  simp only [Nominal.dephase_physical_matrix,dephase_idempotent]

/-- Actual all-word native tomography faithfully observes the full current q,
including zero and subnormalized physical events. -/
theorem native_q_faithful (s t : State) :
    (∀ (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
      (r : LocalFrame.Setting) (o : Qubit), qObservation s P Q w v r o = qObservation t P Q w v r o) ↔
      currentMatrix s = currentMatrix t := by
  change (∀ P Q w v r o, event (q s) P Q w v r o = event (q t) P Q w v r o) ↔ _
  rw [events_faithful]
  constructor
  · intro he
    simpa only [Nominal.dephase_physical_matrix] using congrArg matrix he
  · intro he
    apply matrix_injective
    simpa only [Nominal.dephase_physical_matrix] using he

/-- On the positive sibling regime this same native operation is the named
refinement q, while both UNWEIGHTED native parents are separately retained. -/
theorem named_nominal_refinement (n : Nominal.PositiveCarrier) :
    matrix (q n.val.val) = Nominal.Join.refinement n ∧
    Nominal.quantum (Nominal.dephaseNominal n.val) = Nominal.quantum n.val ∧
    Nominal.geometry (Nominal.dephaseNominal n.val) = Nominal.geometry n.val := by
  exact ⟨Nominal.dephase_physical_matrix n.val.val,Nominal.quantum_dephase n.val,Nominal.geometry_dephase n.val⟩

/-- Weighted q and source weights are distinct from the normalized conditional
comb parent. The declared zero convention is an actual zero native event. -/
theorem weighted_q_and_zero (n : Nominal.Carrier) (c : Qubit) :
    matrix (q n.val) = (Nominal.source n).control.matrix 0 0 • branchAB (Nominal.source n).target +
      (Nominal.source n).control.matrix 1 1 • branchBA (Nominal.source n).target ∧
    (Nominal.geometry n c : ℂ) = (Nominal.source n).control.matrix c c ∧
    (∀ (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
      (r : LocalFrame.Setting) (o : Qubit), Nominal.quantum n c P Q w v r o =
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (LocalFrame.finalEffect r o)
        (conditionalComb (matrix n.val) c)).re) ∧
    (Nominal.geometry n c = 0 →
      matrix (advance n.val Nominal.flagTree (Nominal.flagLeaf c)) = 0 ∧
      ∀ P Q w v r o, Nominal.quantum n c P Q w v r o = 0) := by
  refine ⟨?_,Nominal.geometry_source n c,Nominal.quantum_return n c,?_⟩
  · rw [Nominal.dephase_physical_matrix,← Nominal.source_matrix n]
    exact dephase_branch_decomposition _ _
  · intro hz
    exact ⟨Nominal.absent_flag_zero_matrix n c hz,Nominal.quantum_zero n c hz⟩

/-- Exact all-adaptive-leaf Heisenberg criterion expressed with ACTUAL native
q observations; P,Q remain arbitrary probes after each abstract final update. -/
theorem adaptive_future_native_iff (x y : PublicState) :
    Wstar ≤ (stateDifference x.hs y.hs).ker ↔
      ∀ (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
        (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
        (r : LocalFrame.Setting) (o : Qubit),
        qObservation (advance (state x) T l) P Q w v r o =
          qObservation (advance (state y) T l) P Q w v r o := by
  rw [PublicState.future_iff]
  constructor
  · intro h T l
    apply (native_q_faithful _ _).mpr
    simpa only [currentMatrix,advance_return,matrix_state,PublicState.future] using h T l
  · intro h T l
    have he := (native_q_faithful _ _).mp (h T l)
    simpa only [currentMatrix,advance_return,matrix_state,PublicState.future] using he

/-- Wstar is the LEAST actual outcome-resolved Heisenberg-invariant enlargement;
its strictness is proved by the actual raw reference/H experiment. -/
theorem least_strict_future_closure :
    W0 ≤ Wstar ∧ Observability.Invariant (heisenberg InstrumentBranchObservability.branchMap) Wstar ∧
    (∀ V : Submodule ℝ (HS.HermitianSpace Wire), W0 ≤ V →
      Observability.Invariant (heisenberg InstrumentBranchObservability.branchMap) V → Wstar ≤ V) ∧
    W0 < Wstar := by
  exact ⟨Observability.initial_le_closure _ _,Observability.closure_invariant _ _,
    fun V hV hi => Observability.closure_le _ _ V hV hi,InstrumentBranchObservability.strict_enlargement⟩

theorem finite_future_stabilization :
    ∃ n ≤ Fintype.card Wire ^ 2 - Module.finrank ℝ W0,
      Observability.stage (heisenberg InstrumentBranchObservability.branchMap) W0 n =
        Observability.stage (heisenberg InstrumentBranchObservability.branchMap) W0 (n+1) :=
  quantum_stabilization InstrumentBranchObservability.branchMap controlLabel

def hExperiment (p : Preparation) : Experiment := ⟨p,⟨[],[],InstrumentBranchObservability.hTree⟩⟩
def hProbability (p : Preparation) (c : Qubit) : ℝ :=
  probability (hExperiment p) () () InstrumentBranchObservability.hLeaf (sectorEffect c)

/-- Universal source return for the ACTUAL identity-lab H instrument experiment.
Its control readout is not replaced by a raw sector trace or trace-one surrogate. -/
theorem native_recombination_readout (p : Preparation) (c : Qubit) :
    hProbability p c = ((Recombination.hadamard * p.control.matrix * Recombination.hadamard.conjTranspose) c c).re := by
  rw [hProbability,probability_return]
  simp only [hExperiment,selected]
  rw [show TrustedLab.wordChoi [] () = identityChoi from identityChoi_is_identity_channel.symm,
    InstrumentBranchObservability.h_leaf_return]
  exact congrArg Complex.re (Recombination.density_sector_readout p.target p.normalized p.control c)

/-- The numerical gap belongs to the specified canonical pair; universal seeds
above are not claimed all to have this same gap. Original current and schedules agree. -/
theorem canonical_native_gap :
    coherentPublic.current = classicalPublic.current ∧ coherentPublic.schedule = classicalPublic.schedule ∧
    hProbability coherentPreparation 0 = 1 ∧ hProbability classicalPreparation 0 = 1/2 ∧
    hProbability coherentPreparation 0 - hProbability classicalPreparation 0 = 1/2 := by
  have hc : coherentPreparation.control = WitnessModel.control := Preparation.of_density_control _ _ _
  have hd : classicalPreparation.control = diagonalDensity WitnessModel.control := Preparation.of_density_control _ _ _
  have hp : hProbability coherentPreparation 0 = 1 := by
    rw [native_recombination_readout,hc,Recombination.hadamard_zero_entry]
    norm_num [WitnessModel.control_entry]
  have hq : hProbability classicalPreparation 0 = 1/2 := by
    rw [native_recombination_readout,hd,Recombination.hadamard_zero_entry]
    norm_num [diagonalDensity,diagonalControl,Matrix.diagonal_apply,WitnessModel.control_entry]
  exact ⟨public_same_current,public_same_schedule,hp,hq,by rw [hp,hq]; norm_num⟩

/-- Every future computational-sector Born tester is a readout of the full
future q, with its actual local lab tester retained. -/
theorem future_sector_factors_q (s : State) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (M N : Choi) (c : Qubit) :
    bornFinal M N (sectorEffect c) (matrix (q (advance s T l))) =
      bornFinal M N (sectorEffect c) (matrix (advance s T l)) := by
  rw [Nominal.dephase_physical_matrix]
  exact Recombination.sector_readout_dephase M N _ c

theorem full_nominal_nonclosure :
    (¬ ∃ (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit), Recombination.update WitnessModel.coherent = switch ψ ρ) ∧
    (¬ ∃ p : Preparation, Nominal.prepared p = advance (Nominal.prepared coherentPreparation)
      InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) :=
  ⟨Recombination.nominal_family_not_closed,Nominal.recombination_outside_nominal⟩

/-- Explicit nontrivial alphabet: all COMPLETE block-Kraus channels preserving
the computational sector. Computational dephasing is an actual member. -/
theorem block_channel_invariant :
    Observability.Invariant (heisenberg FinalBlockChannels.restricted) W0 ∧
    Observability.closure (heisenberg FinalBlockChannels.restricted) W0 = W0 ∧
    (∀ (W V : CMatrix Wire Wire), W.IsHermitian → V.IsHermitian → dephase W = dephase V →
      ∀ u : List FinalBlockChannels.Alphabet,
        dephase (Continuation.run W (u.map Subtype.val)) = dephase (Continuation.run V (u.map Subtype.val))) ∧
    (∀ W : CMatrix Wire Wire, FinalOperations.apply FinalBlockChannels.computational.val.operator W = dephase W) :=
  ⟨FinalBlockChannels.native_invariant,FinalBlockChannels.closure_eq_native,
    FinalBlockChannels.raw_no_future_split,FinalBlockChannels.computational_update⟩

/-- The control extends to EVERY reported block-Kraus instrument/tree path;
actual H is explicitly excluded, rather than merely deleting one symbol. -/
theorem block_adaptive_invariant :
    Observability.Invariant (heisenberg InstrumentBranchObservability.restrictedMap) W0 ∧
    Observability.closure (heisenberg InstrumentBranchObservability.restrictedMap) W0 = W0 ∧
    InstrumentBranchObservability.NonRecombining InstrumentBranchObservability.computationalTree ∧
    (¬ InstrumentBranchObservability.NonRecombining InstrumentBranchObservability.hTree) ∧
    (∀ (x y : PublicState), x.current = y.current → ∀ (T : InstrumentTrees.Protocol),
      InstrumentBranchObservability.NonRecombining T → ∀ l : InstrumentTrees.Leaves T, x.future T l = y.future T l) := by
  refine ⟨InstrumentBranchObservability.restricted_invariant,InstrumentBranchObservability.restricted_closure,
    InstrumentBranchObservability.computational_nonrecombining,?_,PublicState.nonrecombining_future⟩
  intro h
  exact HeisenbergClosure.hadamard_not_block (h.1 (0 : Fin 1) (0 : Fin 1))

/-- Original source/local/final compilation preserves the whole native schedule,
and arbitrary local q probes remain available AFTER every original final word. -/
theorem original_native_protocol_landing (e : Experiment) (l : FinalReports e) (x : PublicState)
    (u : List InstrumentBranchObservability.Letter) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    ProtocolTransport.finalTree
      (ProtocolTransport.closeLabs (ProtocolTransport.localWord
        (ProtocolTransport.fresh (ProtocolTransport.Source.ofPreparation e.preparation))
        (e.schedule.left.map ProtocolTransport.LocalLetter.left ++ e.schedule.right.map ProtocolTransport.LocalLetter.right)))
      e.schedule.final l = (⟨e,l⟩ : PublicState) ∧
    ProtocolTransport.labelled (ProtocolTransport.finalWord x u) =
      ((ProtocolTransport.finalWord x u).schedule,InstrumentBranchObservability.run x.raw u) ∧
    qObservation (state (ProtocolTransport.finalWord x u)) P Q w v r o =
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (LocalFrame.finalEffect r o)
        (dephase (InstrumentBranchObservability.run x.raw u))).re := by
  refine ⟨ProtocolTransport.every_native_from_declared_letters e l,?_,?_⟩
  · rw [ProtocolTransport.labelled,ProtocolTransport.finalWord_raw]
  · rw [qObservation,event_return,Nominal.dephase_physical_matrix,matrix_state,ProtocolTransport.finalWord_raw]

end SixBirdsQGGR.Process.OriginalFutureLanding
