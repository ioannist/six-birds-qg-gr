import SixBirdsQGGR.Process.WitnessMeasurement
import SixBirdsQGGR.Process.CombReindex
import SixBirdsQGGR.Operational.NominalPackage
import SixBirdsQGGR.Operational.HistoryAncillaryTrees

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.ProcessEscapes
open Operational Operational.Experiments Operational.Experiments.Physical

/-- Primitive chronological circuit: prepare target0, identity link, append flag c.
The selector never receives a tested setting. -/
def flaggedCircuit (c : Qubit) : Comb.Circuit Unit Unit Unit Unit Unit where
  source := fun _ p => WitnessModel.target p.1
  source_normalized := by norm_num [WitnessModel.target,Fin.sum_univ_two]
  link := fun _ => 1
  link_complete := by simp
  last := fun _ f i => if f.1 = i.1 ∧ f.2 = c then 1 else 0
  last_complete := by
    ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases c <;>
      norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
        Fin.sum_univ_two,Matrix.one_apply]

theorem flagged_amplitude (c : Qubit) (i : Wire) :
    Comb.amplitude (flaggedCircuit c) () () () i =
      if i.2.2.2.2.2 = c ∧ i.2.1 = i.2.2.1 ∧ i.2.2.2.1 = i.2.2.2.2.1
      then WitnessModel.target i.1 else 0 := by
  simp only [Comb.amplitude,Comb.prefixAmplitude,flaggedCircuit,finalIndex,
    Fintype.sum_unique,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem flagged_AB : Comb.process (flaggedCircuit 0) = branchAB WitnessModel.target := by
  ext ⟨a,x,b,y,t,c⟩ ⟨d,z,e,w,u,f⟩
  fin_cases c <;> fin_cases f <;>
    simp [Comb.process_entry,flagged_amplitude,branchAB,switch_entry,
      amplitude,gamma,sectorDensity]

theorem flagged_BA : Comb.processBA (flaggedCircuit 1) = branchBA WitnessModel.target := by
  ext ⟨a,x,b,y,t,c⟩ ⟨d,z,e,w,u,f⟩
  fin_cases c <;> fin_cases f <;>
    simp [Comb.processBA,Comb.exchange,Comb.exchangeWire,Comb.process_entry,
      flagged_amplitude,branchBA,switch_entry,amplitude,gamma,sectorDensity]

def orderBranch (c : Qubit) : Comb.Branch :=
  if c=0 then Comb.branchAB (flaggedCircuit 0) else Comb.branchBA (flaggedCircuit 1)
def selector (_ : Qubit) : ℝ := 1/2

theorem selector_nonnegative (c : Qubit) : 0 ≤ selector c := by norm_num [selector]
theorem selector_total : (∑ c : Qubit, selector c) = 1 := by norm_num [selector,Fin.sum_univ_two]

theorem classical_primitive_return : Comb.mixture selector orderBranch = WitnessModel.classical := by
  simp only [Comb.mixture,Fin.sum_univ_two,orderBranch]
  norm_num only [show (1 : Qubit) ≠ 0 by decide,if_false,if_true,decide_true]
  rw [Comb.branchAB_return,Comb.branchBA_return,flagged_AB,flagged_BA]
  symm
  exact (dephase_branch_decomposition WitnessModel.target WitnessModel.control.matrix).trans
    (by simp only [WitnessModel.control_entry,selector,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat])

theorem classical_FO : ∃ (p : Qubit → ℝ) (b : Qubit → Comb.Branch),
    (∀ c, 0 ≤ p c) ∧ (∑ c, p c)=1 ∧ Comb.mixture p b=WitnessModel.classical :=
  ⟨selector,orderBranch,selector_nonnegative,selector_total,classical_primitive_return⟩

theorem classical_cone : CausalCone WitnessModel.classical := by
  rw [← classical_primitive_return]
  exact Comb.mixture_cone selector selector_nonnegative orderBranch

def dropFO : Preparation := coherentPreparation
def dropRS : Preparation := classicalPreparation

theorem dropFO_seed : dropFO.seed = WitnessModel.coherent := by
  simpa only [coherentExperiment,initial_process] using coherent_process

theorem dropRS_seed : dropRS.seed = WitnessModel.classical := by
  simpa only [classicalExperiment,initial_process] using classical_process

/-- The model is prepared before settings; its probabilities use the independent
native routed-amplitude evaluator, with all word and final leaf labels retained. -/
def model (p : Preparation) (P Q : List TrustedLab.Symbol) (T : InstrumentTrees.Protocol) : Experiment :=
  ⟨p,⟨P,Q,T⟩⟩

theorem model_selected (p : Preparation) (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    selected (model p P Q T) l = InstrumentTrees.branch T l p.seed := rfl

theorem model_full_output (p : Preparation) (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    Operational.History.Output.processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (InstrumentTrees.branch T l p.seed) = output (model p P Q T) w v l :=
  output_return (model p P Q T) w v l


/-- The prepared model returns the canonical negative reference on every
native finite local word and every adaptive final CP leaf, as full matrices. -/
theorem dropFO_full_native_return (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    History.Output.processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (InstrumentTrees.branch T l WitnessModel.coherent) = output (model dropFO P Q T) w v l := by
  rw [← dropFO_seed]
  exact model_full_output dropFO P Q T l w v

theorem dropRS_full_native_return (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    History.Output.processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (InstrumentTrees.branch T l WitnessModel.classical) = output (model dropRS P Q T) w v l := by
  rw [← dropRS_seed]
  exact model_full_output dropRS P Q T l w v

theorem dropFO_finite_valid (P Q : List TrustedLab.Symbol) (T : InstrumentTrees.Protocol) :
    ProjectorValid (process (model dropFO P Q T)) := process_valid _

theorem dropRS_finite_valid (P Q : List TrustedLab.Symbol) (T : InstrumentTrees.Protocol) :
    ProjectorValid (process (model dropRS P Q T)) := process_valid _

/-- No selected report is conditioned or renormalized. Every public leaf and
lab outcome, including zero mass paths, remains in this normalized total. -/
theorem model_complete_law (p : Preparation) (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (r : LocalFrame.Setting) :
    (∑ w : TrustedLab.Outcomes P, ∑ v : TrustedLab.Outcomes Q,
      ∑ l : InstrumentTrees.Leaves T, ∑ f : Qubit,
      probability (model p P Q T) w v l (LocalFrame.finalEffect r f)) = 1 :=
  Operational.Experiments.probability_normalized (model p P Q T) (LocalFrame.finalEffect r) (LocalFrame.final_complete r)

theorem model_probability_bounds (p : Preparation) (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (r : LocalFrame.Setting)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) (l : InstrumentTrees.Leaves T) (f : Qubit) :
    0 ≤ probability (model p P Q T) w v l (LocalFrame.finalEffect r f) ∧
    probability (model p P Q T) w v l (LocalFrame.finalEffect r f) ≤ 1 :=
  Operational.Experiments.probability_bounds (model p P Q T) (LocalFrame.finalEffect r) (LocalFrame.final_positive r) (LocalFrame.final_complete r) w v l f

theorem model_forget (p : Preparation) (P Q : List TrustedLab.Symbol)
    (T : InstrumentTrees.Protocol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    (∑ l : InstrumentTrees.Leaves T, output (model p P Q T) w v l) =
      totalOutput (model p P Q T) w v := output_forget (model p P Q T) w v

/-- The primitive mixed comb has the same retained output for arbitrary complex
shared input and all finite ancillary dimensions, not just a witness score. -/
theorem dropRS_primitive_ancillary_return
    {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype A] [Fintype B]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Comb.mixtureOutput selector orderBranch K L σ =
      Comb.testerOutput WitnessModel.classical (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.mixture_output_return,classical_primitive_return]

/-- Native canonical data supplies the ancillary response before its process
representation; this return retains every final CP tree leaf. -/
theorem model_ancillary_return
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : Preparation) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T)
    (M : AncChoi α) (N : AncChoi β) (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    History.Ancillary.leafResponse p.data p.target T l M N E σ =
      outcomeProbability M N E σ (InstrumentTrees.branch T l p.seed) :=
  History.Ancillary.leaf_response_return p.data p.target T l M N E σ

/-- Actual F45 locality plus calibrated realization is inhabited on arbitrary
finite memory. Same unknown full-CP slot meanings serve both process models. -/
theorem canonical_LL {E : Type} [Fintype E] [DecidableEq E] :
    AssignedPorts.LabLocalTrusted (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E))
      (AssignedPorts.physicalLift (Equiv.refl _) (Equiv.refl _)) ∧
    SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
      (LocalOperation.History.signature (I:=Qubit) (O:=Qubit))
      (fun h => (AssignedPorts.physicalLift (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E)) h).output) ∧
    AssignedPorts.CalibratedRealizers (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E))
      (AssignedPorts.physicalLift (Equiv.refl _) (Equiv.refl _)) :=
  WitnessMeasurement.assigned_canonical_LL _ _

theorem declared_labels_calibrated (r : LocalFrame.Setting) :
    (LocalOperation.forget (LocalOperation.frameReports r)).complete ∧
    (∀ a, ((LocalOperation.instrumentSignature (LocalOperation.frameInstrument r)).val a).val = LocalFrame.instrument r a) ∧
    (∀ a X, (LocalOperation.frameReports r a).output X = LocalFrame.operation r a X) :=
  WitnessMeasurement.declared_instrument_f45 r

/-- Exact initial q coordinates and canonical public schedule. The quantum
coordinate ranges over every finite lab word, every outcome and final report. -/
theorem dropRS_initial_q :
    Nominal.quantumParent Nominal.Join.coherent = Nominal.quantumParent Nominal.Join.classical ∧
    Nominal.geometryParent Nominal.Join.coherent = Nominal.geometryParent Nominal.Join.classical ∧
    Nominal.Join.refinement Nominal.Join.coherent = Nominal.Join.refinement Nominal.Join.classical ∧
    Nominal.Join.schedule Nominal.Join.coherent = Nominal.Join.schedule Nominal.Join.classical :=
  ⟨Nominal.Join.same_quantum,Nominal.Join.same_geometry,Nominal.Join.same_refinement,Nominal.Join.same_schedule⟩

theorem dropFO_not_FO : ¬ CausalCone dropFO.seed := by
  rw [dropFO_seed]
  exact Comb.coherent_not_cone

theorem dropRS_initial_labels :
    coherentPublic.current = classicalPublic.current ∧ coherentPublic.schedule = classicalPublic.schedule :=
  ⟨public_same_current,public_same_schedule⟩

theorem dropRS_future_separation :
    recombinationReadout coherentPublic = 1 ∧ recombinationReadout classicalPublic = 1/2 ∧
    recombinationReadout coherentPublic - recombinationReadout classicalPublic = 1/2 :=
  ⟨coherent_recombination,classical_recombination,public_future_gap⟩

theorem dropRS_not_reference :
    CalibratedWitness.statistic (state classicalPublic) ≠ CalibratedWitness.statistic (state coherentPublic) := by
  rw [CalibratedWitness.statistic_return,CalibratedWitness.statistic_return,
    matrix_state,matrix_state,classical_public_raw,coherent_public_raw,
    WitnessModel.classical_value,WitnessModel.coherent_value]
  norm_num


/-- Attach the initial native q theorem directly to the two constructed
Preparation values, independent of the richer Join packaging. -/
theorem preparation_dephase : Nominal.dephaseNominal (Nominal.prepare dropFO) = Nominal.prepare dropRS := by
  apply Subtype.ext
  apply matrix_injective
  rw [Nominal.dephase_nominal_matrix]
  change dephase (matrix (Nominal.prepared dropFO)) = matrix (Nominal.prepared dropRS)
  rw [Nominal.prepared_matrix,Nominal.prepared_matrix,dropFO_seed,dropRS_seed]
  rfl

theorem prepared_initial_quantum :
    Nominal.quantum (Nominal.prepare dropRS) = Nominal.quantum (Nominal.prepare dropFO) := by
  rw [← preparation_dephase]
  exact Nominal.quantum_dephase _

theorem prepared_initial_geometry :
    Nominal.geometry (Nominal.prepare dropRS) = Nominal.geometry (Nominal.prepare dropFO) := by
  rw [← preparation_dephase]
  exact Nominal.geometry_dephase _

/-- The independent native evaluation descends through the full CP signature
on each actual unknown slot; the constructor does not assume this equality. -/
theorem native_full_CP_return (p : Preparation) (a b : LocalOperation.History Qubit Qubit) :
    History.Output.family p.data p.target a.operator b.operator =
      History.Output.processOutput a.signature.val b.signature.val p.seed :=
  (History.Output.process_output_family p.data p.target a.operator b.operator).symm

theorem native_full_CP_locality (p : Preparation) (a a' b b' : LocalOperation.History Qubit Qubit)
    (ha : a.signature = a'.signature) (hb : b.signature = b'.signature) :
    History.Output.family p.data p.target a.operator b.operator =
      History.Output.family p.data p.target a'.operator b'.operator := by
  rw [native_full_CP_return,native_full_CP_return,ha,hb]


/-- Per-run FO must not be misread as one globally fixed lab order. -/
theorem classical_not_orderedAB : ¬ OrderedAB WitnessModel.classical := by
  intro h
  have he := congrArg (fun M : CMatrix Lab Lab => M (0,0,0,0) (1,0,0,1))
    ((orderedAB_iff _).mp h).1
  norm_num [replaceBO,discardFinal,WitnessModel.classical,WitnessModel.coherent,
    dephase,switch_entry,amplitude,gamma,WitnessModel.target,WitnessModel.control_entry,
    Fin.sum_univ_two] at he

theorem classical_not_orderedBA : ¬ OrderedBA WitnessModel.classical := by
  intro h
  have he := congrArg (fun M : CMatrix Lab Lab => M (0,0,0,0) (0,1,1,0))
    ((orderedBA_iff _).mp h).1
  norm_num [replaceAO,discardFinal,WitnessModel.classical,WitnessModel.coherent,
    dephase,switch_entry,amplitude,gamma,WitnessModel.target,WitnessModel.control_entry,
    Fin.sum_univ_two] at he

/-- A retained initial-q condition is not full future reference reproduction. -/
theorem prepared_future_gap :
    recombinationReadout (initialPublic dropFO) - recombinationReadout (initialPublic dropRS) = 1/2 :=
  public_future_gap

/-- Same complete native settings/outcomes, with the signed witness weights. -/
theorem prepared_witness_values :
    CalibratedWitness.statistic (state (initialPublic dropFO)) = -(1/16 : ℝ) ∧
    CalibratedWitness.statistic (state (initialPublic dropRS)) = 31/16 := by
  constructor
  · rw [CalibratedWitness.statistic_return,matrix_state,initial_public_raw,dropFO_seed,
      WitnessModel.coherent_value]
    norm_num
  · rw [CalibratedWitness.statistic_return,matrix_state,initial_public_raw,dropRS_seed,
      WitnessModel.classical_value]
    norm_num


/-- Every ancillary tester outcome and adaptive final leaf is publicly retained.
Normalization is for the complete experiment, without branch division. -/
theorem model_ancillary_complete
    {α β γ A B F : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [Fintype A] [Fintype B] [Fintype F]
    (p : Preparation) (T : InstrumentTrees.Protocol) (σ : Density ((α × β) × γ))
    (M : A → AncChoi α) (N : B → AncChoi β) (E : F → CMatrix (γ × Final) (γ × Final))
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef) (hpE : ∀ f, (E f).PosSemidef)
    (hM : AncTP (∑ a, M a)) (hN : AncTP (∑ b, N b)) (hE : ∑ f, E f = 1) :
    (∑ a, ∑ b, ∑ f, ∑ l : InstrumentTrees.Leaves T,
      History.Ancillary.leafResponse p.data p.target T l (M a) (N b) (E f) σ.matrix) = 1 :=
  History.Ancillary.tree_normalized p.data (History.canonical_native_positive p.geometry)
    (History.canonical_native_normalized p.geometry) p.target p.normalized T σ M N E hpM hpN hpE hM hN hE

end SixBirdsQGGR.Process.ProcessEscapes
