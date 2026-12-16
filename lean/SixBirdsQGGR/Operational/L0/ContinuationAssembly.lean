import SixBirdsQGGR.Operational.L0.ContinuationReadouts
import SixBirdsQGGR.Operational.L0.LabelledReturns

/-! Exact continuation reached codomains, actual refinement and typed schedule
returns. These queried readout codomains differ from nominal fixed-order comb
parents. No normalized-selected-state or recombination-invariance claim occurs. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ContinuationAssembly
open Process Packages InstrumentTrees Experiments Experiments.Physical
open ContinuationReadouts

def representedGeometry (W : RecognizedPoint) := processGeometry W.val

def representedQuantum (W : RecognizedPoint) := processQuantum W.val

theorem geometry_square (s : State) : geometry s = representedGeometry (recognizedRepresentation s) :=
  ContinuationReadouts.geometry_return s

theorem quantum_square (s : State) : quantum s = representedQuantum (recognizedRepresentation s) :=
  ContinuationReadouts.quantum_return s

theorem geometry_range_iff (g : Qubit → ℝ) :
    g ∈ Set.range geometry ↔ g ∈ Set.range representedGeometry := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨recognizedRepresentation s,(geometry_square s).symm⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨s,rfl⟩ := recognizedRepresentation_bijective.2 W
    exact ⟨s,geometry_square s⟩

theorem quantum_range_iff (t : QueryTable) :
    t ∈ Set.range quantum ↔ t ∈ Set.range representedQuantum := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨recognizedRepresentation s,(quantum_square s).symm⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨s,rfl⟩ := recognizedRepresentation_bijective.2 W
    exact ⟨s,quantum_square s⟩

def geometryIdentification : Set.range geometry ≃ Set.range representedGeometry where
  toFun g := ⟨g.val,(geometry_range_iff g.val).mp g.property⟩
  invFun g := ⟨g.val,(geometry_range_iff g.val).mpr g.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def quantumIdentification : Set.range quantum ≃ Set.range representedQuantum where
  toFun t := ⟨t.val,(quantum_range_iff t.val).mp t.property⟩
  invFun t := ⟨t.val,(quantum_range_iff t.val).mpr t.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem reached_geometry_square (s : State) :
    (geometryIdentification ⟨geometry s,s,rfl⟩).val = representedGeometry (recognizedRepresentation s) :=
  geometry_square s

theorem reached_quantum_square (s : State) :
    (quantumIdentification ⟨quantum s,s,rfl⟩).val = representedQuantum (recognizedRepresentation s) :=
  quantum_square s

def q : State → State := Nominal.dephasePhysical

theorem q_matrix (s : State) : Physical.matrix (q s) = dephase (Physical.matrix s) :=
  Nominal.dephase_physical_matrix s

theorem q_idempotent (s : State) : q (q s) = q s := by
  apply Physical.matrix_injective
  rw [q_matrix,q_matrix,dephase_idempotent]

def currentFormed : Set State := Set.range q

theorem current_formed_fixed (s : State) (hs : s ∈ currentFormed) : q s = s := by
  obtain ⟨t,rfl⟩ := hs
  exact q_idempotent t

theorem current_reconstruct_formed (s : State) : q s ∈ currentFormed := ⟨s,rfl⟩

theorem q_retains_actual_readouts (s : State) : quantum (q s) = quantum s ∧ geometry (q s) = geometry s :=
  ⟨ContinuationReadouts.quantum_dephase s,ContinuationReadouts.geometry_dephase s⟩

theorem current_common_refinement : CommonRefinement quantum geometry currentMatrix := by
  refine ⟨fun W => (processQuantum W,processGeometry W),?_⟩
  intro s
  apply Prod.ext
  · simpa only [q,Nominal.dephase_physical_matrix,currentMatrix] using
      ((ContinuationReadouts.quantum_dephase s).symm.trans (quantum_return (q s))).symm
  · simpa only [q,Nominal.dephase_physical_matrix,currentMatrix] using
      ((ContinuationReadouts.geometry_dephase s).symm.trans (geometry_return (q s))).symm

def refinePublic (x : PublicState) : PublicState :=
  x.advance (fun _ => channelProtocol FinalOperations.computationalInstrument.channel) ⟨(0 : Fin 1),()⟩

theorem refine_public_state (x : PublicState) : state (refinePublic x) = q (state x) := rfl

theorem refine_public_raw (x : PublicState) : (refinePublic x).raw = dephase x.raw := by
  rw [refinePublic,PublicState.advance_raw,Nominal.channel_protocol_branch,Nominal.instrument_channel_apply,
    FinalOperations.computational_total]

theorem refine_public_labelled (x : PublicState) :
    ExportedLanding.labelledRepresentation (refinePublic x) =
      ({x.schedule with final := (graft x.schedule.final
        (fun _ => channelProtocol FinalOperations.computationalInstrument.channel))},dephase x.raw) := by
  rw [ExportedLanding.labelledRepresentation,refine_public_raw]
  rfl

theorem actual_weighted_update (s : State) (T : Protocol) (l : Leaves T) :
    weighted (advance s T l) = processWeighted (branch T l (Physical.matrix s)) := by
  rw [weighted_return,advance_return]

theorem actual_geometry_update (s : State) (T : Protocol) (l : Leaves T) :
    geometry (advance s T l) = processGeometry (branch T l (Physical.matrix s)) := by
  rw [geometry_return,advance_return]

theorem actual_quantum_update (s : State) (T : Protocol) (l : Leaves T) :
    quantum (advance s T l) = processQuantum (branch T l (Physical.matrix s)) := by
  rw [quantum_return,advance_return]

theorem actual_witness_update (s : State) (T : Protocol) (l : Leaves T) :
    CalibratedWitness.statistic (advance s T l) =
      (WitnessModel.readout (branch T l (Physical.matrix s))).re := CalibratedWitness.statistic_tree_return s T l

end SixBirdsQGGR.Operational.History.ContinuationAssembly
