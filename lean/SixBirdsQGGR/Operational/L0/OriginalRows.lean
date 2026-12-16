import SixBirdsQGGR.Operational.Carrier
import SixBirdsQGGR.Operational.Recognize
import SixBirdsQGGR.Operational.L0.BoundaryControls
import SixBirdsQGGR.Operational.L0.ContinuationControls
import SixBirdsQGGR.Operational.HistoryCanonicalControls
import SixBirdsQGGR.Operational.ContinuationRecognitionControls

/-! Explicit source-stage bindings for the four original L0 rows on the
specified independently generated scalar/Cauchy/local-program domains. The
conjunctions below are proved from concrete laws and returns, never input
records whose fields assume a target. Nominal/complete/event/history types and
nominal versus contextual continuation parent codomains remain distinct. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.OriginalL0Assembly
open Process Experiments Experiments.Physical

/-- RULES: a native finite ordered vector/cone object, actual linear event
effects, full scalar test validity, and the explicit higher-order constraints. -/
theorem rules_row_return :
    Module.finrank ℝ Data = 4 ∧
    (∀ s : Data,s ∈ NativeCone.cone ↔ Protocols.WordPositive s) ∧
    (∀ P w o s,s ∈ NativeCone.cone → 0 ≤ NativeCone.effect P w o s) ∧
    (∀ s : Data,∃ p q : Data,p ∈ NativeCone.cone ∧ q ∈ NativeCone.cone ∧ s=p-q) ∧
    (∀ s : Data,ExportedScalar.Valid.{0,0} s ↔ s ∈ NativeCone.cone ∧ History.Normalized s) ∧
    (∀ (s : Data) (ψ : Qubit → ℂ),FullConstraints (Ancillary.coefficient s ψ)) := by
  refine ⟨NativeCone.finite_real_dimension,?_,NativeCone.effect_nonnegative,NativeCone.cone_generating,?_,?_⟩
  · intro s
    exact (Protocols.word_positive_iff s).symm
  · exact ExportedScalar.scalar_valid_iff
  · intro s ψ
    rw [Ancillary.coefficient_return]
    exact switch_full_constraints ψ (History.matrix s)

/-- CONE: curved full-ball recognition is derived from all native words, and
all normalized points are supplied by actual completed procedures. -/
theorem cone_row_return :
    (∀ (s : Data) (_ : History.Normalized s),Protocols.WordPositive s ↔
      Wiring.blochX s ^ 2 + Wiring.blochY s ^ 2 + Wiring.blochZ s ^ 2 ≤ 1) ∧
    (∀ (s : Data) (_ : History.Normalized s),(∃ p : CauchyPreparation,evaluateLimit p=s) ↔
      Wiring.blochX s ^ 2 + Wiring.blochY s ^ 2 + Wiring.blochZ s ^ 2 ≤ 1) ∧
    (∀ s : Data,(∃ p : CauchyPreparation,evaluateLimit p=s) ↔ Positive s ∧ History.Normalized s) ∧
    Function.Bijective canonicalGeometryRepresentation :=
  ⟨Wiring.canonical_word_bloch_ball,Wiring.bloch_preparation_exact_range,
    completed_preparation_exact_range,NativeCone.native_state_representation_bijective⟩

/-- RECOGNIZE: all-word native faithfulness, the actual contextual affine
rank-three determinant, and separate complete/event continuation tomography. -/
theorem recognize_row_return :
    (∀ s t : CanonicalState,
      (∀ P Q w v r f z o,canonicalProbability s P Q w v r f z o =
        canonicalProbability t P Q w v r f z o) ↔ s=t) ∧
    Wiring.canonicalJacobian.det = 1/16 ∧
    Function.Bijective recognizedRepresentation ∧
    Function.Bijective ContinuationDomains.representTotal :=
  ⟨canonical_behaviour_faithful,Wiring.canonical_jacobian_det,
    recognizedRepresentation_bijective,ContinuationDomains.represent_total_injective,
    ContinuationDomains.represent_total_surjective⟩

/-- REPRESENT, nominal part: the total initial-source representation and full
boundary-safe actual package, with identity joint reconstruction. -/
theorem nominal_representation_row_return :
    Function.Bijective Nominal.represent ∧ FullNominalPackage.package.PackageJoin ∧
    (∀ n : Nominal.Carrier,FullNominalPackage.package.ER n=n) ∧
    (∀ n : Nominal.Carrier,n ∈ FullParentSections.quantumFormed →
      FullParentSections.quantumSection.reconstruct n=n) ∧
    (∀ n : Nominal.Carrier,n ∈ FullParentSections.geometryFormed →
      FullParentSections.geometrySection.reconstruct n=n) :=
  ⟨⟨Nominal.represent_injective,Nominal.represent_surjective⟩,FullNominalPackage.package_join,
    FullNominalPackage.join_identity,FullParentSections.quantum_formed_fixed,
    FullParentSections.geometry_formed_fixed⟩

/-- Explicit linear inversion of native probabilities supplies every nominal,
complete continuation and selected-event representation matrix. -/
theorem linear_inversion_row_return :
    (∀ s : State,TomographicInversion.invert s = Physical.matrix s) ∧
    (∀ n : Nominal.Carrier,TomographicInversion.invert n.val = (Nominal.represent n).val) ∧
    (∀ n : ContinuationDomains.TotalCarrier,TomographicInversion.invert n.val =
      (ContinuationDomains.representTotal n).val) ∧
    (∀ x : PublicState,TomographicInversion.labelledInversion x = (x.schedule,x.raw)) :=
  ⟨TomographicInversion.inversion_return,TomographicInversion.nominal_inversion_return,
    TomographicInversion.total_inversion_return,TomographicInversion.labelled_inversion_return⟩

/-- Full nominal reached-parent identifications retain the actual unweighted
conditional combs and all absent-sector zeros. -/
theorem nominal_reached_parent_row_return :
    (∀ n : Nominal.Carrier,(ExportedLanding.geometryIdentification ⟨Nominal.geometry n,n,rfl⟩).val =
      ExportedLanding.processGeometry (Nominal.represent n)) ∧
    (∀ n : Nominal.Carrier,(ExportedLanding.quantumIdentification ⟨Nominal.quantum n,n,rfl⟩).val =
      ExportedLanding.processQuantum (Nominal.represent n)) :=
  ⟨ExportedLanding.geometry_identification_square,ExportedLanding.quantum_identification_square⟩

/-- REPRESENT, continuation readout part: the actual queried/context-normalized
readouts have reached identifications and current q is their native refinement. -/
theorem continuation_readout_row_return :
    (∀ s : State,(ContinuationAssembly.geometryIdentification
      ⟨ContinuationReadouts.geometry s,s,rfl⟩).val =
        ContinuationAssembly.representedGeometry (recognizedRepresentation s)) ∧
    (∀ s : State,(ContinuationAssembly.quantumIdentification
      ⟨ContinuationReadouts.quantum s,s,rfl⟩).val =
        ContinuationAssembly.representedQuantum (recognizedRepresentation s)) ∧
    Packages.CommonRefinement ContinuationReadouts.quantum ContinuationReadouts.geometry currentMatrix ∧
    (∀ s : State,Physical.matrix (ContinuationAssembly.q s) = dephase (Physical.matrix s)) ∧
    (∀ s : State,s ∈ ContinuationAssembly.currentFormed → ContinuationAssembly.q s=s) :=
  ⟨ContinuationAssembly.reached_geometry_square,ContinuationAssembly.reached_quantum_square,
    ContinuationAssembly.current_common_refinement,ContinuationAssembly.q_matrix,
    ContinuationAssembly.current_formed_fixed⟩

/-- REPRESENT, lawful update part: complete updates stay on the actual total
carrier; reported outcomes update the actual event carrier and retain labels. -/
theorem continuation_update_row_return :
    (∀ (s : ContinuationDomains.TotalCarrier) (u : List (KrausChannel Final)),
      (ContinuationDomains.representTotal (ContinuationDomains.wordUpdate s u)).val =
        Continuation.run (ContinuationDomains.representTotal s).val u) ∧
    (∀ (s : State) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T),
      Physical.matrix (advance s T l) = InstrumentTrees.branch T l (Physical.matrix s) ∧
      ContinuationReadouts.geometry (advance s T l) =
        ContinuationReadouts.processGeometry (InstrumentTrees.branch T l (Physical.matrix s)) ∧
      ContinuationReadouts.quantum (advance s T l) =
        ContinuationReadouts.processQuantum (InstrumentTrees.branch T l (Physical.matrix s)) ∧
      CalibratedWitness.statistic (advance s T l) =
        (WitnessModel.readout (InstrumentTrees.branch T l (Physical.matrix s))).re) := by
  refine ⟨ContinuationDomains.complete_word_square,?_⟩
  intro s T l
  exact ⟨advance_return s T l,ContinuationAssembly.actual_geometry_update s T l,
    ContinuationAssembly.actual_quantum_update s T l,ContinuationAssembly.actual_witness_update s T l⟩

/-- Scope control: ordinary schedule metadata stays on retained histories;
normalized selected-state and global boundary Cartesian claims are rejected. -/
theorem scope_controls :
    (∀ p : Experiments.Preparation,¬ Packages.FactorsOnImage state PublicState.schedule) ∧
    ¬ (∀ n m : Nominal.Carrier,∃ p : Nominal.Carrier,Nominal.quantum p=Nominal.quantum n ∧
      Nominal.geometry p=Nominal.geometry m) ∧
    ¬ Continuation.Reachable (InstrumentTrees.branch InstrumentBranchObservability.computationalTree
      ⟨(0 : Qubit),()⟩ WitnessModel.coherent) ∧
    ¬ Packages.FactorsOnImage ContinuationReadouts.geometry (fun s =>
      ContinuationReadouts.geometry (advance s InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf) 0) :=
  ⟨raw_schedule_not_physical_factor,FullParentSections.full_cartesian_parent_preparation_fails,
    by
      change ¬ Continuation.Reachable (InstrumentTrees.branch
        (.step FinalOperations.computationalInstrument (fun _ => .stop)) ⟨(0 : Qubit),()⟩ WitnessModel.coherent)
      rw [InstrumentTrees.branch_step,InstrumentTrees.branch_stop]
      exact RecognitionControls.selected_not_complete,
    ContinuationReadouts.recombined_geometry_not_current_parent_factor⟩

/-- Original recognition controls remain explicit and are not repaired by an
arbitrary matrix section of the incomplete finite readout. -/
theorem recognition_controls :
    ¬ (∀ s t : Data,Positive s → Positive t → History.Normalized s → History.Normalized t →
      Wiring.zReadout s=Wiring.zReadout t → Wiring.xReadout s=Wiring.xReadout t → s=t) ∧
    ¬ Protocols.WordPositive Wiring.finiteControl ∧
    ¬ (∃ p : CauchyPreparation,evaluateLimit p=Wiring.finiteControl) :=
  ⟨Wiring.identity_readouts_not_faithful,Wiring.finite_control_not_word_positive,
    Wiring.finite_control_not_preparable⟩

/-- The source-independent strict certificate is retained at its actual
positive nominal type; it is not asserted for the full-boundary package. -/
theorem positive_strict_regime_return : Nominal.Join.Funded.candidate.Certificate :=
  OriginalStrictWitness.original_strict_certificate

end SixBirdsQGGR.Operational.History.OriginalL0Assembly
