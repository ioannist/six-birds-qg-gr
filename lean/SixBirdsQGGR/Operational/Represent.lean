import SixBirdsQGGR.Operational.L0.OriginalRows
import SixBirdsQGGR.Operational.L0.NativeEffects
import SixBirdsQGGR.Operational.L0.CalibrationControls
import SixBirdsQGGR.Operational.L0.DeclaredProtocolCoverage
import SixBirdsQGGR.Operational.L0.DeclaredYAlternative

/-! Final explicit original-row and declared-grammar landing. Every conjunct
is an actual proved construction/return. The scalar/Cauchy/kernel choices
remain declared; supporting arbitrary joint-PSD output comparisons are not
primitive availability assertions. Nominal, complete and event codomains
remain distinct. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.OriginalL0Endpoint
open Process Experiments Experiments.Physical

/-- The native state/effect/composition rules, including the actual minimal
word-generated effect cone, precede geometry matrix recognition. -/
theorem rules_endpoint :
    Module.finrank ℝ Data=4 ∧
    (∀ s : Data,Positive s ↔ ∀ f ∈ NativeEffects.effectCone,0 ≤ f s) ∧
    (∀ C : PointedCone ℝ (Data →ₗ[ℝ] ℝ),NativeEffects.effectCone ≤ C ↔
      ∀ P w o,NativeCone.effect P w o ∈ C) ∧
    (∀ s : Data,∃ p q : Data,p ∈ NativeCone.cone ∧ q ∈ NativeCone.cone ∧ s=p-q) ∧
    (∀ (s : Data) (ψ : Qubit → ℂ),FullConstraints (Ancillary.coefficient s ψ)) :=
  ⟨NativeCone.finite_real_dimension,NativeEffects.dual_admission,
    NativeEffects.effect_cone_minimal,NativeCone.cone_generating,
    OriginalL0Assembly.rules_row_return.2.2.2.2.2⟩

/-- Full curved cone and all normalized completed preparations, with no
finite-table or geometry-PSD admission replacement. -/
theorem cone_endpoint :
    (∀ s : Data,Protocols.WordPositive s ↔ ∀ f ∈ NativeEffects.effectCone,0 ≤ f s) ∧
    (∀ s : Data,(∃ p : CauchyPreparation,evaluateLimit p=s) ↔ Positive s ∧ History.Normalized s) ∧
    Function.Bijective canonicalGeometryRepresentation :=
  ⟨NativeEffects.canonical_word_dual_admission,completed_preparation_exact_range,
    NativeCone.native_state_representation_bijective⟩

/-- The exact finite native readouts separate all canonical states, and the
separate actual continuation calibration reconstructs every event matrix. -/
theorem recognize_endpoint :
    Function.Bijective canonicalGeometryRepresentation ∧
    Wiring.canonicalJacobian.det=1/16 ∧
    (∀ s t : Data,(∀ P w o,NativeCone.effect P w o s=NativeCone.effect P w o t) → s=t) ∧
    (∀ s : State,TomographicInversion.invert s=Physical.matrix s) ∧
    Function.Bijective recognizedRepresentation ∧
    Function.Bijective ContinuationDomains.representTotal :=
  ⟨NativeCone.native_state_representation_bijective,Wiring.canonical_jacobian_det,
    NativeEffects.word_effects_separate,TomographicInversion.inversion_return,
    recognizedRepresentation_bijective,
    ContinuationDomains.represent_total_injective,ContinuationDomains.represent_total_surjective⟩

/-- Actual nominal package and continuation readout/refinement/update return.
The unweighted fixed-order conditional-comb parent is nominal; arbitrary
continuations use the separately defined queried contextual tables. -/
theorem represent_endpoint :
    Function.Bijective Nominal.represent ∧ FullNominalPackage.package.PackageJoin ∧
    (∀ n : Nominal.Carrier,FullNominalPackage.package.ER n=n) ∧
    Packages.CommonRefinement ContinuationReadouts.quantum ContinuationReadouts.geometry currentMatrix ∧
    (∀ s : State,Physical.matrix (ContinuationAssembly.q s)=dephase (Physical.matrix s)) ∧
    (∀ (s : State) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T),
      Physical.matrix (advance s T l)=InstrumentTrees.branch T l (Physical.matrix s) ∧
      ContinuationReadouts.geometry (advance s T l)=
        ContinuationReadouts.processGeometry (InstrumentTrees.branch T l (Physical.matrix s)) ∧
      ContinuationReadouts.quantum (advance s T l)=
        ContinuationReadouts.processQuantum (InstrumentTrees.branch T l (Physical.matrix s)) ∧
      CalibratedWitness.statistic (advance s T l)=
        (WitnessModel.readout (InstrumentTrees.branch T l (Physical.matrix s))).re) :=
  ⟨⟨Nominal.represent_injective,Nominal.represent_surjective⟩,
    FullNominalPackage.package_join,FullNominalPackage.join_identity,
    ContinuationAssembly.current_common_refinement,ContinuationAssembly.q_matrix,
    OriginalL0Assembly.continuation_update_row_return.2⟩

/-- Every supplied finite setting family has one declared finite scalar
alphabet before x, with exact public/hidden labels and full native outputs.
This descriptor coverage does not infer physical availability from recognition. -/
theorem declared_family_endpoint {D : Type*} [Fintype D] {k : ℕ}
    (F : Fin k → InstrumentTrees.Protocol) (x : Fin k) :
    DeclaredFinal.Allowed (DeclaredFinal.familyAlphabet F) (DeclaredFinal.render (F x)) ∧
    DeclaredFinal.compile (DeclaredFinal.render (F x))=F x ∧
    (∀ (n : DeclaredFinal.Leaves (DeclaredFinal.render (F x)))
      (X : CMatrix (D × Final) (D × Final)),
      DeclaredFinal.action (DeclaredFinal.render (F x)) n X=
        ExportedFuture.treeLeaf (F x) (DeclaredFinal.renderLeafEquiv (F x) n) X) ∧
    (∀ X : CMatrix (D × Final) (D × Final),
      Matrix.trace (DeclaredFinal.total (DeclaredFinal.render (F x)) X)=Matrix.trace X) :=
  ⟨DeclaredFinal.family_alphabet_covers F x,DeclaredFinal.compile_render (F x),
    DeclaredFinal.rendered_native_return (F x),DeclaredFinal.native_total_trace _⟩

/-- Original rank controls, including a complete supplied direct-Y alternative;
weak Fin2 parents coincide, while the finite positive alternative fails an
actual native word and has no calibrated density representation. -/
theorem original_controls_endpoint :
    OriginalReadoutControls.zJacobian.rank=1 ∧
    OriginalReadoutControls.zxJacobian.rank=2 ∧
    Wiring.canonicalJacobian.rank=3 ∧
    OriginalReadoutControls.zxyJacobian.rank=3 ∧
    Wiring.unitaryA*Wiring.unitaryB ≠ Wiring.unitaryB*Wiring.unitaryA ∧
    OriginalFailedCarriers.FiniteAdmission Wiring.finiteControl ∧
    ¬ Protocols.WordPositive Wiring.finiteControl ∧
    (∀ c : Qubit,OriginalFailedCarriers.weakGeometrySection.reconstruct c=c ∧
      OriginalFailedCarriers.weakQuantumSection.reconstruct c=c) :=
  ⟨OriginalReadoutControls.z_rank_one,OriginalReadoutControls.zx_rank_two,
    OriginalReadoutControls.contextual_rank_three,OriginalReadoutControls.direct_zxy_rank_three,
    OriginalCalibrationControls.calibration_noncommuting,
    OriginalFailedCarriers.finite_control_admitted,Wiring.finite_control_not_word_positive,
    OriginalFailedCarriers.weak_reconstructions_coincide⟩

end SixBirdsQGGR.Operational.History.OriginalL0Endpoint
