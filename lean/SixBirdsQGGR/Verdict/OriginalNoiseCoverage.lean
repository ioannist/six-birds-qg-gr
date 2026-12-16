import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative
import SixBirdsQGGR.Verdict.SemanticsClosure
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! P6240 source-only original CQ+ noise residual and exact ordered report.
The native core, full preparation carrier, fixed biased diagonal mediator,
protocols, source and observations are those of OriginalNoiseAlternative.
Only its Born menu is erased to construct the residual compatible model.
The distinct named gravitational-hybrid descent is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical Topology
namespace SixBirdsQGGR.Verdict.OriginalNoiseCoverage
open Process Mediation Packages ConcreteSemantics FixedMediatorWords
open OriginalNoiseAlternative

/-! The spectral-only update changes constant parent coordinates, not the
actual raw reached states. Resetting that constant recovers the old Q map.
These concrete equations earn the transport; no lawfulness is assumed. -/
def resetQuantum (q : QValue) : QValue :=
  (q.1,q.2.1,deltaD OriginalClassicalMediator.model.spectral)

theorem reset_quantum (j : State model) :
    resetQuantum (quantum model j)=quantum OriginalClassicalMediator.model j := rfl

theorem quantum_injective : Function.Injective (quantum model) := by
  intro j k h
  apply OriginalClassicalMediator.quantum_injective
  exact (reset_quantum j).symm.trans ((congrArg resetQuantum h).trans (reset_quantum k))

def geometryValue : GValue model :=
  (.inl (fun c => (OriginalClassicalMediator.sigma.matrix c c).re),
    (fun c => OriginalClassicalMediator.sigma.matrix c c),
    model.force.potential,deltaN model.spectral)

theorem geometry_constant (j : State model) : geometry model j=geometryValue := by
  have h := OriginalClassicalMediator.geometry_constant j
  apply Prod.ext
  · have hf := congrArg (fun g : GValue OriginalClassicalMediator.model => g.1) h
    exact hf
  apply Prod.ext
  · have hs := congrArg (fun g : GValue OriginalClassicalMediator.model => g.2.1) h
    exact hs
  · rfl

/-- The accepted native Q split survives the actual spectral update: resetting
the fixed spectral coordinate would otherwise collapse its old Q split. -/
theorem actual_quantum_split : ∃ j k : State model,quantum model j≠quantum model k := by
  obtain ⟨j,k,_hg,hq⟩ := OriginalClassicalMediator.actual_geometry_fibre_split
  refine ⟨j,k,?_⟩
  intro h
  exact hq ((reset_quantum j).symm.trans ((congrArg resetQuantum h).trans (reset_quantum k)))

/-! Reuse the accepted native formed sets, represented-state section, identity
update alphabet, dephasing route, declared regime and audit entry. Reconstruct
the two parent sections against the changed actual parent maps. -/
def liftA (v : Set.range (quantum model)) : State model := Classical.choose v.property
def liftB (_ : Set.range (geometry model)) : State model := OriginalClassicalMediator.baseState

theorem liftA_section (v : Set.range (quantum model)) : quantum model (liftA v)=v.val :=
  Classical.choose_spec v.property

theorem liftB_section (v : Set.range (geometry model)) : geometry model (liftB v)=v.val := by
  obtain ⟨j,hj⟩ := v.property
  exact (geometry_constant _).trans ((geometry_constant j).symm.trans hj)

theorem liftA_fixes (j : State model) (_hj : j∈formedA model) :
    liftA ⟨quantum model j,j,rfl⟩=j := quantum_injective (liftA_section _)

theorem liftB_fixes (j : State model) (hj : j∈formedB model) :
    liftB ⟨geometry model j,j,rfl⟩=j := (OriginalClassicalMediator.formedB_unique j hj).symm

/-- The SAME native package data, with its parent maps and sections rebuilt
for the real noise source. No new carrier or independently selected core. -/
def package : Package model := {OriginalClassicalMediator.package with
  laws := {
    qU := represented model, interpretA := id, observeA := quantum model,
    interpretB := id, observeB := geometry model,
    πA := quantumObject model, πB := geometryObject model,
    routeUA := dephaseObject model, routeUB := dephaseObject model,
    routeA := id, routeB := id, claimA := Sum.inl, claimB := Sum.inr,
    statusA := quantumAnswer, statusB := geometryAnswer model, statusU := claimAnswer model,
    translateA := fun f => f ∘ quantum model, translateB := fun f => f ∘ geometry model,
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j),
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ x y,(Sum.inl x : Claim model)≠Sum.inr y),
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB }

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact fun j => (OriginalClassicalMediator.represented_dephased j).symm

theorem package_sections : package.Sections :=
  ⟨liftA_section,liftB_section,OriginalClassicalMediator.liftR_section⟩

theorem package_ER (j : State model) : package.ER j=j :=
  OriginalClassicalMediator.package_ER j

theorem package_formed : package.Formed :=
  ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩

theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro x y h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩

theorem package_routes : package.ProtocolRoutes := OriginalClassicalMediator.package_routes

theorem package_declared : package.Declared := OriginalClassicalMediator.package_declared

theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,
    package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

theorem actual_lawful_compatible (kappa : Comparator) : LawfulCompatible (row kappa) model :=
  ⟨actual_compatible kappa,package,actual_BaseLawful⟩

theorem actual_not_foreclosure (kappa : Comparator) : ¬ForeclosurePredicate (row kappa) :=
  Closure.not_foreclosure_of_member _ model actual_within_original_family (actual_lawful_compatible kappa)

/-! The menu-erasure law retains every raw source/core field and the full
preparation domain. Its nonrecognition law is applicable by the earned Q split.
The resulting witness fails every semantic label, without asserting V is empty. -/
def unclassifiedModel : Model := Closure.eraseMenu model

theorem actual_preparation_space : Preparation unclassifiedModel=Preparation model :=
  Closure.eraseMenu_preparation model

theorem actual_state_space : State unclassifiedModel=State model := Closure.eraseMenu_state model

theorem actual_full_readouts_unchanged (j : State model) :
    (Closure.eraseMenuStateEquiv model j).val=j.val ∧
    quantum unclassifiedModel (Closure.eraseMenuStateEquiv model j)=quantum model j ∧
    geometry unclassifiedModel (Closure.eraseMenuStateEquiv model j)=geometry model j :=
  ⟨rfl,Closure.eraseMenu_quantum model j,Closure.eraseMenu_geometry model j⟩

theorem actual_residual_compatible (kappa : Comparator) : unclassifiedModel∈B (row kappa) :=
  Closure.eraseMenu_mem_B _ model (actual_compatible kappa)

theorem actual_nonempty (kappa : Comparator) : semantics.RowNonempty (row kappa) :=
  ⟨unclassifiedModel,actual_residual_compatible kappa⟩

theorem actual_not_recognizesQuantum : ¬RecognizesQuantum unclassifiedModel :=
  Closure.eraseMenu_not_recognizesQuantum model actual_quantum_split

theorem actual_all_labels_fail (kappa : Comparator) :
    ∀ ell : Label,¬certificate (row kappa) ell unclassifiedModel :=
  Closure.all_labels_fail_of_no_recognition _ _ actual_not_recognizesQuantum (actual_not_foreclosure kappa)

theorem actual_unclassified (kappa : Comparator) :
    unclassifiedModel∈B (row kappa) ∧ ∀ ell,¬certificate (row kappa) ell unclassifiedModel :=
  ⟨actual_residual_compatible kappa,actual_all_labels_fail kappa⟩

theorem actual_not_covered (kappa : Comparator) : ¬semantics.Covered (row kappa) :=
  Closure.not_covered_of_nondegenerate _ model (actual_compatible kappa)
    actual_quantum_split (actual_not_foreclosure kappa)

theorem actual_unclassified_secondary (kappa : Comparator) :
    semantics.SecondaryFlag (row kappa) .unclassifiedModel := actual_not_covered kappa

/-- MED+ and the independently earned Newton law forbid an earlier compatible
zero-coupling/null description. This is not an inference from MED- to zero. -/
theorem actual_no_null_compatible (kappa : Comparator) : ¬semantics.NullCompatible (row kappa) := by
  rintro ⟨_,m,hm,hnull⟩
  have hn : NewtonSourceLaw m.force := hm.2.1.2.1
  have hf : (1/40 : ℝ)+1/1000<forceSignal m := hm.2.2.1
  rw [OriginalDisjointCoverage.zero_coupling_force m hn hnull.1] at hf
  norm_num at hf

theorem actual_primary_unclassified (kappa : Comparator) :
    semantics.Primary (row kappa) (.undetermined .unclassifiedModel) :=
  ⟨actual_nonempty kappa,
    actual_no_null_compatible kappa,actual_not_covered kappa⟩

theorem actual_report_unclassified (kappa : Comparator) :
    semantics.report (row kappa)=.undetermined .unclassifiedModel :=
  (semantics.report_eq_iff _ _).mpr (actual_primary_unclassified kappa)

/-- Actual nonzero otherNoise source, observations, original family/horizon
and full parent readouts survive. The residual does not need a lawful package;
the original noise model supplies the lawful member refuting foreclosure. -/
theorem original_noise_coverage_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ LawfulCompatible (row kappa) model ∧
    refinementFamily.Within model ∧ ¬ForeclosurePredicate (row kappa) ∧
    unclassifiedModel∈B (row kappa) ∧
    unclassifiedModel.spectral=model.spectral ∧
    unclassifiedModel.spectral.source=.otherNoise ∧
    SpectralLaw unclassifiedModel.spectral ∧
    unclassifiedModel.spectral.classicalForce (1:ℝ) 0≠0 ∧
    predictedPSD unclassifiedModel.spectral HybridSpectralTest.testedFrequency=3/100000000 ∧
    forceSignal unclassifiedModel=1 ∧ entanglementSignal unclassifiedModel=0 ∧
    temporalCompatible .neg unclassifiedModel ∧
    refinementFamily.Within unclassifiedModel ∧
    (∀ ell,¬certificate (row kappa) ell unclassifiedModel) ∧
    ¬semantics.Covered (row kappa) ∧ ¬semantics.NullCompatible (row kappa) ∧
    semantics.report (row kappa)=.undetermined .unclassifiedModel := by
  refine ⟨actual_compatible kappa,actual_lawful_compatible kappa,actual_within_original_family,
    actual_not_foreclosure kappa,actual_residual_compatible kappa,rfl,rfl,
    Noise.actual_spectral_law,Noise.actual_nonzero_source,Noise.tested_signal,
    actual_force,actual_GIE,?_,?_,actual_all_labels_fail kappa,
    actual_not_covered kappa,actual_no_null_compatible kappa,actual_report_unclassified kappa⟩
  · exact (Closure.interface_temporal_compatible .neg model model.domain []).mpr actual_TO
  · refine ⟨actual_within_original_family.1,?_⟩
    have hs := actual_within_original_family.2
    change modelSize unclassifiedModel≤horizon
    have hsize : modelSize unclassifiedModel≤ modelSize model := by
      change model.core.mediatorSize+model.core.primitiveCount+model.core.word.length+
        model.temporalWord.length+model.contextCount+0≤
        model.core.mediatorSize+model.core.primitiveCount+model.core.word.length+
        model.temporalWord.length+model.contextCount+model.menu.length
      omega
    exact hsize.trans hs

end SixBirdsQGGR.Verdict.OriginalNoiseCoverage
end
