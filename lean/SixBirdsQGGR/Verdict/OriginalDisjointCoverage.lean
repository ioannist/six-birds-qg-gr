import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalDisjointControl

/-! Original V2.V.ROWS residual-model classification. The unchanged disjoint
model has opposite parent split pairs, no same-M JOIN adapter, and no foreclosure
certificate. The original positive-Newton observation excludes every compatible
null description. These independent facts return the exact ordered primary
report, without altering the model universe or assuming coverage. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical Topology
namespace SixBirdsQGGR.Verdict.OriginalDisjointCoverage
open Process Mediation Packages ConcreteSemantics FixedMediatorWords
open OriginalDisjointControl

theorem quantum_actual (p : Preparation model) :
    quantum model (actualState model p)=
      (PositiveBusBridge.cz*p.val.matter.matrix*PositiveBusBridge.czᴴ,
        (fun c => Process.branch p.val.target c),deltaD model.spectral) := by
  apply Prod.ext (native_matter p.val)
  apply Prod.ext
  swap
  · rfl
  funext c
  change conditionalComb (switch p.val.target
    (FrozenCarrier.orderControl core p.val).matrix) c=_
  rw [control_matrix]
  apply conditionalComb_switch_nonzero _ p.val.target_normalized
  intro hz
  have hp := control_positive c
  rw [hz] at hp
  exact (lt_irrefl 0) hp

theorem geometry_actual (p : Preparation model) :
    geometry model (actualState model p)=
      (.inl (fun c => (p.val.mediator.matrix c c).re),
        (fun c => control.matrix c c),model.force.potential,deltaN model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => ((FrozenCarrier.mediatorOutput core p.val).matrix c c).re)=_
    rw [native_mediator]
    rfl
  · apply Prod.ext
    swap
    · rfl
    funext c
    change sectorWeight (switch p.val.target
      (FrozenCarrier.orderControl core p.val).matrix) c=_
    rw [sectorWeight_switch _ p.val.target_normalized,control_matrix]

def prepared (rho : Density Classification.Path) (sigma : Density Process.Qubit) : State model :=
  actualState model (preparation rho (Parents.basisTarget 0)
    (Parents.basisTarget_normalized 0) sigma)

theorem prepared_quantum (rho : Density Classification.Path) (sigma : Density Process.Qubit) :
    quantum model (prepared rho sigma)=
      (PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ,
        (fun c => Process.branch (Parents.basisTarget 0) c),deltaD model.spectral) :=
  quantum_actual _

theorem prepared_geometry (rho : Density Classification.Path) (sigma : Density Process.Qubit) :
    geometry model (prepared rho sigma)=
      (.inl (fun c => (sigma.matrix c c).re),(fun c => control.matrix c c),
        model.force.potential,deltaN model.spectral) := geometry_actual _

/-- The native mediator can vary independently of the whole quantum parent. -/
theorem quantum_fibre_split : SplitPair (quantum model) (geometry model) := by
  refine ⟨prepared (Density.basis (0,0)) (Density.basis 0),
    prepared (Density.basis (0,0)) (Density.basis 1),?_,?_⟩
  · rw [prepared_quantum,prepared_quantum]
  · intro h
    rw [prepared_geometry,prepared_geometry] at h
    have he := congrArg (fun g : GValue model => g.1) h
    have hm := congrFun (Sum.inl.inj he) (0 : Process.Qubit)
    norm_num [Density.basis_matrix,Matrix.single_apply] at hm

/-- Native matter can vary independently of the whole geometric parent. -/
theorem geometry_fibre_split : SplitPair (geometry model) (quantum model) := by
  refine ⟨prepared (Density.basis (0,0)) (Density.basis 0),
    prepared (Density.basis (1,0)) (Density.basis 0),?_,?_⟩
  · rw [prepared_geometry,prepared_geometry]
  · intro h
    rw [prepared_quantum,prepared_quantum] at h
    have he := congrArg (fun q : QValue => q.1 (0,0) (0,0)) h
    norm_num [PositiveBusBridge.cz,RetainedQubitFamilies.phaseSign,Matrix.diagonal_mul,
      Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Density.basis_matrix,
      Matrix.single_apply] at he

theorem no_ShadowQ : ¬ShadowQPredicate model :=
  fun h => (not_factorsOnImage_iff_split _ _).mpr quantum_fibre_split h.1

theorem no_ShadowG : ¬ShadowGPredicate model :=
  fun h => (not_factorsOnImage_iff_split _ _).mpr geometry_fibre_split h.1

/-- The SAME accepted strict witness is compatible for every comparator.
The coordinate selects a classicality test; compatibility does not assert it. -/
theorem same_M_lawful_compatible (kappa : Comparator) :
    LawfulCompatible (row kappa) OriginalTOPlusCore.model :=
  ⟨OriginalTOPlusCore.actual_compatible,OriginalTOPlusCore.JoinReturn.package,
    OriginalTOPlusCore.JoinReturn.actual_BaseLawful⟩

theorem no_foreclosure (kappa : Comparator) : ¬ForeclosurePredicate (row kappa) := by
  intro h
  exact refinementFamily.lawful_witness_refutes_obstruction OriginalTOPlusCore.model
    OriginalTOPlusCore.actual_within_original_family (same_M_lawful_compatible kappa) h.1

theorem all_labels_fail (kappa : Comparator) (ell : Label) :
    ¬certificate (row kappa) ell model := by
  cases ell with
  | shadowQ => exact no_ShadowQ
  | shadowG => exact no_ShadowG
  | join => exact actual_not_JOIN
  | foreclosure => exact no_foreclosure kappa

theorem actual_unclassified (kappa : Comparator) :
    model∈B (row kappa) ∧ ∀ ell,¬certificate (row kappa) ell model :=
  ⟨actual_compatible kappa,all_labels_fail kappa⟩

theorem actual_not_covered (kappa : Comparator) : ¬semantics.Covered (row kappa) := by
  intro h
  obtain ⟨ell,hell⟩ := h model (actual_compatible kappa)
  exact all_labels_fail kappa ell hell

theorem actual_unclassified_secondary (kappa : Comparator) :
    semantics.SecondaryFlag (row kappa) .unclassifiedModel := actual_not_covered kappa

/-- Independent source law: zero Newton coupling gives a locally constant
potential at its positive separation, hence exactly zero measured force. -/
theorem zero_coupling_force (m : Model) (hN : NewtonSourceLaw m.force)
    (hzero : m.force.coupling=0) : forceSignal m=0 := by
  have hp : ∀ᶠ r in 𝓝 m.force.separation,m.force.potential r=0 := by
    filter_upwards [Ioi_mem_nhds hN.2.2.2.1] with r hr
    rw [hN.2.2.2.2.2 r hr,hzero]
    ring
  have hd : HasDerivAt m.force.potential 0 m.force.separation :=
    (hasDerivAt_const m.force.separation (0 : ℝ)).congr_of_eventuallyEq hp
  change |deriv m.force.potential m.force.separation|/m.force.forceUnit=0
  rw [hd.deriv,abs_zero,zero_div]

/-- No compatible null alternative can hide ahead of the coverage failure
in the reporting priority: every compatible member has actual MED+. -/
theorem actual_no_null_compatible (kappa : Comparator) :
    ¬semantics.NullCompatible (row kappa) := by
  rintro ⟨_,m,hm,hnull⟩
  have hn : NewtonSourceLaw m.force := hm.2.1.2.1
  have hf : (1/40 : ℝ)+1/1000 < forceSignal m := hm.2.2.1
  rw [zero_coupling_force m hn hnull.1] at hf
  norm_num at hf

theorem actual_primary_unclassified (kappa : Comparator) :
    semantics.Primary (row kappa) (.undetermined .unclassifiedModel) :=
  ⟨⟨model,actual_compatible kappa⟩,actual_no_null_compatible kappa,actual_not_covered kappa⟩

theorem actual_report_unclassified (kappa : Comparator) :
    semantics.report (row kappa)=.undetermined .unclassifiedModel :=
  (semantics.report_eq_iff _ _).mpr (actual_primary_unclassified kappa)

theorem original_disjoint_coverage_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ (∀ ell,¬certificate (row kappa) ell model) ∧
    ¬semantics.Covered (row kappa) ∧ ¬semantics.NullCompatible (row kappa) ∧
    semantics.report (row kappa)=.undetermined .unclassifiedModel :=
  ⟨actual_compatible kappa,all_labels_fail kappa,actual_not_covered kappa,
    actual_no_null_compatible kappa,actual_report_unclassified kappa⟩
end SixBirdsQGGR.Verdict.OriginalDisjointCoverage
end
