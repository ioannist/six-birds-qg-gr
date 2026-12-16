import SixBirdsQGGR.Continuum.CoupledStageFamily
import SixBirdsQGGR.Continuum.ControlBalancing
import SixBirdsQGGR.Continuum.PhysicalMixedJetPayload
import SixBirdsQGGR.Continuum.NominalBoundedQueryTable
import SixBirdsQGGR.Continuum.GrowingFinalDynamics
import SixBirdsQGGR.Continuum.GenericCompactWitness


/-! Independently admitted original interior family. No payload/target/error
conclusion is an admission field. SOURCE ONLY; owning imports remain Root's duty. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise Topology
namespace SixBirdsQGGR.Continuum.InteriorFamilyAdmission
open ActualCorrelatedStages

def centeredSet : Set Witness := {B | control 0 (B.val 0) = half.matrix}
abbrev CenteredWitness := {B : Witness // B ∈ centeredSet}
abbrev Family (delta : ℝ) := D3AnalyticJets.Point delta × CenteredWitness

theorem centeredSet_closed : IsClosed centeredSet :=
  isClosed_eq (CoupledStageFamily.control0_continuous.comp continuous_subtype_val)
    continuous_const

instance centeredCompactSpace : CompactSpace CenteredWitness :=
  isCompact_iff_compactSpace.mp
    (isCompact_univ.of_isClosed_subset centeredSet_closed (Set.subset_univ _))

theorem centered_property (B : CenteredWitness) : ControlBalancing.Centered B.val.val :=
  ⟨B.val.property,B.property⟩

theorem family_nonempty (delta : ℝ) (hu : delta ≤ 1/2) : Nonempty (Family delta) := by
  obtain ⟨z,hz⟩ := D3AnalyticJets.box_nonempty delta hu
  exact ⟨(⟨z,hz⟩,⟨⟨fun n => (noise n).matrix,noise_compatible⟩,noise_control 0⟩)⟩

theorem q_interior {delta : ℝ} (hd : 0 < delta) (z : D3AnalyticJets.Point delta) :
    0 < z.val.2 ∧ z.val.2 < 1 :=
  ⟨(D3AnalyticJets.point_chart hd z).2.2.1,(D3AnalyticJets.point_chart hd z).2.2.2⟩

theorem qDiagonal_eq_affineControl (q : ℝ) :
    ControlBalancing.qDiagonal q = CoupledStageFamily.affineControl q := by
  ext i j
  dsimp only [ControlBalancing.qDiagonal,CoupledStageFamily.affineControl]
  simp only [Matrix.diagonal_apply]
  dsimp only [ControlBalancing.mass]
  fin_cases i <;> fin_cases j <;> norm_num

def toJoint {delta : ℝ} (hd : 0 < delta) (x : Family delta) : CoupledStageFamily.Joint delta :=
  let h := ControlBalancing.balance_mem (q_interior hd x.1) x.2.val.val (centered_property x.2)
  ⟨(x.1.val,ControlBalancing.balance x.1.val.2 x.2.val.val),x.1.property,h.1,
    h.2.trans (qDiagonal_eq_affineControl x.1.val.2)⟩

def fromJoint {delta : ℝ} (hd : 0 < delta) (x : CoupledStageFamily.Joint delta) : Family delta :=
  let h := ControlBalancing.unbalance_mem (q_interior hd (CoupledStageFamily.parameter x))
    x.val.2 ⟨x.property.2.1,x.property.2.2.trans (qDiagonal_eq_affineControl x.val.1.2).symm⟩
  (CoupledStageFamily.parameter x,
    ⟨⟨ControlBalancing.unbalance x.val.1.2 x.val.2,h.1⟩,h.2⟩)

theorem toJoint_fromJoint {delta : ℝ} (hd : 0 < delta)
    (x : CoupledStageFamily.Joint delta) : toJoint hd (fromJoint hd x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact ControlBalancing.balance_unbalance (q_interior hd (CoupledStageFamily.parameter x)) _

theorem fromJoint_toJoint {delta : ℝ} (hd : 0 < delta) (x : Family delta) :
    fromJoint hd (toJoint hd x) = x := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    apply Subtype.ext
    exact ControlBalancing.unbalance_balance (q_interior hd x.1) _

def jointEquiv (delta : ℝ) (hd : 0 < delta) : Family delta ≃ CoupledStageFamily.Joint delta where
  toFun := toJoint hd
  invFun := fromJoint hd
  left_inv := fromJoint_toJoint hd
  right_inv := toJoint_fromJoint hd

theorem toJoint_parameter {delta : ℝ} (hd : 0 < delta) (x : Family delta) :
    CoupledStageFamily.parameter (toJoint hd x) = x.1 := rfl

/-! Finite centered admission is a constitutive predicate on GIVEN matrices. -/
abbrev CenteredPrefix (N : ℕ) := {B : CoupledStageFamily.PrefixMatrices N //
  CoupledStageFamily.lawfulPrefix N B ∧ control 0 (B ⟨0,by omega⟩) = half.matrix}
abbrev FiniteFamily (delta : ℝ) (N : ℕ) := D3AnalyticJets.Point delta × CenteredPrefix N

def projectCentered (N : ℕ) (B : CenteredWitness) : CenteredPrefix N :=
  ⟨fun i => B.val.val i.val,
    ⟨fun i => B.val.property.1 i.val,fun i => B.val.property.2 i.val⟩,B.property⟩

def extendCentered {N : ℕ} (B : CenteredPrefix N) : CenteredWitness :=
  ⟨⟨fun n => (CoupledStageFamily.extendDensity N B.val B.property.1 n).matrix,
    CoupledStageFamily.extend_compatible N B.val B.property.1⟩,B.property.2⟩

theorem extendCentered_exact {N : ℕ} (B : CenteredPrefix N) (n : ℕ) (hn : n ≤ N) :
    (extendCentered B).val.val n = B.val ⟨n,by omega⟩ :=
  CoupledStageFamily.extend_exact N B.val B.property.1 n hn

theorem projectCentered_extend {N : ℕ} (B : CenteredPrefix N) :
    projectCentered N (extendCentered B) = B := by
  apply Subtype.ext
  funext i
  exact extendCentered_exact B i.val (by omega)

def project (delta : ℝ) (N : ℕ) (x : Family delta) : FiniteFamily delta N :=
  (x.1,projectCentered N x.2)

def extend {delta : ℝ} {N : ℕ} (u : FiniteFamily delta N) : Family delta :=
  (u.1,extendCentered u.2)

theorem project_extend {delta : ℝ} {N : ℕ} (u : FiniteFamily delta N) :
    project delta N (extend u) = u :=
  Prod.ext rfl (projectCentered_extend u.2)

theorem finite_centered_surjective (delta : ℝ) (N : ℕ) : Function.Surjective (project delta N) :=
  fun u => ⟨extend u,project_extend u⟩

theorem projectCentered_continuous (N : ℕ) : Continuous (projectCentered N) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply i.val).comp
    (continuous_subtype_val.comp continuous_subtype_val)

theorem project_continuous (delta : ℝ) (N : ℕ) : Continuous (project delta N) :=
  continuous_fst.prodMk ((projectCentered_continuous N).comp continuous_snd)

theorem finite_family_compact (delta : ℝ) (N : ℕ) : CompactSpace (FiniteFamily delta N) := by
  apply isCompact_univ_iff.mp
  have h := isCompact_range (project_continuous delta N)
  rw [Set.range_eq_univ.mpr (finite_centered_surjective delta N)] at h
  exact h

theorem all_original_prefixes_covered {delta : ℝ} (hd : 0 < delta) (N : ℕ)
    (u : CoupledStageFamily.FiniteStage delta N) :
    ∃ x : Family delta, CoupledStageFamily.project N (toJoint hd x) = u := by
  refine ⟨fromJoint hd (CoupledStageFamily.extend u),?_⟩
  rw [toJoint_fromJoint]
  exact CoupledStageFamily.project_extend u

def compare {delta : ℝ} {N K : ℕ} (h : N ≤ K) (u : FiniteFamily delta K) :
    FiniteFamily delta N :=
  (u.1,⟨fun i => u.2.val ⟨i.val,by omega⟩,
    ⟨fun i => u.2.property.1.1 _,fun i => u.2.property.1.2 ⟨i.val,by omega⟩⟩,
    u.2.property.2⟩)

theorem projections_commute {delta : ℝ} {N K : ℕ} (h : N ≤ K) (x : Family delta) :
    compare h (project delta K x) = project delta N x := rfl

theorem centered_prefix_balance_commutes {delta : ℝ} (N : ℕ) (x : Family delta)
    (i : Fin (N+1)) :
    ControlBalancing.stage i.val (ControlBalancing.amplitude x.1.val.2)
      ((projectCentered N x.2).val i) =
    ControlBalancing.balance x.1.val.2 x.2.val.val i.val := rfl

theorem centered_prefix_unbalance_commutes {delta : ℝ} (hd : 0 < delta)
    (x : CoupledStageFamily.Joint delta) (N : ℕ) (i : Fin (N+1)) :
    (projectCentered N (fromJoint hd x).2).val i =
      ControlBalancing.stage i.val (ControlBalancing.inverseAmplitude x.val.1.2)
        ((CoupledStageFamily.project N x).val.2 i) := rfl

end SixBirdsQGGR.Continuum.InteriorFamilyAdmission


/-! A concrete, independently admitted interior C1 application. Prospective
owning imports and actual checking remain Root's duties. This source does not
declare the family invariant under additional Final preprocessing. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise Topology ContDiff
namespace SixBirdsQGGR.Continuum.InteriorFamilyApplication
open Filter ActualCorrelatedStages InteriorFamilyAdmission Process

abbrev D3Matrix := CMatrix (D3CountingMatter.Physical × D3CountingMatter.Physical)
  (D3CountingMatter.Physical × D3CountingMatter.Physical)
abbrev AreaMatrix := CMatrix D3CountingMatter.Logical D3CountingMatter.Logical
abbrev NativeData := CMatrix Wire Wire × (CMatrix Qubit Qubit × (Qubit → ℂ))
abbrev D3Data := D3Matrix × (AreaMatrix × (D3AnalyticJets.Values × ((Qubit → ℝ) × ℝ)))
def BaseData := D3AnalyticJets.Parameter × (NominalBoundedQueryTable.Table × (NativeData × D3Data))
def VariableData := StrongMatrices × (GrowingEncodedPhysicalAnalytic.PhysicalStrong ×
  (D3AnalyticJets.StrongJets × PhysicalMixedJetPayload.StrongJets))
def Comparison := BaseData × VariableData

/- Owned canonical caches for the EXISTING comparison norm and uniformity.
All registrations are local to this application; no scalar/metric is replaced. -/
def comparisonSourceNormedGroup : NormedAddCommGroup StrongMatrices := inferInstance
attribute [local instance] comparisonSourceNormedGroup

def comparisonSourceRealModule : Module ℝ StrongMatrices := inferInstance
attribute [local instance] comparisonSourceRealModule

def comparisonSourceRealSpace : NormedSpace ℝ StrongMatrices := inferInstance
attribute [local instance] comparisonSourceRealSpace

theorem comparisonSourceComplete : CompleteSpace StrongMatrices :=
  lp.completeSpace (E := fun n => CMatrix (Source n) (Source n)) (p := (1 : ENNReal))
attribute [local instance] comparisonSourceComplete

def comparisonPhysicalNormedGroup :
    NormedAddCommGroup GrowingEncodedPhysicalAnalytic.PhysicalStrong :=
  PhysicalMixedJetPayload.physicalStrongNormedGroup
attribute [local instance] comparisonPhysicalNormedGroup

def comparisonPhysicalRealModule :
    Module ℝ GrowingEncodedPhysicalAnalytic.PhysicalStrong :=
  PhysicalMixedJetPayload.physicalStrongRealModule
attribute [local instance] comparisonPhysicalRealModule

def comparisonPhysicalRealSpace :
    NormedSpace ℝ GrowingEncodedPhysicalAnalytic.PhysicalStrong :=
  PhysicalMixedJetPayload.physicalStrongRealSpace
attribute [local instance] comparisonPhysicalRealSpace

theorem comparisonPhysicalComplete :
    CompleteSpace GrowingEncodedPhysicalAnalytic.PhysicalStrong :=
  lp.completeSpace (E := fun n =>
    CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
      (GrowingEncodedPhysicalAnalytic.PhysicalStage n)) (p := (1 : ENNReal))
attribute [local instance] comparisonPhysicalComplete

def comparisonPhysicalJetNormedGroup (k : ℕ) :
    NormedAddCommGroup (PhysicalMixedJetPayload.Jet k) :=
  PhysicalMixedJetPayload.jetNormedGroup k
attribute [local instance] comparisonPhysicalJetNormedGroup

theorem comparisonPhysicalJetComplete (k : ℕ) :
    CompleteSpace (PhysicalMixedJetPayload.Jet k) :=
  ContinuousMultilinearMap.instCompleteSpace
attribute [local instance] comparisonPhysicalJetComplete

def comparisonPhysicalJetsNormedGroup :
    NormedAddCommGroup PhysicalMixedJetPayload.StrongJets :=
  PhysicalMixedJetPayload.strongJetsNormedGroup
attribute [local instance] comparisonPhysicalJetsNormedGroup

def comparisonPhysicalJetsRealModule : Module ℝ PhysicalMixedJetPayload.StrongJets :=
  PhysicalMixedJetPayload.strongJetsRealModule
attribute [local instance] comparisonPhysicalJetsRealModule

def comparisonPhysicalJetsRealSpace : NormedSpace ℝ PhysicalMixedJetPayload.StrongJets :=
  PhysicalMixedJetPayload.strongJetsRealSpace
attribute [local instance] comparisonPhysicalJetsRealSpace

theorem comparisonPhysicalJetsComplete : CompleteSpace PhysicalMixedJetPayload.StrongJets :=
  lp.completeSpace (E := PhysicalMixedJetPayload.Jet) (p := (1 : ENNReal))
attribute [local instance] comparisonPhysicalJetsComplete

def comparisonEntropyJetNormedGroup (k : ℕ) : NormedAddCommGroup (D3AnalyticJets.Jet k) :=
  ContinuousMultilinearMap.normedAddCommGroup
    (𝕜 := ℝ) (E := fun _ : Fin k => D3AnalyticJets.Parameter) (G := D3AnalyticJets.Values)
attribute [local instance] comparisonEntropyJetNormedGroup

theorem comparisonEntropyJetComplete (k : ℕ) : CompleteSpace (D3AnalyticJets.Jet k) :=
  ContinuousMultilinearMap.instCompleteSpace
attribute [local instance] comparisonEntropyJetComplete

def comparisonEntropyJetsNormedGroup : NormedAddCommGroup D3AnalyticJets.StrongJets :=
  lp.normedAddCommGroup (E := D3AnalyticJets.Jet) (p := (1 : ENNReal))
attribute [local instance] comparisonEntropyJetsNormedGroup

def comparisonEntropyJetsRealModule : Module ℝ D3AnalyticJets.StrongJets := inferInstance
attribute [local instance] comparisonEntropyJetsRealModule

def comparisonEntropyJetsRealSpace : NormedSpace ℝ D3AnalyticJets.StrongJets := inferInstance
attribute [local instance] comparisonEntropyJetsRealSpace

theorem comparisonEntropyJetsComplete : CompleteSpace D3AnalyticJets.StrongJets :=
  lp.completeSpace (E := D3AnalyticJets.Jet) (p := (1 : ENNReal))
attribute [local instance] comparisonEntropyJetsComplete

def comparisonEntropyJetsMetric : MetricSpace D3AnalyticJets.StrongJets :=
  comparisonEntropyJetsNormedGroup.toMetricSpace
attribute [local instance] comparisonEntropyJetsMetric

def comparisonEntropyJetsUniform : UniformSpace D3AnalyticJets.StrongJets :=
  comparisonEntropyJetsMetric.toUniformSpace
attribute [local instance] comparisonEntropyJetsUniform

theorem comparisonEntropyJetsT2 : T2Space D3AnalyticJets.StrongJets := by
  letI : RegularSpace D3AnalyticJets.StrongJets :=
    @UniformSpace.to_regularSpace D3AnalyticJets.StrongJets comparisonEntropyJetsUniform
  letI : T0Space D3AnalyticJets.StrongJets :=
    @MetricSpace.instT0Space D3AnalyticJets.StrongJets comparisonEntropyJetsMetric
  exact (R1Space.t2Space_iff_t0Space (X := D3AnalyticJets.StrongJets)).mpr inferInstance
attribute [local instance] comparisonEntropyJetsT2

def comparisonTableNormedGroup : NormedAddCommGroup NominalBoundedQueryTable.Table :=
  lp.normedAddCommGroup (E := fun _ : NominalBoundedQueryTable.Question => ℝ)
    (p := (⊤ : ENNReal))
attribute [local instance] comparisonTableNormedGroup

def comparisonTableRealModule : Module ℝ NominalBoundedQueryTable.Table := inferInstance
attribute [local instance] comparisonTableRealModule

def comparisonTableRealSpace : NormedSpace ℝ NominalBoundedQueryTable.Table := inferInstance
attribute [local instance] comparisonTableRealSpace

theorem comparisonTableComplete : CompleteSpace NominalBoundedQueryTable.Table :=
  lp.completeSpace (E := fun _ : NominalBoundedQueryTable.Question => ℝ)
    (p := (⊤ : ENNReal))
attribute [local instance] comparisonTableComplete

def comparisonBaseNormedGroup : NormedAddCommGroup BaseData :=
  inferInstanceAs (NormedAddCommGroup (D3AnalyticJets.Parameter × (NominalBoundedQueryTable.Table × (NativeData × D3Data))))
attribute [local instance] comparisonBaseNormedGroup

theorem comparisonBaseComplete : CompleteSpace BaseData := by
  have complete_normed_product (E F : Type)
      [NormedAddCommGroup E] [NormedAddCommGroup F]
      [CompleteSpace E] [CompleteSpace F] :
      @CompleteSpace (E × F)
        ((inferInstanceAs (NormedAddCommGroup (E × F))).toMetricSpace.toUniformSpace) := by
    exact CompleteSpace.prod (α := E) (β := F)
  letI : CompleteSpace (Qubit → ℂ) := Pi.complete (fun _ : Qubit => ℂ)
  letI : CompleteSpace (Qubit → ℝ) := Pi.complete (fun _ : Qubit => ℝ)
  letI : CompleteSpace D3AnalyticJets.Values := Pi.complete (fun _ : Fin 3 => ℝ)
  letI : CompleteSpace (CMatrix Qubit Qubit) :=
    inferInstanceAs (CompleteSpace (Qubit → Qubit → ℂ))
  letI : CompleteSpace (CMatrix Wire Wire) :=
    inferInstanceAs (CompleteSpace (Wire → Wire → ℂ))
  letI : CompleteSpace D3Matrix :=
    inferInstanceAs (CompleteSpace
      ((D3CountingMatter.Physical × D3CountingMatter.Physical) →
        (D3CountingMatter.Physical × D3CountingMatter.Physical) → ℂ))
  letI : CompleteSpace AreaMatrix :=
    inferInstanceAs (CompleteSpace
      (D3CountingMatter.Logical → D3CountingMatter.Logical → ℂ))
  letI : CompleteSpace (CMatrix Qubit Qubit × (Qubit → ℂ)) :=
    CompleteSpace.prod (α := CMatrix Qubit Qubit) (β := Qubit → ℂ)
  letI : CompleteSpace NativeData :=
    CompleteSpace.prod (α := CMatrix Wire Wire)
      (β := CMatrix Qubit Qubit × (Qubit → ℂ))
  letI : CompleteSpace ((Qubit → ℝ) × ℝ) :=
    CompleteSpace.prod (α := Qubit → ℝ) (β := ℝ)
  letI : CompleteSpace (D3AnalyticJets.Values × ((Qubit → ℝ) × ℝ)) :=
    CompleteSpace.prod (α := D3AnalyticJets.Values) (β := (Qubit → ℝ) × ℝ)
  letI : CompleteSpace (AreaMatrix × (D3AnalyticJets.Values × ((Qubit → ℝ) × ℝ))) :=
    CompleteSpace.prod (α := AreaMatrix)
      (β := D3AnalyticJets.Values × ((Qubit → ℝ) × ℝ))
  letI : CompleteSpace D3Data :=
    CompleteSpace.prod (α := D3Matrix)
      (β := AreaMatrix × (D3AnalyticJets.Values × ((Qubit → ℝ) × ℝ)))
  letI : CompleteSpace (NativeData × D3Data) :=
    CompleteSpace.prod (α := NativeData) (β := D3Data)
  letI : @CompleteSpace (NominalBoundedQueryTable.Table × (NativeData × D3Data))
      ((inferInstanceAs (NormedAddCommGroup
        (NominalBoundedQueryTable.Table × (NativeData × D3Data)))).toMetricSpace.toUniformSpace) :=
    complete_normed_product NominalBoundedQueryTable.Table (NativeData × D3Data)
  letI : CompleteSpace D3AnalyticJets.Parameter :=
    CompleteSpace.prod (α := ℝ) (β := ℝ)
  exact complete_normed_product D3AnalyticJets.Parameter
    (NominalBoundedQueryTable.Table × (NativeData × D3Data))
attribute [local instance] comparisonBaseComplete

def comparisonVariableNormedGroup : NormedAddCommGroup VariableData :=
  inferInstanceAs (NormedAddCommGroup (StrongMatrices × (GrowingEncodedPhysicalAnalytic.PhysicalStrong ×
      (D3AnalyticJets.StrongJets × PhysicalMixedJetPayload.StrongJets))))
attribute [local instance] comparisonVariableNormedGroup

theorem comparisonVariableComplete : CompleteSpace VariableData :=
  inferInstanceAs (CompleteSpace (StrongMatrices × (GrowingEncodedPhysicalAnalytic.PhysicalStrong ×
      (D3AnalyticJets.StrongJets × PhysicalMixedJetPayload.StrongJets))))
attribute [local instance] comparisonVariableComplete

def comparisonNormedGroup : NormedAddCommGroup Comparison :=
  Prod.normedAddCommGroup
attribute [local instance] comparisonNormedGroup

def comparisonRealModule : Module ℝ Comparison := by
  letI : Module ℝ BaseData := inferInstanceAs (Module ℝ (D3AnalyticJets.Parameter × (NominalBoundedQueryTable.Table × (NativeData × D3Data))))
  letI : Module ℝ VariableData := inferInstanceAs (Module ℝ (StrongMatrices × (GrowingEncodedPhysicalAnalytic.PhysicalStrong ×
      (D3AnalyticJets.StrongJets × PhysicalMixedJetPayload.StrongJets))))
  exact inferInstanceAs (Module ℝ (BaseData × VariableData))
attribute [local instance] comparisonRealModule

def comparisonRealSpace : NormedSpace ℝ Comparison := by
  letI : NormedSpace ℝ BaseData := inferInstanceAs (NormedSpace ℝ (D3AnalyticJets.Parameter × (NominalBoundedQueryTable.Table × (NativeData × D3Data))))
  letI : NormedSpace ℝ VariableData := inferInstanceAs (NormedSpace ℝ (StrongMatrices × (GrowingEncodedPhysicalAnalytic.PhysicalStrong ×
      (D3AnalyticJets.StrongJets × PhysicalMixedJetPayload.StrongJets))))
  exact inferInstanceAs (NormedSpace ℝ (BaseData × VariableData))
attribute [local instance] comparisonRealSpace

def comparisonBaseMetric : MetricSpace BaseData :=
  comparisonBaseNormedGroup.toMetricSpace
attribute [local instance] comparisonBaseMetric

def comparisonBaseUniform : UniformSpace BaseData := comparisonBaseMetric.toUniformSpace
attribute [local instance] comparisonBaseUniform

def comparisonVariableMetric : MetricSpace VariableData :=
  comparisonVariableNormedGroup.toMetricSpace
attribute [local instance] comparisonVariableMetric

def comparisonVariableUniform : UniformSpace VariableData :=
  comparisonVariableMetric.toUniformSpace
attribute [local instance] comparisonVariableUniform

def comparisonMetric : MetricSpace Comparison :=
  Prod.metricSpaceMax (γ := BaseData) (β := VariableData)
attribute [local instance] comparisonMetric

def comparisonUniform : UniformSpace Comparison :=
  @instUniformSpaceProd BaseData VariableData comparisonBaseUniform comparisonVariableUniform
attribute [local instance] comparisonUniform

theorem comparisonT2 : T2Space Comparison := by
  letI : RegularSpace Comparison :=
    @UniformSpace.to_regularSpace Comparison comparisonUniform
  letI : T0Space Comparison :=
    @MetricSpace.instT0Space Comparison comparisonMetric
  exact (R1Space.t2Space_iff_t0Space (X := Comparison)).mpr inferInstance
attribute [local instance] comparisonT2

theorem comparison_complete : CompleteSpace Comparison := by
  letI : UniformSpace BaseData := comparisonBaseUniform
  letI : UniformSpace VariableData := comparisonVariableUniform
  letI : CompleteSpace BaseData := comparisonBaseComplete
  letI : CompleteSpace VariableData := comparisonVariableComplete
  exact CompleteSpace.prod (α := BaseData) (β := VariableData)
attribute [local instance] comparison_complete

def box {delta : ℝ} (z : D3AnalyticJets.Point delta) : GrowingEncodedPhysicalAnalytic.Box delta :=
  (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)

theorem box_continuous (delta : ℝ) : Continuous (box (delta := delta)) :=
  (continuous_subtype_val.fst.subtype_mk (fun z => z.property.1)).prodMk
    (continuous_subtype_val.snd.subtype_mk (fun z => z.property.2))

def swap {delta : ℝ} (z : D3AnalyticJets.Point delta) : D3AnalyticJets.Point delta :=
  CoupledStageFamily.swappedPoint z

def jetInput {delta : ℝ} (x : Family delta) : PhysicalMixedJetPayload.Family delta :=
  (box x.1,x.2.val)

theorem jetInput_continuous (delta : ℝ) : Continuous (jetInput (delta := delta)) :=
  ((box_continuous delta).comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

def geometry (z : D3AnalyticJets.Parameter) : Qubit → ℂ :=
  fun c => if c = 0 then (z.2 : ℂ) else 1-z.2

def native (z : D3AnalyticJets.Parameter) : CMatrix Wire Wire :=
  switch (Stage2.NativeD3Bridge.target z.1) (CoupledStageFamily.affineControl z.2)

theorem target_continuous (delta : ℝ) (hd : 0 < delta) :
    Continuous (fun z : D3AnalyticJets.Point delta => Stage2.NativeD3Bridge.target z.val.1) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro z
  have he : ContinuousAt (fun p : ℝ => Stage2.NativeD3Bridge.target p i) z.val.1 :=
    (NominalBoundedQueryTable.native_target_entry_analyticAt
      ⟨(D3AnalyticJets.point_chart hd z).1,(D3AnalyticJets.point_chart hd z).2.1⟩ i).continuousAt
  have hp : ContinuousAt (fun w : D3AnalyticJets.Point delta => w.val.1) z :=
    (continuous_subtype_val.fst :
      Continuous (fun w : D3AnalyticJets.Point delta => w.val.1)).continuousAt
  exact he.comp (f := fun w : D3AnalyticJets.Point delta => w.val.1) (x := z) hp

theorem native_continuous (delta : ℝ) (hd : 0 < delta) :
    Continuous (fun z : D3AnalyticJets.Point delta => native z.val) := by
  have hg : Continuous (fun z : D3AnalyticJets.Point delta =>
      gamma (Stage2.NativeD3Bridge.target z.val.1)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro c
    apply continuous_iff_continuousAt.mpr
    intro z
    have he : ContinuousAt
        (fun p : ℝ => gamma (Stage2.NativeD3Bridge.target p) i c) z.val.1 :=
      (NominalBoundedQueryTable.native_gamma_entry_analyticAt
        ⟨(D3AnalyticJets.point_chart hd z).1,(D3AnalyticJets.point_chart hd z).2.1⟩ i c).continuousAt
    have hp : ContinuousAt (fun w : D3AnalyticJets.Point delta => w.val.1) z :=
      (continuous_subtype_val.fst :
        Continuous (fun w : D3AnalyticJets.Point delta => w.val.1)).continuousAt
    exact he.comp (f := fun w : D3AnalyticJets.Point delta => w.val.1) (x := z) hp
  have hc := CoupledStageFamily.affineControl_continuous.comp
    (continuous_subtype_val.snd : Continuous (fun z : D3AnalyticJets.Point delta => z.val.2))
  change Continuous (fun z : D3AnalyticJets.Point delta =>
    gamma (Stage2.NativeD3Bridge.target z.val.1) * CoupledStageFamily.affineControl z.val.2 *
      (gamma (Stage2.NativeD3Bridge.target z.val.1))ᴴ)
  exact (hg.matrix_mul hc).matrix_mul hg.matrix_conjTranspose

/-! Actual full D3 matrix continuity: the existing finite physical encoding,
not the entropy scalar or a rational proxy. -/
theorem weight_continuous {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (i : Qubit) :
    Continuous (fun x => D3CountingMatter.weight (f x) i) := by
  have he : (fun x => D3CountingMatter.weight (f x) i) =
      (fun x => if i = 0 then f x else 1-f x) := by
    funext x
    dsimp only [D3CountingMatter.weight]
    rw [D3CountingMatter.safe_eq (hb x)]
    fin_cases i <;> norm_num
  rw [he]
  split_ifs <;> fun_prop

theorem schmidt_continuous {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (u : Qubit × Qubit) :
    Continuous (fun x => D3CountingMatter.schmidt (f x) u) := by
  change Continuous (fun x => (Matrix.diagonal
    (fun i => (Real.sqrt (D3CountingMatter.weight (f x) i) : ℂ))) u.1 u.2)
  simp only [Matrix.diagonal_apply]
  split_ifs
  · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (weight_continuous f hf hb _))
  · exact continuous_const

theorem fullD3_continuous (delta : ℝ) (hd : 0 < delta) :
    Continuous (fun z : D3AnalyticJets.Point delta =>
      (D3CountingMatter.fullState z.val.2 z.val.1).matrix) := by
  have hp (z : D3AnalyticJets.Point delta) : 0 ≤ z.val.1 ∧ z.val.1 ≤ 1 :=
    ⟨(D3AnalyticJets.point_chart hd z).1.le,(D3AnalyticJets.point_chart hd z).2.1.le⟩
  have hq (z : D3AnalyticJets.Point delta) : 0 ≤ z.val.2 ∧ z.val.2 ≤ 1 :=
    ⟨(q_interior hd z).1.le,(q_interior hd z).2.le⟩
  apply continuous_pi
  rintro ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩
  apply continuous_pi
  rintro ⟨⟨⟨⟩,k,g⟩,⟨⟨⟩,l,h⟩⟩
  have he := schmidt_continuous (fun z : D3AnalyticJets.Point delta => z.val.2)
    continuous_subtype_val.snd hq (e,f)
  have hh := schmidt_continuous (fun z : D3AnalyticJets.Point delta => z.val.2)
    continuous_subtype_val.snd hq (g,h)
  have hu := schmidt_continuous (fun z : D3AnalyticJets.Point delta => z.val.1)
    continuous_subtype_val.fst hp (i,j)
  have hv := schmidt_continuous (fun z : D3AnalyticJets.Point delta => z.val.1)
    continuous_subtype_val.fst hp (k,l)
  have hl : Continuous (fun z : D3AnalyticJets.Point delta =>
      (D3CountingMatter.logicalState z.val.1).matrix ⟨(),(i,j)⟩ ⟨(),(k,l)⟩) :=
    hu.mul hv.star
  have hfull := (he.mul hl).mul hh.star
  convert hfull using 1
  funext z
  exact OAQEC.encoded_entry (D3CountingMatter.edgeKet z.val.2)
    (D3CountingMatter.logicalState z.val.1).matrix () () i j e f k l g h

def base (delta : ℝ) (hd : 0 < delta) (z : D3AnalyticJets.Point delta) : BaseData :=
  (z.val,(NominalBoundedQueryTable.nativeD3Table z.val.1,
    ((native z.val,(CoupledStageFamily.affineControl z.val.2,geometry z.val)),
      ((D3CountingMatter.fullState z.val.2 z.val.1).matrix,
        (Matrix.diagonal (fun _ : D3CountingMatter.Logical => (D3CountingMatter.h z.val.2 : ℂ)),
          (D3AnalyticJets.decode delta hd (D3AnalyticJets.jets delta hd (swap z)),
            ((fun c => if c = 0 then z.val.2 else 2*z.val.1),z.val.2+2*z.val.1)))))))

theorem base_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (base delta hd) := by
  have ht : Continuous (fun z : D3AnalyticJets.Point delta => NominalBoundedQueryTable.nativeD3Table z.val.1) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have he : ContinuousAt NominalBoundedQueryTable.nativeD3Table z.val.1 :=
      (NominalBoundedQueryTable.nativeD3Table_analyticAt
        ⟨(D3AnalyticJets.point_chart hd z).1,(D3AnalyticJets.point_chart hd z).2.1⟩).continuousAt
    have hp : ContinuousAt (fun w : D3AnalyticJets.Point delta => w.val.1) z :=
      (continuous_subtype_val.fst :
        Continuous (fun w : D3AnalyticJets.Point delta => w.val.1)).continuousAt
    exact he.comp (f := fun w : D3AnalyticJets.Point delta => w.val.1) (x := z) hp
  have he : Continuous (fun z : D3AnalyticJets.Point delta =>
      D3AnalyticJets.decode delta hd (D3AnalyticJets.jets delta hd (swap z))) :=
    (D3AnalyticJets.decode_continuous delta hd).comp
      ((D3AnalyticJets.jets_continuous delta hd).comp (CoupledStageFamily.swappedPoint_continuous delta))
  have hn := native_continuous delta hd
  have hf := fullD3_continuous delta hd
  have ha := CoupledStageFamily.affineControl_continuous.comp
    (continuous_subtype_val.snd : Continuous (fun z : D3AnalyticJets.Point delta => z.val.2))
  have hh : Continuous D3CountingMatter.h :=
    Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hz : Continuous (fun z : D3AnalyticJets.Point delta => z.val) := continuous_subtype_val
  have hp : Continuous (fun z : D3AnalyticJets.Point delta => z.val.1) := hz.fst
  have hq : Continuous (fun z : D3AnalyticJets.Point delta => z.val.2) := hz.snd
  have hg : Continuous (fun z : D3AnalyticJets.Point delta => geometry z.val) := by
    apply continuous_pi
    intro c
    dsimp only [geometry]
    split_ifs
    · exact Complex.continuous_ofReal.comp hq
    · exact continuous_const.sub (Complex.continuous_ofReal.comp hq)
  have harea : Continuous (fun z : D3AnalyticJets.Point delta =>
      Matrix.diagonal (fun _ : D3CountingMatter.Logical => (D3CountingMatter.h z.val.2 : ℂ))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun z : D3AnalyticJets.Point delta =>
      if i = j then (D3CountingMatter.h z.val.2 : ℂ) else 0)
    split_ifs
    · exact Complex.continuous_ofReal.comp (hh.comp hq)
    · exact continuous_const
  have hcount : Continuous (fun z : D3AnalyticJets.Point delta =>
      (fun c : Qubit => if c = 0 then z.val.2 else 2*z.val.1)) := by
    apply continuous_pi
    intro c
    split_ifs
    · exact hq
    · exact continuous_const.mul hp
  have hvolume : Continuous (fun z : D3AnalyticJets.Point delta => z.val.2+2*z.val.1) :=
    hq.add (continuous_const.mul hp)
  exact hz.prodMk (ht.prodMk ((hn.prodMk (ha.prodMk hg)).prodMk
    (hf.prodMk (harea.prodMk (he.prodMk (hcount.prodMk hvolume))))))

def physicalJets (delta : ℝ) (hd : 0 < delta) (x : Family delta) :=
  PhysicalMixedJetPayload.jets delta hd (jetInput x)

def entropyJets (delta : ℝ) (hd : 0 < delta) (x : Family delta) :=
  D3AnalyticJets.jets delta hd (swap x.1)

def variablePayload (delta : ℝ) (hd : 0 < delta) (x : Family delta) : VariableData :=
  (strong x.2.val,(PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd x),
    (entropyJets delta hd x,physicalJets delta hd x)))

def payload (delta : ℝ) (hd : 0 < delta) (x : Family delta) : Comparison :=
  (base delta hd x.1,variablePayload delta hd x)

theorem payload_continuous (delta : ℝ) (hd : 0 < delta) : Continuous (payload delta hd) := by
  have hj : Continuous (fun x : Family delta => physicalJets delta hd x) :=
    (PhysicalMixedJetPayload.jets_continuous delta hd).comp (jetInput_continuous delta)
  have hp : Continuous (fun x : Family delta =>
      PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd x)) :=
    (PhysicalMixedJetPayload.decode_continuous delta hd).comp hj
  have hb : Continuous (fun x : Family delta => x.2.val) :=
    continuous_subtype_val.comp (continuous_snd : Continuous (fun x : Family delta => x.2))
  have hs : Continuous (fun x : Family delta => strong x.2.val) := strong_continuous.comp hb
  have he : Continuous (fun x : Family delta => entropyJets delta hd x) :=
    (D3AnalyticJets.jets_continuous delta hd).comp
      ((CoupledStageFamily.swappedPoint_continuous delta).comp
        (continuous_fst : Continuous (fun x : Family delta => x.1)))
  exact ((base_continuous delta hd).comp
    (continuous_fst : Continuous (fun x : Family delta => x.1))).prodMk
    (hs.prodMk (hp.prodMk (he.prodMk hj)))

theorem payload_compact (delta : ℝ) (hd : 0 < delta) :
    IsCompact (Set.range (payload delta hd)) := isCompact_range (payload_continuous delta hd)

theorem payload_closed (delta : ℝ) (hd : 0 < delta) :
    IsClosed (Set.range (payload delta hd)) := (payload_compact delta hd).isClosed

theorem payload_nonempty (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1/2) :
    (Set.range (payload delta hd)).Nonempty := by
  obtain ⟨x⟩ := family_nonempty delta hu
  exact ⟨payload delta hd x,Set.mem_range_self _⟩

theorem payload_injective (delta : ℝ) (hd : 0 < delta) : Function.Injective (payload delta hd) := by
  intro x y h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun u : Comparison => u.1.1) h
  · apply Subtype.ext
    exact strong_injective (congrArg (fun u : Comparison => u.2.1) h)

def validity (delta : ℝ) (hd : 0 < delta) : Set (Comparison × Family delta) :=
  {p | p.1 = payload delta hd p.2}

theorem validity_closed (delta : ℝ) (hd : 0 < delta) : IsClosed (validity delta hd) :=
  isClosed_eq continuous_fst ((payload_continuous delta hd).comp continuous_snd)

/-! Quantitative norm return from ACTUAL finite centered-prefix extensions. -/
def sourceApprox {delta : ℝ} (N : ℕ) (x : Family delta) : Family delta :=
  extend (project delta N x)

theorem sourceApprox_through {delta : ℝ} (N : ℕ) (x : Family delta) (n : ℕ) (hn : n ≤ N) :
    (sourceApprox N x).2.val.val n = x.2.val.val n :=
  extendCentered_exact (projectCentered N x.2) n hn

def decodeLinear (delta : ℝ) (hd : 0 < delta) :
    PhysicalMixedJetPayload.StrongJets →L[ℝ] GrowingEncodedPhysicalAnalytic.PhysicalStrong :=
  (continuousMultilinearCurryFin0 ℝ GrowingEncodedPhysicalAnalytic.Parameter
    GrowingEncodedPhysicalAnalytic.PhysicalStrong).toLinearIsometry.toContinuousLinearMap.comp
      (PhysicalMixedJetPayload.recoverCoordinate delta hd 0)

def physicalAmplification (delta : ℝ) (hd : 0 < delta) : ℝ := ‖decodeLinear delta hd‖

theorem decode_difference_bound (delta : ℝ) (hd : 0 < delta)
    (u v : PhysicalMixedJetPayload.StrongJets) :
    ‖PhysicalMixedJetPayload.decode delta hd u - PhysicalMixedJetPayload.decode delta hd v‖ ≤
      physicalAmplification delta hd * ‖u-v‖ := by
  have hu : decodeLinear delta hd u = PhysicalMixedJetPayload.decode delta hd u := rfl
  have hv : decodeLinear delta hd v = PhysicalMixedJetPayload.decode delta hd v := rfl
  calc
    ‖PhysicalMixedJetPayload.decode delta hd u - PhysicalMixedJetPayload.decode delta hd v‖ =
        ‖decodeLinear delta hd u - decodeLinear delta hd v‖ :=
      congrArg norm (congrArg₂
        (fun a b : GrowingEncodedPhysicalAnalytic.PhysicalStrong => a-b) hu.symm hv.symm)
    _ = ‖decodeLinear delta hd (u-v)‖ :=
      congrArg norm ((decodeLinear delta hd).map_sub u v).symm
    _ ≤ ‖decodeLinear delta hd‖ * ‖u-v‖ := (decodeLinear delta hd).le_opNorm (u-v)
    _ = _ := rfl

def entropyTruncate (delta : ℝ) (hd : 0 < delta) (K : ℕ) (z : D3AnalyticJets.Point delta) :=
  ∑ k ∈ Finset.range K, D3AnalyticJets.block delta hd k (swap z)

theorem entropy_tail (delta : ℝ) (hd : 0 < delta) (K : ℕ) (z : D3AnalyticJets.Point delta) :
    ‖D3AnalyticJets.jets delta hd (swap z) - entropyTruncate delta hd K z‖ ≤ 2*(1/2 : ℝ)^K := by
  have he := Summable.sum_add_tsum_nat_add K (D3AnalyticJets.block_summable delta hd (swap z))
  change entropyTruncate delta hd K z +
    (∑' k, D3AnalyticJets.block delta hd (k+K) (swap z)) = D3AnalyticJets.jets delta hd (swap z) at he
  rw [← he,add_sub_cancel_left]
  exact tsum_of_norm_bounded (PhysicalMixedJetPayload.geometric_tail_hasSum K)
    (fun k => D3AnalyticJets.block_bound delta hd (k+K) (swap z))

def approximation (delta : ℝ) (hd : 0 < delta) (N K : ℕ) (x : Family delta) : Comparison :=
  let y := sourceApprox N x
  (base delta hd x.1,(strong y.2.val,
    (PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y),
      (entropyTruncate delta hd K x.1,
        PhysicalMixedJetPayload.truncate delta hd K (jetInput y)))))

def residual (delta : ℝ) (hd : 0 < delta) (N K : ℕ) : ℝ :=
  (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)+4*(1/2 : ℝ)^K

theorem residual_nonneg (delta : ℝ) (hd : 0 < delta) (N K : ℕ) : 0 ≤ residual delta hd N K := by
  unfold residual physicalAmplification
  positivity

theorem full_norm_budget (delta : ℝ) (hd : 0 < delta) (N K : ℕ) (x : Family delta) :
    ‖payload delta hd x - approximation delta hd N K x‖ ≤ residual delta hd N K := by
  let y := sourceApprox N x
  have hprefix (n : ℕ) (hn : n ≤ N) : x.2.val.val n = y.2.val.val n :=
    (sourceApprox_through N x n hn).symm
  have hs := PhysicalMixedJetPayload.same_prefix_source_bound (N+1) x.2.val y.2.val
    (fun n hn => hprefix n (Nat.lt_succ_iff.mp hn))
  have hj : ‖physicalJets delta hd x-physicalJets delta hd y‖ ≤ 8*(1/2 : ℝ)^(N+1) :=
    PhysicalMixedJetPayload.through_stage_whole_jet_bound delta hd (box x.1)
      N x.2.val y.2.val hprefix
  have ho : ‖physicalJets delta hd x-PhysicalMixedJetPayload.truncate delta hd K (jetInput y)‖ ≤
      8*(1/2 : ℝ)^(N+1)+2*(1/2 : ℝ)^K :=
    PhysicalMixedJetPayload.joint_stage_order_tail delta hd (box x.1)
      N K x.2.val y.2.val hprefix
  have hp := (decode_difference_bound delta hd (physicalJets delta hd x)
    (physicalJets delta hd y)).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg (decodeLinear delta hd)))
  have he : ‖entropyJets delta hd x-entropyTruncate delta hd K x.1‖ ≤ 2*(1/2 : ℝ)^K :=
    entropy_tail delta hd K x.1
  have ha : 0 ≤ physicalAmplification delta hd := norm_nonneg (decodeLinear delta hd)
  have hn : 0 ≤ (1/2 : ℝ)^(N+1) := pow_nonneg (by norm_num) _
  have hk : 0 ≤ (1/2 : ℝ)^K := pow_nonneg (by norm_num) _
  have ham : 0 ≤ physicalAmplification delta hd*(1/2 : ℝ)^(N+1) := mul_nonneg ha hn
  have hsource : 4*(1/2 : ℝ)^(N+1) ≤ residual delta hd N K := by
    change 4*(1/2 : ℝ)^(N+1) ≤
      (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)+4*(1/2 : ℝ)^K
    nlinarith only [hn,hk,ham]
  have hphysical : physicalAmplification delta hd*(8*(1/2 : ℝ)^(N+1)) ≤
      residual delta hd N K := by
    change physicalAmplification delta hd*(8*(1/2 : ℝ)^(N+1)) ≤
      (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)+4*(1/2 : ℝ)^K
    nlinarith only [hn,hk]
  have hentropy : 2*(1/2 : ℝ)^K ≤ residual delta hd N K := by
    change 2*(1/2 : ℝ)^K ≤
      (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)+4*(1/2 : ℝ)^K
    nlinarith only [hn,hk,ham]
  have hjoint : 8*(1/2 : ℝ)^(N+1)+2*(1/2 : ℝ)^K ≤ residual delta hd N K := by
    change 8*(1/2 : ℝ)^(N+1)+2*(1/2 : ℝ)^K ≤
      (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)+4*(1/2 : ℝ)^K
    nlinarith only [hn,hk,ham]
  change max ‖base delta hd x.1-base delta hd x.1‖ (max ‖strong x.2.val-strong y.2.val‖
    (max ‖PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd x)-
      PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y)‖
      (max ‖entropyJets delta hd x-entropyTruncate delta hd K x.1‖
        ‖physicalJets delta hd x-PhysicalMixedJetPayload.truncate delta hd K (jetInput y)‖))) ≤ _
  exact max_le
    ((norm_eq_zero.mpr (sub_self (base delta hd x.1))).le.trans (residual_nonneg delta hd N K))
    (max_le (hs.trans hsource)
      (max_le (hp.trans hphysical) (max_le (he.trans hentropy) (ho.trans hjoint))))

theorem residual_vanishes (delta : ℝ) (hd : 0 < delta) :
    Tendsto (fun N => residual delta hd N N) atTop (𝓝 0) := by
  have h := PhysicalMixedJetPayload.scaled_geometric_tendsto_zero
    ((12+8*physicalAmplification delta hd)*(1/2 : ℝ))
  have h' := PhysicalMixedJetPayload.scaled_geometric_tendsto_zero 4
  simpa only [residual,pow_succ,mul_assoc,mul_left_comm,mul_comm,zero_add] using h.add h'

theorem actual_norm_target_return (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    Tendsto (fun N => approximation delta hd N N x) atTop (𝓝 (payload delta hd x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero
    (f := fun N : ℕ => ‖approximation delta hd N N x-payload delta hd x‖)
    (g := fun N : ℕ => residual delta hd N N)
    (fun N => norm_nonneg (approximation delta hd N N x-payload delta hd x))
    (fun N => (norm_sub_rev (approximation delta hd N N x) (payload delta hd x)).trans_le
      (full_norm_budget delta hd N N x))
    (residual_vanishes delta hd)

theorem actual_cauchy (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    CauchySeq (fun N => approximation delta hd N N x) :=
  (actual_norm_target_return delta hd x).cauchySeq

/-- The full-space INITIAL reconstruction error is not declared zero. Its
bound is the actual source-refinement error, which vanishes geometrically. -/
def initialBound (delta : ℝ) (hd : 0 < delta) (N : ℕ) : ℝ :=
  (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)

theorem initialBound_nonneg (delta : ℝ) (hd : 0 < delta) (N : ℕ) : 0 ≤ initialBound delta hd N := by
  unfold initialBound physicalAmplification
  positivity

theorem actual_initial_reconstruction_bound (delta : ℝ) (hd : 0 < delta) (N : ℕ) (x : Family delta) :
    ‖payload delta hd x - payload delta hd (sourceApprox N x)‖ ≤ initialBound delta hd N := by
  let y := sourceApprox N x
  have hprefix (n : ℕ) (hn : n ≤ N) : x.2.val.val n = y.2.val.val n :=
    (sourceApprox_through N x n hn).symm
  have hs := PhysicalMixedJetPayload.same_prefix_source_bound (N+1) x.2.val y.2.val
    (fun n hn => hprefix n (Nat.lt_succ_iff.mp hn))
  have hj : ‖physicalJets delta hd x-physicalJets delta hd y‖ ≤ 8*(1/2 : ℝ)^(N+1) :=
    PhysicalMixedJetPayload.through_stage_whole_jet_bound delta hd (box x.1)
      N x.2.val y.2.val hprefix
  have hp := (decode_difference_bound delta hd (physicalJets delta hd x)
    (physicalJets delta hd y)).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg (decodeLinear delta hd)))
  have ha : 0 ≤ physicalAmplification delta hd := norm_nonneg (decodeLinear delta hd)
  have hn : 0 ≤ (1/2 : ℝ)^(N+1) := pow_nonneg (by norm_num) _
  have ham : 0 ≤ physicalAmplification delta hd*(1/2 : ℝ)^(N+1) := mul_nonneg ha hn
  have hsource : 4*(1/2 : ℝ)^(N+1) ≤ initialBound delta hd N := by
    change 4*(1/2 : ℝ)^(N+1) ≤ (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)
    nlinarith only [hn,ham]
  have hphysical : physicalAmplification delta hd*(8*(1/2 : ℝ)^(N+1)) ≤
      initialBound delta hd N := by
    change physicalAmplification delta hd*(8*(1/2 : ℝ)^(N+1)) ≤
      (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)
    nlinarith only [hn]
  have hjoint : 8*(1/2 : ℝ)^(N+1) ≤ initialBound delta hd N := by
    change 8*(1/2 : ℝ)^(N+1) ≤ (12+8*physicalAmplification delta hd)*(1/2 : ℝ)^(N+1)
    nlinarith only [hn,ham]
  change max ‖base delta hd x.1-base delta hd x.1‖
    (max ‖strong x.2.val-strong y.2.val‖
      (max ‖PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd x)-
        PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y)‖
        (max ‖entropyJets delta hd x-entropyJets delta hd x‖
          ‖physicalJets delta hd x-physicalJets delta hd y‖))) ≤ _
  exact max_le
    ((norm_eq_zero.mpr (sub_self (base delta hd x.1))).le.trans (initialBound_nonneg delta hd N))
    (max_le (hs.trans hsource) (max_le (hp.trans hphysical)
      (max_le
        ((norm_eq_zero.mpr (sub_self (entropyJets delta hd x))).le.trans (initialBound_nonneg delta hd N))
        (hj.trans hjoint))))

theorem initialBound_vanishes (delta : ℝ) (hd : 0 < delta) :
    Tendsto (initialBound delta hd) atTop (𝓝 0) := by
  have h := PhysicalMixedJetPayload.scaled_geometric_tendsto_zero
    ((12+8*physicalAmplification delta hd)*(1/2 : ℝ))
  have he : initialBound delta hd =
      (fun N : ℕ => ((12+8*physicalAmplification delta hd)*(1/2 : ℝ))*(1/2 : ℝ)^N) := by
    funext N
    dsimp only [initialBound]
    rw [pow_succ]
    ring
  rw [he]
  exact h

theorem exact_initial_base (delta : ℝ) (hd : 0 < delta) (N : ℕ) (x : Family delta) :
    base delta hd (sourceApprox N x).1 = base delta hd x.1 := rfl

theorem actual_order_truncation_bound (delta : ℝ) (hd : 0 < delta) (N K : ℕ) (x : Family delta) :
    ‖payload delta hd (sourceApprox N x) - approximation delta hd N K x‖ ≤ 4*(1/2 : ℝ)^K := by
  let y := sourceApprox N x
  have he : ‖entropyJets delta hd x-entropyTruncate delta hd K x.1‖ ≤ 2*(1/2 : ℝ)^K :=
    entropy_tail delta hd K x.1
  have hj : ‖physicalJets delta hd y-PhysicalMixedJetPayload.truncate delta hd K (jetInput y)‖ ≤
      2*(1/2 : ℝ)^K :=
    PhysicalMixedJetPayload.order_tail_bound delta hd K (jetInput y)
  have hk : 0 ≤ (1/2 : ℝ)^K := pow_nonneg (by norm_num) K
  have hb : 0 ≤ 4*(1/2 : ℝ)^K := mul_nonneg (by norm_num) hk
  have htwo : 2*(1/2 : ℝ)^K ≤ 4*(1/2 : ℝ)^K := by
    nlinarith only [hk]
  change max ‖base delta hd x.1-base delta hd x.1‖
    (max ‖strong y.2.val-strong y.2.val‖
      (max ‖PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y)-
        PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y)‖
        (max ‖entropyJets delta hd x-entropyTruncate delta hd K x.1‖
          ‖physicalJets delta hd y-PhysicalMixedJetPayload.truncate delta hd K (jetInput y)‖))) ≤ _
  exact max_le
    ((norm_eq_zero.mpr (sub_self (base delta hd x.1))).le.trans hb)
    (max_le ((norm_eq_zero.mpr (sub_self (strong y.2.val))).le.trans hb)
      (max_le
        ((norm_eq_zero.mpr (sub_self
          (PhysicalMixedJetPayload.decode delta hd (physicalJets delta hd y)))).le.trans hb)
        (max_le (he.trans htwo) (hj.trans htwo))))

/-! Actual Stage-2 and original target identifications, not supplied fields. -/
theorem original_native_return {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    CoupledStageFamily.returnedNative (toJoint hd x) n = native x.1.val := by
  change (4 : ℂ) • partialTraceRight (encoded n (Stage2.NativeD3Bridge.target x.1.val.1)
    (ControlBalancing.balance x.1.val.2 x.2.val.val n)) = _
  exact (original_switch_return n _ _).trans
    (congrArg (switch (Stage2.NativeD3Bridge.target x.1.val.1))
      ((ControlBalancing.balance_control (q_interior hd x.1) _ (centered_property x.2) n).trans
        (qDiagonal_eq_affineControl x.1.val.2)))

theorem original_fullD3_target {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    Stage2.NativeD3Bridge.fullAdapter (CoupledStageFamily.returnedNative (toJoint hd x) n) =
      (D3CountingMatter.fullState x.1.val.2 x.1.val.1).matrix :=
  CoupledStageFamily.d3_full_state_return hd (toJoint hd x) n

theorem original_D3_geometry_extraction {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    partialTraceRight ((Stage2.NativeD3Bridge.fullAdapter
      (CoupledStageFamily.returnedNative (toJoint hd x) n)).submatrix
        D3CountingMatter.regroup.symm D3CountingMatter.regroup.symm) =
      (D3CountingMatter.Geometry.boundary x.1.val.2).matrix := by
  rw [CoupledStageFamily.native_dictionary hd]
  exact Stage2.NativeD3Bridge.adapter_geometry_extraction _

theorem physical_target_coordinate (delta : ℝ) (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    (payload delta hd x).2.2.1 n = ((1/2 : ℝ)^n) • CoupledStageFamily.physical (toJoint hd x) n :=
  PhysicalMixedJetPayload.actual_zero_order_stage_return delta hd (jetInput x) n

theorem actual_physical_density (delta : ℝ) (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    (CoupledStageFamily.physical (toJoint hd x) n).PosSemidef ∧
      Matrix.trace (CoupledStageFamily.physical (toJoint hd x) n) = 1 :=
  ⟨CoupledStageFamily.physical_positive (toJoint hd x) n,
    CoupledStageFamily.physical_trace_one (toJoint hd x) n⟩

theorem actual_nominal_context_normalizer (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (n : ℕ) (c : Qubit) (P Q : List Operational.TrustedLab.Symbol) (r : LocalFrame.Setting) :
    Operational.History.ContinuationReadouts.normalizer
      (CoupledStageFamily.nominal (toJoint hd x) n).val c P Q r =
        Operational.Experiments.Physical.Nominal.geometry (CoupledStageFamily.nominal (toJoint hd x) n) c :=
  CoupledStageFamily.nominal_normalizer_return (toJoint hd x) n c P Q r

theorem original_nominal_table_return {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    NominalBoundedQueryTable.nominalTable (CoupledStageFamily.nominal (toJoint hd x) n) =
      (payload delta hd x).1.2.1 := by
  apply lp.ext
  funext q
  rw [NominalBoundedQueryTable.nominalTable_coordinate]
  exact (CoupledStageFamily.all_nominal_queries_return hd (toJoint hd x) n
    q.flag q.P q.Q q.w q.v q.r q.o).trans
      (NominalBoundedQueryTable.tableMap_coordinate
        (Process.branch (Stage2.NativeD3Bridge.target x.1.val.1)) q).symm

theorem original_geometry_return {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ) (c : Qubit) :
    (Operational.Experiments.Physical.Nominal.geometry
      (CoupledStageFamily.nominal (toJoint hd x) n) c : ℂ) = geometry x.1.val c :=
  CoupledStageFamily.nominal_geometry_return (toJoint hd x) n c

theorem original_entropy_jet_return (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (k : ℕ) (v : Fin k → D3AnalyticJets.Parameter) :
    (D3AnalyticJets.weight delta hd k)⁻¹ •
        (D3AnalyticJets.coordinate k (entropyJets delta hd x)) v =
      iteratedFDeriv ℝ k D3AnalyticJets.actual (x.1.val.2,x.1.val.1) v :=
  congrArg (fun J : D3AnalyticJets.Jet k => J v)
    (D3AnalyticJets.recover_every_mixed_derivative delta hd (swap x.1) k)

theorem original_guarded_cut (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (hcut : x.1.val.2 ≠ 1/2) :
    D3CountingMatter.areaEntropy (x.1.val.2,x.1.val.1) =
      CutGraph.minCut D3CountingMatter.Geometry.graph D3CountingMatter.Geometry.terminals
        D3CountingMatter.Geometry.region (D3CountingMatter.Geometry.capacity x.1.val.2) :=
  D3AnalyticJets.original_cut_return delta hd (swap x.1) hcut

theorem original_selected_area_operator (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    D3CountingMatter.areaOperator x.1.val.2 =
      (payload delta hd x).1.2.2.2.2.1 :=
  D3AnalyticJets.selected_area_operator_return delta hd (swap x.1)

theorem original_entropy_values (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    (payload delta hd x).1.2.2.2.2.2.1 = D3AnalyticJets.actual (x.1.val.2,x.1.val.1) :=
  D3AnalyticJets.actual_zero_order_return delta hd (swap x.1)

theorem original_counting_volume (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    D3CountingMatter.volume (x.1.val.2,x.1.val.1) =
      (payload delta hd x).1.2.2.2.2.2.2.2 := D3CountingMatter.volume_eq _

theorem original_three_term_tangents (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (v : D3AnalyticJets.Parameter) :
    deriv (fun t => D3CountingMatter.totalEntropy
      (D3CountingMatter.curve (x.1.val.2,x.1.val.1) (v.2,v.1) t)) 0 =
      (Matrix.trace ((D3CountingMatter.logicalTangent (x.1.val.2,x.1.val.1) (v.2,v.1) :
        CMatrix D3CountingMatter.Logical D3CountingMatter.Logical)*
          D3CountingMatter.areaOperator x.1.val.2)).re+
      (Matrix.trace ((D3CountingMatter.logicalState x.1.val.1).matrix*
        D3CountingMatter.areaTangent (x.1.val.2,x.1.val.1) (v.2,v.1))).re+
      D3CountingMatter.slope x.1.val.1*v.1 :=
  (D3AnalyticJets.original_three_term_return delta hd (swap x.1) (v.2,v.1)).1

theorem physical_mixed_jet_return (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (k : ℕ) (v : Fin k → GrowingEncodedPhysicalAnalytic.Parameter) :
    PhysicalMixedJetPayload.recoverCoordinate delta hd k (physicalJets delta hd x) v =
      iteratedFDeriv ℝ k (fun z => GrowingEncodedPhysicalAnalytic.physicalCurve z x.2.val)
        x.1.val v := PhysicalMixedJetPayload.every_mixed_direction_return delta hd k (jetInput x) v

theorem actual_physical_norm_analytic (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    AnalyticAt ℝ (fun z => GrowingEncodedPhysicalAnalytic.physicalCurve z x.2.val) x.1.val :=
  GrowingEncodedPhysicalAnalytic.physicalCurve_analyticAt x.2.val
    (GrowingEncodedPhysicalAnalytic.box_interior delta hd (box x.1))

theorem actual_table_norm_analytic (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    AnalyticAt ℝ (fun z : D3AnalyticJets.Parameter => NominalBoundedQueryTable.nativeD3Table z.1)
      x.1.val :=
  (NominalBoundedQueryTable.nativeD3Table_analyticAt
    ⟨(D3AnalyticJets.point_chart hd x.1).1,(D3AnalyticJets.point_chart hd x.1).2.1⟩).comp analyticAt_fst

theorem actual_entropy_chart_analytic (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    AnalyticAt ℝ (fun z : D3AnalyticJets.Parameter => D3AnalyticJets.actual (z.2,z.1)) x.1.val := by
  have ha : AnalyticAt ℝ D3AnalyticJets.actual (x.1.val.2,x.1.val.1) :=
    D3AnalyticJets.actual_analyticAt
      (z := (x.1.val.2,x.1.val.1)) (D3AnalyticJets.point_chart hd (swap x.1))
  have hs : AnalyticAt ℝ (fun z : D3AnalyticJets.Parameter => (z.2,z.1)) x.1.val :=
    (analyticAt_snd : AnalyticAt ℝ (fun z : D3AnalyticJets.Parameter => z.2) x.1.val).prod
      (analyticAt_fst : AnalyticAt ℝ (fun z : D3AnalyticJets.Parameter => z.1) x.1.val)
  exact ha.comp (f := fun z : D3AnalyticJets.Parameter => (z.2,z.1)) (x := x.1.val) hs

def fixedMetadata (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    Dynamics.NativeDynamicsApplication.Metadata := ⟨[],terminal,0,t,[]⟩

def dispatched {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ)
    (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :=
  Dynamics.InternalFinalChannelDispatcher.run 0
    (Dynamics.InternalFinalChannelDispatcher.«initialize»
      (GrowingFinalDynamics.initialNative n (Stage2.NativeD3Bridge.target x.1.val.1)
        (Stage2.NativeD3Bridge.target_normalized _) (toJoint hd x).val.2
        (toJoint hd x).property.2.1) [] terminal t)

theorem actual_fixed_metadata {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ)
    (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    Dynamics.NativeDynamicsApplication.metadata (dispatched hd x n terminal t) = fixedMetadata terminal t :=
  (GrowingFinalDynamics.dispatched_word_return n _ (Stage2.NativeD3Bridge.target_normalized _)
    (toJoint hd x).val.2 (toJoint hd x).property.2.1 [] terminal t).2

def tableRead (T : NominalBoundedQueryTable.Table) :
    Operational.History.ContinuationReadouts.QueryTable := fun c P Q w v r o =>
  T ⟨c,P,Q,w,v,r,o⟩

theorem nominalTable_reify (a : Operational.Experiments.Physical.Nominal.Carrier) :
    tableRead (NominalBoundedQueryTable.nominalTable a) =
      Operational.Experiments.Physical.Nominal.quantum a := by
  funext c P Q w v r o
  exact NominalBoundedQueryTable.nominalTable_coordinate a ⟨c,P,Q,w,v,r,o⟩

theorem actual_dispatched_parent_fiber {delta : ℝ} (hd : 0 < delta) (x : Family delta) (n : ℕ)
    (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    Dynamics.NativeDynamicsApplication.quantumView (dispatched hd x n terminal t) =
      (fixedMetadata terminal t,tableRead (payload delta hd x).1.2.1) ∧
    Dynamics.NativeDynamicsApplication.geometryView (dispatched hd x n terminal t) =
      (fixedMetadata terminal t,fun c => (geometry x.1.val c).re) := by
  have h := GrowingFinalDynamics.dispatched_parent_views n
    (Stage2.NativeD3Bridge.target x.1.val.1)
    (Stage2.NativeD3Bridge.target_normalized x.1.val.1) (toJoint hd x).val.2
    (toJoint hd x).property.2.1 [] terminal t
  have hq := Operational.History.ContinuationReadouts.quantum_return
    (CoupledStageFamily.nominal (toJoint hd x) n).val
  rw [CoupledStageFamily.nominal_matrix_return] at hq
  have hg := Operational.History.ContinuationReadouts.geometry_return
    (CoupledStageFamily.nominal (toJoint hd x) n).val
  rw [CoupledStageFamily.nominal_matrix_return] at hg
  have hqr : Operational.History.ContinuationReadouts.processQuantum
      (CoupledStageFamily.returnedNative (toJoint hd x) n) = tableRead (payload delta hd x).1.2.1 := by
    rw [hq.symm,Operational.History.ContinuationReadouts.nominal_quantum,
      ← original_nominal_table_return hd x n,nominalTable_reify]
  have hgr : Operational.History.ContinuationReadouts.processGeometry
      (CoupledStageFamily.returnedNative (toJoint hd x) n) = fun c => (geometry x.1.val c).re := by
    rw [hg.symm,Operational.History.ContinuationReadouts.nominal_geometry]
    funext c
    have hc := congrArg Complex.re (original_geometry_return hd x n c)
    simpa only [Complex.ofReal_re] using hc
  have h1 : Dynamics.NativeDynamicsApplication.quantumView (dispatched hd x n terminal t) =
      (fixedMetadata terminal t,Operational.History.ContinuationReadouts.processQuantum
        (CoupledStageFamily.returnedNative (toJoint hd x) n)) := h.1
  have h2 : Dynamics.NativeDynamicsApplication.geometryView (dispatched hd x n terminal t) =
      (fixedMetadata terminal t,Operational.History.ContinuationReadouts.processGeometry
        (CoupledStageFamily.returnedNative (toJoint hd x) n)) := h.2
  constructor
  · exact h1.trans (congrArg (fun q => (fixedMetadata terminal t,q)) hqr)
  · exact h2.trans (congrArg (fun g => (fixedMetadata terminal t,g)) hgr)

def MetadataPayload (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :=
  {p : Dynamics.NativeDynamicsApplication.Metadata × Comparison // p.1 = fixedMetadata terminal t}

def payloadWithMetadata (delta : ℝ) (hd : 0 < delta) (terminal : GrowingFinalDynamics.Opcode)
    (t : ℕ) (x : Family delta) : MetadataPayload terminal t :=
  ⟨(fixedMetadata terminal t,payload delta hd x),rfl⟩

/-- This exact singleton fiber retains every metadata field. Its comparison
distance is the declared vector norm; no global topology on moving clocks is used. -/
theorem metadata_fiber_separation (terminal : GrowingFinalDynamics.Opcode) (t : ℕ)
    (x y : MetadataPayload terminal t) (h : ‖x.val.2-y.val.2‖ = 0) : x = y := by
  apply Subtype.ext
  exact Prod.ext (x.property.trans y.property.symm) (sub_eq_zero.mp (norm_eq_zero.mp h))

instance metadataFiberMetric (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    MetricSpace (MetadataPayload terminal t) :=
  MetricSpace.induced (fun x => x.val.2)
    (fun x y h => Subtype.ext (Prod.ext (x.property.trans y.property.symm) h)) inferInstance

def attachMetadata (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) (u : Comparison) :
    MetadataPayload terminal t := ⟨(fixedMetadata terminal t,u),rfl⟩

theorem attachMetadata_isometry (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    Isometry (attachMetadata terminal t) := fun _ _ => rfl

theorem payloadWithMetadata_compact (delta : ℝ) (hd : 0 < delta)
    (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    IsCompact (Set.range (payloadWithMetadata delta hd terminal t)) :=
  isCompact_range ((attachMetadata_isometry terminal t).continuous.comp (payload_continuous delta hd))

theorem actual_metadata_norm_return (delta : ℝ) (hd : 0 < delta) (x : Family delta)
    (terminal : GrowingFinalDynamics.Opcode) (t : ℕ) :
    Tendsto (fun N => attachMetadata terminal t (approximation delta hd N N x)) atTop
      (𝓝 (payloadWithMetadata delta hd terminal t x)) :=
  (attachMetadata_isometry terminal t).continuous.continuousAt.tendsto.comp
    (actual_norm_target_return delta hd x)

/-! Concrete compact-witness application to the WHOLE comparison vector. -/
def errors (delta : ℝ) (hd : 0 < delta) : GenericCompactWitness.ErrorData where
  amplification _ := 1
  initial N := initialBound delta hd N
  tail N := 4*(1/2 : ℝ)^N
  residual _ := 0
  bound := 1
  amplification_nonnegative _ := zero_le_one
  amplification_bounded _ := le_rfl
  initial_nonnegative N := initialBound_nonneg delta hd N
  tail_nonnegative N := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) N)
  residual_nonnegative _ := le_rfl
  initial_zero := initialBound_vanishes delta hd
  tail_zero := PhysicalMixedJetPayload.scaled_geometric_tendsto_zero 4
  residual_zero := tendsto_const_nhds

theorem budget_eq (delta : ℝ) (hd : 0 < delta) (N : ℕ) :
    (errors delta hd).budget N = residual delta hd N N := by
  change 1*(initialBound delta hd N+(4*(1/2 : ℝ)^N+0)) = _
  simp only [add_zero,one_mul,initialBound,residual]

def interface (delta : ℝ) (hd : 0 < delta) :
    GenericCompactWitness.PayloadInterface Comparison (Family delta) Unit
      NominalBoundedQueryTable.Table (Qubit → ℂ) Comparison where
  accepted _ := True
  payload _ x := ((payload delta hd x).1.2.1,
    ((payload delta hd x).1.2.2.1.2.2,payload delta hd x))
  target _ u := (u.1.2.1,(u.1.2.2.1.2.2,u))
  accepted_closed := isClosed_univ
  payload_continuous _ :=
    (payload_continuous delta hd).fst.snd.fst.prodMk
      ((payload_continuous delta hd).fst.snd.snd.fst.snd.snd.prodMk (payload_continuous delta hd))
  target_continuous _ :=
    (continuous_id : Continuous (id : Comparison → Comparison)).fst.snd.fst.prodMk
      ((continuous_id : Continuous (id : Comparison → Comparison)).fst.snd.snd.fst.snd.snd.prodMk continuous_id)

theorem actual_whole_vector_coverage (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    GenericCompactWitness.Coverage (interface delta hd)
      (fun N => approximation delta hd N N x) (errors delta hd).budget := by
  intro tests
  apply Eventually.of_forall
  intro N
  refine ⟨sourceApprox N x,True.intro,?_,?_⟩
  · rw [budget_eq]
    exact residual_nonneg delta hd N N
  · intro q hq
    rw [budget_eq]
    refine ⟨?_,?_,?_⟩
    · change dist (base delta hd x.1).2.1 (base delta hd x.1).2.1 ≤ _
      simpa only [dist_self] using residual_nonneg delta hd N N
    · change dist (base delta hd x.1).2.2.1.2.2 (base delta hd x.1).2.2.1.2.2 ≤ _
      simpa only [dist_self] using residual_nonneg delta hd N N
    · change dist (payload delta hd (sourceApprox N x)) (approximation delta hd N N x) ≤ _
      rw [dist_eq_norm]
      refine (actual_order_truncation_bound delta hd N N x).trans ?_
      have hi := initialBound_nonneg delta hd N
      change 4*(1/2 : ℝ)^N ≤ initialBound delta hd N+4*(1/2 : ℝ)^N
      linarith

theorem actual_compact_return (delta : ℝ) (hd : 0 < delta) (x : Family delta) :
    ∃ w : Family delta, payload delta hd w = payload delta hd x ∧ w = x := by
  obtain ⟨w,_,hw⟩ := GenericCompactWitness.compact_exact_return (interface delta hd)
    (errors delta hd) (fun N => approximation delta hd N N x) (payload delta hd x)
    (actual_norm_target_return delta hd x) (actual_whole_vector_coverage delta hd x)
  have he : payload delta hd w = payload delta hd x := congrArg (fun p => p.2.2) (hw ())
  exact ⟨w,he,payload_injective delta hd he⟩

/-! Exact finite-stage mixed-jet descent. Small norm tails are NOT used to
infer this equality: the coordinate CLM commutes with actual differentiation. -/
def stageCoordinate (n : ℕ) : GrowingEncodedPhysicalAnalytic.PhysicalStrong →L[ℝ]
    CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
      (GrowingEncodedPhysicalAnalytic.PhysicalStage n) where
  toFun A := A n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply n).comp
    (lp.uniformContinuous_coe (p := (1 : ENNReal))).continuous

def unweightedStageCoordinate (n : ℕ) := ((1/2 : ℝ)^n)⁻¹ • stageCoordinate n

theorem unweighted_physical_return (delta : ℝ) (hd : 0 < delta) (x : Family delta) (n : ℕ) :
    unweightedStageCoordinate n (payload delta hd x).2.2.1 =
      CoupledStageFamily.physical (toJoint hd x) n := by
  change ((1/2 : ℝ)^n)⁻¹ • (payload delta hd x).2.2.1 n = _
  rw [physical_target_coordinate,smul_smul,inv_mul_cancel₀
    (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0)),one_smul]

theorem finite_unweighted_bound (n : ℕ) (u : GrowingEncodedPhysicalAnalytic.PhysicalStrong) :
    ‖unweightedStageCoordinate n u‖ ≤ ((1/2 : ℝ)^n)⁻¹ * ‖u‖ := by
  change ‖((1/2 : ℝ)^n)⁻¹ • u n‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (by norm_num) n))]
  exact mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) u n)
    (inv_pos.mpr (pow_pos (by norm_num) n)).le

def stageMixed (n k : ℕ) (z : GrowingEncodedPhysicalAnalytic.Parameter) (B : Witness) :=
  (stageCoordinate n).compContinuousMultilinearMap
    (iteratedFDeriv ℝ k (fun u => GrowingEncodedPhysicalAnalytic.physicalCurve u B) z)

theorem coordinate_differentiation (n k : ℕ) (z : GrowingEncodedPhysicalAnalytic.Parameter)
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) (B : Witness) :
    iteratedFDeriv ℝ k ((stageCoordinate n) ∘
      (fun u => GrowingEncodedPhysicalAnalytic.physicalCurve u B)) z = stageMixed n k z B := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun u => GrowingEncodedPhysicalAnalytic.physicalCurve u B) z :=
    (GrowingEncodedPhysicalAnalytic.physicalCurve_analyticAt B hz).contDiffAt
  exact (stageCoordinate n).iteratedFDeriv_comp_left hc le_rfl

theorem same_stage_mixed (n k : ℕ) (z : GrowingEncodedPhysicalAnalytic.Parameter)
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) (B C : Witness)
    (he : B.val n = C.val n) : stageMixed n k z B = stageMixed n k z C := by
  have hg : ((stageCoordinate n) ∘ (fun u => GrowingEncodedPhysicalAnalytic.physicalCurve u B))
      =ᶠ[𝓝 z] ((stageCoordinate n) ∘ (fun u => GrowingEncodedPhysicalAnalytic.physicalCurve u C)) := by
    have hn : ∀ᶠ u : GrowingEncodedPhysicalAnalytic.Parameter in 𝓝 z, 0 < u.1 ∧ u.1 < 1 :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hz.1)
    filter_upwards [hn] with u hu
    change GrowingEncodedPhysicalAnalytic.physicalCurve u B n =
      GrowingEncodedPhysicalAnalytic.physicalCurve u C n
    rw [GrowingEncodedPhysicalAnalytic.physicalCurve_coordinate u ⟨hu.1.le,hu.2.le⟩,
      GrowingEncodedPhysicalAnalytic.physicalCurve_coordinate u ⟨hu.1.le,hu.2.le⟩]
    exact congrArg (fun A => ((1/2 : ℝ)^n) •
      encoded n (Stage2.NativeD3Bridge.target u.1)
        (ControlBalancing.stage n (ControlBalancing.amplitude u.2) A)) he
  have hd := (Filter.EventuallyEq.iteratedFDeriv ℝ hg k).eq_of_nhds
  rw [coordinate_differentiation n k z hz B,coordinate_differentiation n k z hz C] at hd
  exact hd

theorem stage_jet_projection (delta : ℝ) (hd : 0 < delta) (N : ℕ) (x : Family delta)
    (n : ℕ) (hn : n ≤ N) (k : ℕ) :
    stageMixed n k x.1.val x.2.val =
      stageMixed n k x.1.val (sourceApprox N x).2.val :=
  same_stage_mixed n k x.1.val
    (GrowingEncodedPhysicalAnalytic.box_interior delta hd (box x.1)) _ _
    (sourceApprox_through N x n hn).symm

theorem stageMixed_zero (n : ℕ) (z : GrowingEncodedPhysicalAnalytic.Parameter) (B : Witness) :
    stageMixed n 0 z B (fun i => Fin.elim0 i) =
      GrowingEncodedPhysicalAnalytic.physicalCurve z B n := rfl

theorem all_finite_physical_operator_projection (delta : ℝ) (hd : 0 < delta)
    (N : ℕ) (x : Family delta) (n : ℕ) (hn : n ≤ N)
    (T : CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
      (GrowingEncodedPhysicalAnalytic.PhysicalStage n)) :
    Matrix.trace (T * GrowingEncodedPhysicalAnalytic.physicalCurve x.1.val x.2.val n) =
      Matrix.trace (T * GrowingEncodedPhysicalAnalytic.physicalCurve x.1.val
        (sourceApprox N x).2.val n) := by
  have h := congrArg (fun J => Matrix.trace (T * J (fun i => Fin.elim0 i)))
    (stage_jet_projection delta hd N x n hn 0)
  simpa only [stageMixed_zero] using h

/-! F43 at each fixed physical/test support n and jet order k. Stage N really
has prefix N+n; no unsupported coordinate is silently read from a short prefix.
The reconstructed coordinate is the entire finite multilinear map, so all
complex entries and all tangent directions are retained simultaneously. -/
abbrev StageReadout (n k : ℕ) := BaseData × (CMatrix (Source n) (Source n) ×
  ContinuousMultilinearMap ℝ (fun _ : Fin k => GrowingEncodedPhysicalAnalytic.Parameter)
    (CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
      (GrowingEncodedPhysicalAnalytic.PhysicalStage n)))

def targetReadout (delta : ℝ) (hd : 0 < delta) (n k : ℕ) (x : Family delta) : StageReadout n k :=
  (base delta hd x.1,(x.2.val.val n,stageMixed n k x.1.val x.2.val))

def finiteReadout (delta : ℝ) (hd : 0 < delta) (n k N : ℕ)
    (u : FiniteFamily delta (N+n)) : StageReadout n k :=
  (base delta hd u.1,(u.2.val ⟨n,by omega⟩,
    stageMixed n k u.1.val (extendCentered u.2).val))

theorem finite_readout_projection (delta : ℝ) (hd : 0 < delta) (n k N : ℕ) (x : Family delta) :
    finiteReadout delta hd n k N (project delta (N+n) x) = targetReadout delta hd n k x := by
  dsimp only [finiteReadout,targetReadout]
  apply Prod.ext (α := BaseData)
    (β := CMatrix (Source n) (Source n) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => GrowingEncodedPhysicalAnalytic.Parameter)
        (CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
          (GrowingEncodedPhysicalAnalytic.PhysicalStage n)))
  · rfl
  apply Prod.ext (α := CMatrix (Source n) (Source n))
    (β := ContinuousMultilinearMap ℝ (fun _ : Fin k => GrowingEncodedPhysicalAnalytic.Parameter)
      (CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
        (GrowingEncodedPhysicalAnalytic.PhysicalStage n)))
  · rfl
  exact same_stage_mixed n k x.1.val
    (GrowingEncodedPhysicalAnalytic.box_interior delta hd (box x.1)) _ _
    (extendCentered_exact (projectCentered (N+n) x.2) n (by omega))

def tower (delta : ℝ) (hd : 0 < delta) (n k : ℕ) :
    GenericCompactWitness.InverseTower ℕ Unit (Family delta) (Family delta)
      (StageReadout n k) (fun N => FiniteFamily delta (N+n)) where
  compare i j hij := InteriorFamilyAdmission.compare (Nat.add_le_add_right hij n)
  projection N := project delta (N+n)
  stage N := finiteReadout delta hd n k N
  quotient := id
  covers _ _ := True

theorem tower_projection (delta : ℝ) (hd : 0 < delta) (n k : ℕ) :
    GenericCompactWitness.ProjectionLaw (tower delta hd n k) :=
  fun i j hij x => projections_commute (Nat.add_le_add_right hij n) x

theorem tower_coherent (delta : ℝ) (hd : 0 < delta) (n k : ℕ) :
    GenericCompactWitness.Coherent (tower delta hd n k) := ⟨fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem tower_stage (delta : ℝ) (hd : 0 < delta) (n k : ℕ) :
    GenericCompactWitness.StageLaw (tower delta hd n k) := by
  intro i j hij u
  dsimp only [tower,finiteReadout]
  apply Prod.ext (α := BaseData)
    (β := CMatrix (Source n) (Source n) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => GrowingEncodedPhysicalAnalytic.Parameter)
        (CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
          (GrowingEncodedPhysicalAnalytic.PhysicalStage n)))
  · rfl
  apply Prod.ext (α := CMatrix (Source n) (Source n))
    (β := ContinuousMultilinearMap ℝ (fun _ : Fin k => GrowingEncodedPhysicalAnalytic.Parameter)
      (CMatrix (GrowingEncodedPhysicalAnalytic.PhysicalStage n)
        (GrowingEncodedPhysicalAnalytic.PhysicalStage n)))
  · rfl
  apply same_stage_mixed n k u.1.val
    (GrowingEncodedPhysicalAnalytic.box_interior delta hd (box u.1))
  change (extendCentered (InteriorFamilyAdmission.compare
    (Nat.add_le_add_right hij n) u).2).val.val n = (extendCentered u.2).val.val n
  exact (extendCentered_exact _ n (by omega)).trans (extendCentered_exact u.2 n (by omega)).symm

theorem actual_route_error_zero (delta : ℝ) (hd : 0 < delta) (n k i j : ℕ) (hij : i ≤ j)
    (u : FiniteFamily delta (j+n)) :
    dist ((tower delta hd n k).stage i ((tower delta hd n k).compare i j hij u))
      ((tower delta hd n k).stage j u) = 0 := by
  rw [tower_stage delta hd n k i j hij u]
  exact dist_self _

theorem actual_route_amplification (N : ℕ) :
    (∏ _j ∈ Finset.range N, (1+(0 : ℝ))) = 1 := by
  simp only [add_zero,Finset.prod_const_one]

theorem concrete_f43_target_return (delta : ℝ) (hd : 0 < delta) (n k : ℕ) :
    GenericCompactWitness.Stable (tower delta hd n k) atTop (errors delta hd).budget ∧
      ∃! f, GenericCompactWitness.Compatible (tower delta hd n k) f ∧
        ∀ x, f x = targetReadout delta hd n k x := by
  apply GenericCompactWitness.f43_target_return (tower delta hd n k)
    (tower_projection delta hd n k) (tower_stage delta hd n k) (tower_coherent delta hd n k)
    (fun _ => ⟨0,True.intro⟩) (fun x => ⟨x,rfl⟩) 0 (errors delta hd)
    (targetReadout delta hd n k)
  · exact finite_readout_projection delta hd n k 0
  · intro x y h
    exact congrArg (targetReadout delta hd n k) h

theorem finite_test_cofinal (tests : Finset (ℕ × ℕ)) :
    ∃ N : ℕ, ∀ t ∈ tests, t.1 ≤ N ∧ t.2 < N := by
  refine ⟨(tests.sup (fun t => max t.1 t.2))+1,?_⟩
  intro t ht
  have hb : max t.1 t.2 ≤ tests.sup (fun t => max t.1 t.2) :=
    Finset.le_sup (f := fun t : ℕ × ℕ => max t.1 t.2) ht
  exact ⟨by omega,by omega⟩

theorem finite_mixed_test_projection (delta : ℝ) (hd : 0 < delta) (tests : Finset (ℕ × ℕ)) :
    ∃ N : ℕ, ∀ L, N ≤ L → ∀ x : Family delta, ∀ t ∈ tests,
      stageMixed t.1 t.2 x.1.val x.2.val =
        stageMixed t.1 t.2 x.1.val (sourceApprox L x).2.val := by
  obtain ⟨N,hN⟩ := finite_test_cofinal tests
  refine ⟨N,?_⟩
  intro L hL x t ht
  exact stage_jet_projection delta hd L x t.1 ((hN t ht).1.trans hL) t.2

/-- Concrete closure for the frozen INTERIOR application. Actual preparation,
all-question/derivative dictionaries and controls are the named return
theorems above; this is not a universal ambient-family or Final-word claim. -/
theorem declared_interior_application (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1/2) :
    (Set.range (payload delta hd)).Nonempty ∧
    IsCompact (Set.range (payload delta hd)) ∧ IsClosed (validity delta hd) ∧
    (∀ N, Function.Surjective (project delta N)) ∧
    (∀ x : Family delta, Tendsto (fun N => approximation delta hd N N x) atTop
      (𝓝 (payload delta hd x))) ∧
    (∀ n k, GenericCompactWitness.Stable (tower delta hd n k) atTop (errors delta hd).budget ∧
      ∃! f, GenericCompactWitness.Compatible (tower delta hd n k) f ∧
        ∀ x, f x = targetReadout delta hd n k x) :=
  ⟨payload_nonempty delta hd hu,payload_compact delta hd,validity_closed delta hd,
    finite_centered_surjective delta,actual_norm_target_return delta hd,
    concrete_f43_target_return delta hd⟩

theorem aor_escape_control : ¬ ∃ w : ℝ, CompactWitness.escapeRelation 0 w :=
  CompactWitness.escape_no_zero

theorem weak_projection_control :
    ¬ ∃ l : CompactWitness.FullPayload ℝ ℝ ℝ,
      Tendsto CompactWitness.fullControl atTop (𝓝 l) := CompactWitness.full_control_no_limit

theorem persistent_initial_control :
    ¬ Tendsto (CompactWitness.errorBudget (fun _ => 1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0)) atTop (𝓝 (0 : ℝ)) :=
  CompactWitness.persistent_initial_not_vanishing

end SixBirdsQGGR.Continuum.InteriorFamilyApplication

#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.payload_compact
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.validity_closed
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.full_norm_budget
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_initial_reconstruction_bound
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_order_truncation_bound
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.residual_vanishes
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_norm_target_return
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.original_fullD3_target
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.original_nominal_table_return
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_fixed_metadata
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_dispatched_parent_fiber
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_metadata_norm_return
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.actual_compact_return
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.same_stage_mixed
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.concrete_f43_target_return
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.finite_mixed_test_projection
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.declared_interior_application
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.aor_escape_control
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.weak_projection_control
#print axioms SixBirdsQGGR.Continuum.InteriorFamilyApplication.persistent_initial_control
