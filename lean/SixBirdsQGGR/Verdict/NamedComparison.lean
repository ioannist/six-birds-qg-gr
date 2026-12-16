import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Process.OriginalStrictWitness.StrictWitnessEndpoint

/-! P6142 SOURCE ONLY: exact current-comparison defect, original accepted L3
benchmark adapter, and return of the repaired named comparison. No physical
Stage4 JOIN certificate, full semantic coverage or original-row promotion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison
open Process Mediation Packages

/-- A literal shared order-factor equivalence, with no silent identification
of disjoint systems. -/
def layout : Fin 2 ≃ Qubit × Fin 1 where
  toFun i := (i,0)
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨i,j⟩; have h : j=0 := Subsingleton.elim _ _; subst j; rfl

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 0) (Fin 2) :=
  ⟨Fin.elim0,Fin.elim0,fun c => Fin.elim0 c⟩
def core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,0,alphabet,[],none,.shared 1 layout,.quantum⟩
def matter : Density Classification.Path := Density.basis (0,0)
def preparation (psi : Qubit → ℂ) (hpsi : Normalized psi) (rho : Density Qubit) :
    FrozenCarrier.Preparation core := ⟨matter,rho,psi,hpsi⟩

def identityPrimitive : LocalPrimitive := ⟨1,by change (1 : CMatrix Qubit Qubit)ᴴ*1=1; simp only [Matrix.conjTranspose_one,Matrix.one_mul]⟩
/-- Raw unitary source data are enough for this comparison applicability test.
No row SourceHypotheses or physical gravitational model is asserted here. -/
def temporal : TemporalSource where
  a1 := identityPrimitive
  b1 := identityPrimitive
  a2 := identityPrimitive
  b2 := identityPrimitive
  operation := 1
  legal := by change (1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path))ᴴ*1=1; simp only [Matrix.conjTranspose_one,Matrix.one_mul]
  events _ _ := (0,fun _ => 0)
  choiceX _ := 1/2
  choiceY _ := 1/2
  jointChoices _ _ := 1/4
  jointChoicesGivenSource _ _ _ := 1/4
  localizationRadius _ _ := 0

def model : Model where
  core := core
  point := preparation WitnessModel.target WitnessModel.target_normalized WitnessModel.control
  domain := ⟨none,none,none,false⟩
  referenceMediator := WitnessModel.control
  temporal := temporal
  temporalWord := []
  force := ⟨0,1,1,1,fun _ => 0,1⟩
  spectral := ⟨.otherNoise,1,1,0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator := Fin.elim0
  gravityCode := Fin.elim0
  duration := Fin.elim0
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 32768

theorem every_preparation_allowed (p : FrozenCarrier.Preparation core) : allowed model p := by
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro h
  cases h

theorem benchmark_admitted (r : Row) : admitted r model := by
  refine ⟨trivial,every_preparation_allowed _,?_,?_⟩
  · intro c
    exact Fin.elim0 c
  · intro q hq
    cases hq

theorem benchmark_shared_word : SharedWordLaw model := by
  refine ⟨1,layout,rfl,?_⟩
  change (1 : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2))=
    ((1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path)) ⊗ₖ
      (1 : CMatrix (Fin 1) (Fin 1))).submatrix (sharedLayout model layout) (sharedLayout model layout)
  rw [Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

def reached (psi : Qubit → ℂ) (hpsi : Normalized psi) (rho : Density Qubit) : State model :=
  actualState model ⟨preparation psi hpsi rho,every_preparation_allowed _⟩
def dataState (d : Parents.Data) : State model := reached d.target d.normalized d.control

theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=p.matter.matrix ⊗ₖ p.mediator.matrix := by
  change (1 : CMatrix (Classification.Path × Fin core.mediatorSize) (Classification.Path × Fin core.mediatorSize))*
    (p.matter.matrix ⊗ₖ p.mediator.matrix)*1ᴴ=_
  simp

theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1, p.mediator.matrix i j)=p.mediator.matrix i j
  simp

theorem reached_native (psi : Qubit → ℂ) (hpsi : Normalized psi) (rho : Density Qubit) :
    (reached psi hpsi rho).val.1=matter.matrix ⊗ₖ rho.matrix := native_matrix _
theorem reached_process (psi : Qubit → ℂ) (hpsi : Normalized psi) (rho : Density Qubit) :
    (reached psi hpsi rho).val.2=switch psi rho.matrix := by
  change switch psi (FrozenCarrier.orderControl core (preparation psi hpsi rho)).matrix=_
  rw [control_matrix]; rfl

def nativeMediator (X : Object model) : CMatrix Qubit Qubit :=
  partialTraceRight (X.1.submatrix (Equiv.prodComm Classification.Path Qubit).symm
    (Equiv.prodComm Classification.Path Qubit).symm)

theorem native_mediator_return (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (rho : Density Qubit) : nativeMediator (reached psi hpsi rho).val=rho.matrix := by
  unfold nativeMediator
  rw [reached_native]
  ext i j
  change (∑ b : Classification.Path, matter.matrix b b*rho.matrix i j)=rho.matrix i j
  rw [← Finset.sum_mul]
  change Matrix.trace matter.matrix*rho.matrix i j=rho.matrix i j
  rw [matter.trace_one,one_mul]

theorem reached_quantum (psi : Qubit → ℂ) (hpsi : Normalized psi) (rho : Density Qubit) :
    quantum model (reached psi hpsi rho)=
      (matter.matrix,conditionalComb (switch psi rho.matrix),deltaD model.spectral) := by
  apply Prod.ext
  · change partialTraceRight (reached psi hpsi rho).val.1=matter.matrix
    rw [reached_native]
    ext i j
    simp only [partialTraceRight,Matrix.kroneckerMap_apply,← Finset.mul_sum]
    change matter.matrix i j*Matrix.trace rho.matrix=matter.matrix i j
    rw [rho.trace_one,mul_one]
  · exact Prod.ext (congrArg conditionalComb (reached_process psi hpsi rho)) rfl

theorem data_quantum (d : Parents.Data) : quantum model (dataState d)=
    (matter.matrix,Parents.qQ d.point,deltaD model.spectral) := reached_quantum _ _ _

theorem data_geometry (d : Parents.Data) : geometry model (dataState d)=
    ((Sum.inl (fun c => (Parents.qG d.point c).re) : FrozenCarrier.GravityValue.{0} core),
      Parents.qG d.point,model.force.potential,deltaN model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => (nativeMediator (dataState d).val c c).re)=_
    change Sum.inl (fun c => (nativeMediator (reached d.target d.normalized d.control).val c c).re)=_
    rw [native_mediator_return]
    apply congrArg Sum.inl
    funext c
    exact congrArg Complex.re (Parents.qG_point d c).symm
  · apply Prod.ext
    · change sectorWeight (reached d.target d.normalized d.control).val.2=Parents.qG d.point
      rw [reached_process]
      rfl
    · rfl

/-- Exact frozen P6102 comparison, retained solely as the comparison countercontrol. -/
def oldComparison (j : State model) : Object model := (j.val.1,dephase j.val.2)
def fixedTargetRecovery (X : Object model) : CMatrix Wire Wire :=
  switch WitnessModel.target (nativeMediator X)

theorem old_recovers_full_fixed_target (rho : Density Qubit) :
    fixedTargetRecovery (oldComparison (reached WitnessModel.target WitnessModel.target_normalized rho))=
      (reached WitnessModel.target WitnessModel.target_normalized rho).val.2 := by
  change switch WitnessModel.target
    (nativeMediator (reached WitnessModel.target WitnessModel.target_normalized rho).val)=_
  rw [native_mediator_return,reached_process]

/-- Every process observable on this fixed-target full-density regime descends
through the OLD comparison: the native component contains the erased copy. -/
theorem old_all_process_observables_factor {Y : Type*} (f : CMatrix Wire Wire → Y) :
    FactorsOnImage (fun rho : Density Qubit => oldComparison
      (reached WitnessModel.target WitnessModel.target_normalized rho))
      (fun rho => f (switch WitnessModel.target rho.matrix)) := by
  refine ⟨fun X => f (fixedTargetRecovery X.val),?_⟩
  intro rho
  change f (switch WitnessModel.target rho.matrix)=
    f (fixedTargetRecovery (oldComparison (reached WitnessModel.target WitnessModel.target_normalized rho)))
  rw [old_recovers_full_fixed_target,reached_process]

/-- The old comparison separates exactly the accepted L3 reference pair that
its original named classical-order comparison is required to identify. -/
theorem old_comparison_separates_original_pair :
    oldComparison (dataState WitnessModel.referenceData)≠
      oldComparison (dataState WitnessModel.dephasedData) := by
  intro h
  have hr := congrArg fixedTargetRecovery h
  change fixedTargetRecovery (oldComparison (reached WitnessModel.target
    WitnessModel.target_normalized WitnessModel.control))=
    fixedTargetRecovery (oldComparison (reached WitnessModel.target
      WitnessModel.target_normalized (diagonalDensity WitnessModel.control))) at hr
  rw [old_recovers_full_fixed_target,old_recovers_full_fixed_target,
    reached_process,reached_process] at hr
  change switch WitnessModel.target WitnessModel.control.matrix=
    switch WitnessModel.target (diagonalControl WitnessModel.control.matrix) at hr
  rw [← dephase_switch] at hr
  have hw := congrArg WitnessModel.readout hr
  change WitnessModel.readout WitnessModel.coherent=
    WitnessModel.readout WitnessModel.classical at hw
  rw [WitnessModel.coherent_value,WitnessModel.classical_value] at hw
  norm_num at hw

theorem old_original_copy_defect :
    quantum model (dataState WitnessModel.referenceData)=
      quantum model (dataState WitnessModel.dephasedData) ∧
    geometry model (dataState WitnessModel.referenceData)=
      geometry model (dataState WitnessModel.dephasedData) ∧
    dephase (dataState WitnessModel.referenceData).val.2=
      dephase (dataState WitnessModel.dephasedData).val.2 ∧
    oldComparison (dataState WitnessModel.referenceData)≠
      oldComparison (dataState WitnessModel.dephasedData) := by
  refine ⟨?_,?_,?_,old_comparison_separates_original_pair⟩
  · rw [data_quantum,data_quantum,WitnessModel.reference_same_parents.1]
  · rw [data_geometry,data_geometry,WitnessModel.reference_same_parents.2]
  · change dephase (reached WitnessModel.target WitnessModel.target_normalized WitnessModel.control).val.2=
      dephase (reached WitnessModel.target WitnessModel.target_normalized
        (diagonalDensity WitnessModel.control)).val.2
    rw [reached_process,reached_process]
    change dephase (switch WitnessModel.target WitnessModel.control.matrix)=
      dephase (switch WitnessModel.target (diagonalControl WitnessModel.control.matrix))
    rw [← dephase_switch]
    exact WitnessModel.equal_dephasing

theorem pinched_product (p : FrozenCarrier.Preparation core) :
    nativeOrderPinch model (p.matter.matrix ⊗ₖ p.mediator.matrix)=
      p.matter.matrix ⊗ₖ diagonalControl p.mediator.matrix := by
  ext ⟨a,g⟩ ⟨b,h⟩
  rw [nativeOrderPinch_entry]
  change (if g=h then p.matter.matrix a b*p.mediator.matrix g h else 0)=_
  by_cases he : g=h
  · subst h; simp [Matrix.kroneckerMap_apply,diagonalControl]
  · simp [he,Matrix.kroneckerMap_apply,diagonalControl,Matrix.diagonal_apply]

theorem comparison_reached (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (rho : Density Qubit) : comparison model (reached psi hpsi rho)=
      (matter.matrix ⊗ₖ diagonalControl rho.matrix,dephase (switch psi rho.matrix)) := by
  apply Prod.ext
  · change nativeOrderPinch model (reached psi hpsi rho).val.1=_
    rw [reached_native]
    exact pinched_product (preparation psi hpsi rho)
  · exact congrArg dephase (reached_process psi hpsi rho)

/-- Native classical correlations are encoded by the ORIGINAL dephased process
on this adapter, rather than supplied as an independent coherence channel. -/
def classicalObject (W : CMatrix Wire Wire) : Object model :=
  (matter.matrix ⊗ₖ Matrix.diagonal (sectorWeight W),W)

theorem comparison_data (d : Parents.Data) :
    comparison model (dataState d)=classicalObject (dephase d.point.val) := by
  change comparison model (reached d.target d.normalized d.control)=_
  rw [comparison_reached]
  apply Prod.ext
  · apply congrArg (fun M : CMatrix Qubit Qubit => matter.matrix ⊗ₖ M)
    change diagonalControl d.control.matrix=
      Matrix.diagonal (sectorWeight (dephase (switch d.target d.control.matrix)))
    rw [Dynamics.TrackBFullMatrixParents.sectorWeight_dephase]
    apply congrArg Matrix.diagonal
    funext c
    exact (sectorWeight_switch d.target d.normalized d.control.matrix c).symm
  · rfl

def adapter (n : Operational.Experiments.Physical.Nominal.PositiveCarrier) : State model :=
  dataState (Parents.sourceData (Operational.Experiments.Physical.Nominal.positiveRepresent n))

theorem adapter_process (n : Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    (adapter n).val.2=(Operational.Experiments.Physical.Nominal.positiveRepresent n).val := by
  rw [adapter,dataState,reached_process]
  exact (Parents.sourceData_matrix _).symm

/-- Literal equality to the ORIGINAL named L3 refinement, with full nominal
positive family and independently variable target/control retained. -/
theorem original_comparison_return (n : Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    comparison model (adapter n)=classicalObject (Operational.Experiments.Physical.Nominal.Join.refinement n) := by
  rw [adapter,comparison_data]
  apply congrArg classicalObject
  exact congrArg dephase (Parents.sourceData_matrix _).symm

theorem original_named_kernel (n k : Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    comparison model (adapter n)=comparison model (adapter k) ↔
      Operational.Experiments.Physical.Nominal.Join.refinement n=Operational.Experiments.Physical.Nominal.Join.refinement k := by
  rw [original_comparison_return,original_comparison_return]
  constructor
  · exact fun h => congrArg Prod.snd h
  · exact congrArg classicalObject

/-- The accepted operational/table parent identifications are reused, and BOTH
literal expanded parent maps are retained by the repaired comparison. -/
theorem original_parent_return (n : Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    Operational.Experiments.Physical.Nominal.Join.quantumProjection (adapter n).val.2=Operational.Experiments.Physical.Nominal.quantumParent n ∧
    Operational.Experiments.Physical.Nominal.Join.geometryProjection (adapter n).val.2=Operational.Experiments.Physical.Nominal.geometryParent n ∧
    quantumObject model (comparison model (adapter n))=quantum model (adapter n) ∧
    geometryObject model (comparison model (adapter n))=geometry model (adapter n) := by
  refine ⟨?_,?_,(comparison_parent_return model (adapter n)).1,
    (comparison_parent_return model (adapter n)).2⟩
  · rw [adapter_process]
    exact Operational.Experiments.Physical.Nominal.Join.quantum_projection n
  · rw [adapter_process]
    exact Operational.Experiments.Physical.Nominal.Join.geometry_projection n

theorem original_pair_same_comparison :
    comparison model (adapter Operational.Experiments.Physical.Nominal.Join.coherent)=comparison model (adapter Operational.Experiments.Physical.Nominal.Join.classical) :=
  (original_named_kernel _ _).mpr Operational.Experiments.Physical.Nominal.Join.same_refinement

theorem original_measured_nonfactor :
    ¬ FactorsOnImage (fun n : Operational.Experiments.Physical.Nominal.PositiveCarrier => comparison model (adapter n))
      OriginalStrictWitness.terminalProbe := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨Operational.Experiments.Physical.Nominal.Join.coherent,Operational.Experiments.Physical.Nominal.Join.classical,original_pair_same_comparison,?_⟩
  rw [OriginalStrictWitness.actual_canonical_values.1,
    OriginalStrictWitness.actual_canonical_values.2.1]
  norm_num

theorem original_schedule_return (n : Operational.Experiments.Physical.Nominal.PositiveCarrier) :
    schedule model (adapter n)=([],[]) ∧
    Operational.Experiments.Physical.Nominal.Join.schedule n=⟨[],[],.stop⟩ :=
  ⟨rfl,Operational.Experiments.Physical.Nominal.Join.canonical_schedule n⟩

theorem original_measured_schedule_nonfactor :
    ¬ FactorsOnImage (fun n : Operational.Experiments.Physical.Nominal.PositiveCarrier =>
      (comparison model (adapter n),schedule model (adapter n)))
      OriginalStrictWitness.terminalProbe := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨Operational.Experiments.Physical.Nominal.Join.coherent,
    Operational.Experiments.Physical.Nominal.Join.classical,?_,?_⟩
  · change (comparison model (adapter Operational.Experiments.Physical.Nominal.Join.coherent),
      ([],[]))=(comparison model (adapter Operational.Experiments.Physical.Nominal.Join.classical),([],[]))
    exact Prod.ext original_pair_same_comparison rfl
  · rw [OriginalStrictWitness.actual_canonical_values.1,
      OriginalStrictWitness.actual_canonical_values.2.1]
    norm_num

/-- A range/application law is earned on this identity native regime. It is
not asserted for arbitrary frozen words, couplings, domains or model classes. -/
def dephasedPreparation (p : FrozenCarrier.Preparation core) : FrozenCarrier.Preparation core :=
  {p with mediator := diagonalDensity p.mediator}

theorem preparation_route (p : FrozenCarrier.Preparation core) :
    FrozenCarrier.jointReadout core (dephasedPreparation p)=
      dephaseObject model (FrozenCarrier.jointReadout core p) := by
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core (dephasedPreparation p)).matrix=
      nativeOrderPinch model (FrozenCarrier.nativeOutput core p).matrix
    rw [native_matrix,native_matrix,pinched_product]
    rfl
  · change switch p.target (FrozenCarrier.orderControl core (dephasedPreparation p)).matrix=
      dephase (switch p.target (FrozenCarrier.orderControl core p).matrix)
    rw [control_matrix,control_matrix,dephase_switch]
    rfl

def action (j : State model) : State model :=
  let p : Preparation model := Classical.choose j.property
  actualState model ⟨dephasedPreparation p.val,every_preparation_allowed _⟩

theorem action_route (j : State model) :
    represented model (action j)=dephaseObject model (represented model j) := by
  have hp : FrozenCarrier.jointReadout core (Classical.choose j.property).val=j.val :=
    Classical.choose_spec j.property
  change FrozenCarrier.jointReadout core
    (dephasedPreparation (Classical.choose j.property).val)=_
  rw [preparation_route,hp]
  rfl

/-- Exact accepted L3 certificate is carried at its ORIGINAL positive native
scope; only its named-comparison applicability is proved here. This does not
assert a new ConcreteSemantics.JoinPredicate or physical Stage4 row. -/
theorem original_benchmark_return :
    Operational.Experiments.Physical.Nominal.Join.Funded.candidate.Certificate ∧
    (∀ n : Operational.Experiments.Physical.Nominal.PositiveCarrier,
      comparison model (adapter n)=classicalObject (Operational.Experiments.Physical.Nominal.Join.refinement n)) ∧
    ¬ FactorsOnImage (fun n : Operational.Experiments.Physical.Nominal.PositiveCarrier =>
      (comparison model (adapter n),schedule model (adapter n)))
      OriginalStrictWitness.terminalProbe :=
  ⟨OriginalStrictWitness.original_strict_certificate,original_comparison_return,
    original_measured_schedule_nonfactor⟩

end SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison
end

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.old_recovers_full_fixed_target
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.old_comparison_separates_original_pair
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_named_kernel
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_benchmark_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.action_route

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.every_preparation_allowed
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.benchmark_admitted
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.benchmark_shared_word
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.native_matrix
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.control_matrix
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.reached_native
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.reached_process
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.native_mediator_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.reached_quantum
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.data_quantum
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.data_geometry
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.old_all_process_observables_factor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.old_original_copy_defect
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.pinched_product
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.comparison_reached
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.comparison_data
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.adapter_process
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_comparison_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_parent_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_pair_same_comparison
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_measured_nonfactor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_schedule_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.original_measured_schedule_nonfactor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.NamedComparison.preparation_route
