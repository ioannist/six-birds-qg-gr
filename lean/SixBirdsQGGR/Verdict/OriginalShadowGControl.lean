import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness

/-! General-Model preparation-regime countercontrol, from frozen P6169 in the
UNCHANGED original universe. The raw interacting bus, all generators/sources,
literal parents, menu and all future-word quantifiers are retained. The Domain
selects one prepared input BEFORE a label is tested. This is NOT the named
hybrid family, whose independently variable matter obligation remains open.
The positive parent and all208 exact imports are qualified before this first owner.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalShadowGControl
open Process Mediation Packages ConcreteSemantics PositivePackage FixedMediatorWords

abbrev half := PositiveBusBridge.halfMediator
def rawPoint : FrozenCarrier.Preparation PositiveBusBridge.core :=
  ⟨Classification.productInput,half,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩

/-- Only raw input-domain choices differ. In particular, core/alphabet/word,
generator/duration/gravityCode, referenceMediator, access and menu do not. -/
def model : Model := {Frame.model with
  point := rawPoint
  domain := ⟨some rawPoint.matter,
    some ⟨rawPoint.target,rawPoint.target_normalized⟩,some half,true⟩}

theorem half_diagonal (c : Process.Qubit) : half.matrix c c=(1/2 : ℂ) :=
  OriginalNullWitness.half_diagonal c
theorem half_offdiagonal (i j : Process.Qubit) (h : i≠j) : half.matrix i j=0 :=
  OriginalNullWitness.half_offdiagonal i j h
theorem half_diagonal_control : diagonalControl half.matrix=half.matrix := by
  ext i j
  by_cases h : i=j
  · subst j; simp [diagonalControl]
  · simp [diagonalControl,Matrix.diagonal_apply,h,half_offdiagonal i j h]

/-- Full allowed-preparation characterization, including the mediator
positive-order requirement; not an informal restriction of a State type. -/
theorem allowed_iff (p : FrozenCarrier.Preparation PositiveBusBridge.core) :
    allowed model p ↔ p=rawPoint := by
  constructor
  · intro h
    have hρ : p.matter=rawPoint.matter := h.1
    have hψ : p.target=rawPoint.target := congrArg Subtype.val h.2.1
    have hM : p.mediator=rawPoint.mediator := h.2.2.1
    cases p with
    | mk rho sigma psi hn =>
      change rho=rawPoint.matter at hρ
      change sigma=rawPoint.mediator at hM
      change psi=rawPoint.target at hψ
      subst rho; subst sigma; subst psi
      rfl
  · intro h
    subst p
    refine ⟨rfl,rfl,rfl,trivial,?_⟩
    intro _ c
    change 0<((FrozenCarrier.orderControl PositiveBusBridge.core rawPoint).matrix c c).re
    rw [PositiveBusBridge.control_matrix]
    change 0<(half.matrix c c).re
    rw [half_diagonal]
    norm_num

def canonicalPreparation : Preparation model := ⟨rawPoint,(allowed_iff _).mpr rfl⟩
def canonicalState : State model := actualState model canonicalPreparation

/-- The full literal matrix-image State is a singleton as a PROVED consequence
of the raw Domain fields. Its ambient native/process representation is unchanged. -/
theorem state_eq (j : State model) : j=canonicalState := by
  obtain ⟨p,hp⟩ := j.property
  apply Subtype.ext
  rw [← hp]
  change FrozenCarrier.jointReadout PositiveBusBridge.core p.val=_
  rw [(allowed_iff p.val).mp p.property]
  rfl
theorem states_equal (j k : State model) : j=k :=
  (state_eq j).trans (state_eq k).symm

/-- The literal comparison is physically implemented by identity on this
regime because BOTH original matrix components are already pinched. -/
theorem represented_fixed (j : State model) : dephaseObject model j.val=j.val := by
  rw [state_eq j]
  apply Prod.ext
  · change nativeOrderPinch PositiveBusBridge.model
      (FrozenCarrier.nativeOutput PositiveBusBridge.core rawPoint).matrix=
        (FrozenCarrier.nativeOutput PositiveBusBridge.core rawPoint).matrix
    rw [PositiveBusBridge.pinched_native,PositiveBusBridge.native_matrix]
    change (PositiveBusBridge.cz*rawPoint.matter.matrix*PositiveBusBridge.czᴴ) ⊗ₖ
      diagonalControl half.matrix=_
    rw [half_diagonal_control]
    rfl
  · change dephase (switch rawPoint.target
      (FrozenCarrier.orderControl PositiveBusBridge.core rawPoint).matrix)=
        switch rawPoint.target (FrozenCarrier.orderControl PositiveBusBridge.core rawPoint).matrix
    simp only [PositiveBusBridge.control_matrix,dephase_switch]
    change switch rawPoint.target (diagonalControl half.matrix)=switch rawPoint.target half.matrix
    rw [half_diagonal_control]

def liftA (_ : Set.range (quantum model)) : State model := canonicalState
def liftB (_ : Set.range (geometry model)) : State model := canonicalState
def liftR (_ : Set.range (represented model)) : State model := canonicalState
theorem liftA_section (a : Set.range (quantum model)) : quantum model (liftA a)=a.val := by
  obtain ⟨j,hj⟩ := a.property
  exact (congrArg (quantum model) (state_eq j)).symm.trans hj
theorem liftB_section (a : Set.range (geometry model)) : geometry model (liftB a)=a.val := by
  obtain ⟨j,hj⟩ := a.property
  exact (congrArg (geometry model) (state_eq j)).symm.trans hj
theorem liftR_section (a : Set.range (represented model)) : represented model (liftR a)=a.val := by
  obtain ⟨j,hj⟩ := a.property
  exact (congrArg (represented model) (state_eq j)).symm.trans hj

def package : Package model where
  laws := {
    qU := represented model
    interpretA := id
    observeA := quantum model
    interpretB := id
    observeB := geometry model
    πA := quantumObject model
    πB := geometryObject model
    routeUA := dephaseObject model
    routeUB := dephaseObject model
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer model
    statusU := claimAnswer model
    translateA := fun f => f ∘ quantum model
    translateB := fun f => f ∘ geometry model
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j)
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ a b,(Sum.inl a : Claim model)≠Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action _ := id
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Actual restored-M entangling bus; selected plusplus, target and fair diagonal M; general Model control"
  auditEntries := [6169]

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j
  exact (represented_fixed j).symm
theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j := (state_eq j).symm
theorem package_formed : package.Formed :=
  ⟨fun j _ => (state_eq j).symm,fun j _ => (state_eq j).symm,fun j _ => package_ER j⟩
theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨⟨fun j _ => (state_eq j).symm,fun j _ => (state_eq j).symm⟩,
      ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
      ⟨fun _ => rfl,fun _ => rfl⟩,
      ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩
theorem package_routes : package.ProtocolRoutes :=
  ⟨fun j => represented_fixed j,fun j => represented_fixed j⟩
theorem package_declared : package.Declared := by
  change ("Actual restored-M entangling bus; selected plusplus, target and fair diagonal M; general Model control" : String)≠"" ∧ ([6169] : List ℕ)≠[]
  decide
theorem actual_base_lawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,
    package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

/-- The source plan itself remains the actual frozen plan. Its independent
seed types are the exact Domain-selected types; no stronger payload is claimed. -/
theorem actual_source_independence :
    (sourcePlan model).Independent (quantum model) (geometry model) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    let a : QuantumSeed model := ⟨⟨rawPoint.matter,rfl⟩,
      ⟨⟨rawPoint.target,rawPoint.target_normalized⟩,rfl⟩⟩
    let b : GeometrySeed model := ⟨rawPoint.mediator,canonicalPreparation.property.2.2⟩
    exact ⟨(a,b,()),states_equal _ j⟩
  · intro a b u
    have hb : b.val=half := b.property.1
    change ((FrozenCarrier.quantumParent PositiveBusBridge.core
      (seedPreparation model a b).val).1,
      (FrozenCarrier.quantumParent PositiveBusBridge.core (seedPreparation model a b).val).2,
      deltaD model.spectral)=_
    change ((FrozenCarrier.quantumParent PositiveBusBridge.core
      ⟨a.1.val,b.val,a.2.val.val,a.2.val.property⟩).1,
      (FrozenCarrier.quantumParent PositiveBusBridge.core
        ⟨a.1.val,b.val,a.2.val.val,a.2.val.property⟩).2,deltaD model.spectral)=_
    rw [hb]
    rfl
  · intro a b u
    let p := seedPreparation model a b
    let q := {FrozenCarrier.referencePreparation PositiveBusBridge.core with mediator := b.val}
    have he := PositiveBusBridge.geometry_parent_noninterference p.val q rfl
    change ((FrozenCarrier.geometryParent.{0} PositiveBusBridge.core p.val).1,
      (FrozenCarrier.geometryParent.{0} PositiveBusBridge.core p.val).2,
      model.force.potential,deltaN model.spectral)=_
    rw [he]
    rfl

theorem actual_factor : FactorsOnImage (geometry model) (quantum model) := by
  refine ⟨fun _ => quantum model canonicalState,?_⟩
  intro j
  exact congrArg (quantum model) (state_eq j)

/-- Quantifies over EVERY native continuation word and EVERY context word.
The future outputs need not stay inside State: equality of the full initial
matrix object makes the literal external future experiment equal nonetheless. -/
theorem actual_dynamics_through_G : DynamicsThroughG model := by
  intro u v
  refine ⟨fun _ => (futureQuantum model u v canonicalState,
    futureGeometry model u v canonicalState),?_⟩
  intro j
  exact congrArg (fun k => (futureQuantum model u v k,futureGeometry model u v k))
    (state_eq j).symm
theorem actual_quantum_recognition : RecognizesQuantum model := by
  refine ⟨fun _ => quantum model canonicalState,?_⟩
  intro j
  exact congrArg (quantum model) (state_eq j).symm
theorem actual_geometry_recognition : RecognizesGeometry model := by
  refine ⟨fun _ => geometry model canonicalState,?_⟩
  intro j
  exact congrArg (geometry model) (state_eq j).symm
theorem actual_preparation_return : PreparationReturn model := by
  intro j
  exact ⟨canonicalPreparation,(state_eq j).symm⟩
theorem actual_shadowG : ShadowGPredicate model :=
  ⟨actual_factor,⟨package,actual_base_lawful⟩,actual_dynamics_through_G,
    actual_quantum_recognition,actual_geometry_recognition,actual_preparation_return⟩

theorem actual_source_hypotheses (kappa : Comparator) :
    SourceHypotheses ⟨.pos,.seqAGBG,.pos,.neg,.neg,kappa⟩ model :=
  ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,Physics.actual_newton,
    Physics.actual_generator_law,fun _ => ⟨OriginalNullWitness.actual_zych_law,
      Physics.actual_shared_temporal,Classification.productInput_separable⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,Physics.actual_hybrid_coupling⟩⟩
theorem actual_force : forceSignal model=1 := Physics.actual_force_signal
theorem same_native_AB :
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix=
      (FrozenCarrier.nativeOutput Physics.model.core Physics.model.point).marginalRight.matrix := by
  change (FrozenCarrier.nativeOutput PositiveBusBridge.core rawPoint).marginalRight.matrix=
    (FrozenCarrier.nativeOutput PositiveBusBridge.core Physics.model.point).marginalRight.matrix
  rw [PositiveBusBridge.native_matter,PositiveBusBridge.native_matter]
  rfl
theorem actual_negativity : entanglementSignal model=1/2 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix)=1/2
  rw [same_native_AB]
  exact Physics.actual_negativity

/-- Fair diagonal M gives two sensitive half-mass branches. These source
equations reuse the same raw calculation in P6163, without its semantic proof. -/
theorem temporal_density : (temporalDensity model model.point).matrix=
    half.matrix ⊗ₖ Classification.productInput.matrix := by
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    ((FrozenCarrier.orderControl PositiveBusBridge.core model.point).matrix ⊗ₖ
      Classification.productInput.matrix)*1ᴴ=_
  rw [PositiveBusBridge.control_matrix]
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    (half.matrix ⊗ₖ Classification.productInput.matrix)*1ᴴ=_
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
private theorem selected_product_trace
    (P S : CMatrix Process.Qubit Process.Qubit)
    (R : CMatrix Classification.Path Classification.Path) :
    partialTraceRight
      ((((P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) * (S ⊗ₖ R) *
        (P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=
      Matrix.trace (P*S*Pᴴ) • R := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  change (∑ z : Process.Qubit, (P*S*Pᴴ) z z * R i j)=Matrix.trace (P*S*Pᴴ)*R i j
  exact (Finset.sum_mul _ _ _).symm

/-- Only the actual two-dimensional order scalar is evaluated. Literal change
exposes the same plus/minus projectors without creating imported equation rules.
The established half-density entries are used; no Density.mix is expanded. -/
private theorem order_half_selected_trace (z : Process.Qubit) :
    Matrix.trace (TemporalTest.orderProjector z * half.matrix *
      (TemporalTest.orderProjector z)ᴴ)=(1/2 : ℂ) := by
  have he (i j : Process.Qubit) : half.matrix i j=if i=j then (1/2 : ℂ) else 0 := by
    by_cases h : i=j
    · subst j; simpa only [if_pos rfl] using half_diagonal i
    · rw [half_offdiagonal i j h,if_neg h]
  delta TemporalTest.orderProjector
  fin_cases z <;>
    norm_num [Classification.plusDensity,he,Matrix.trace,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_two,
      map_ofNat,map_div₀,Complex.mul_re,Complex.mul_im,Complex.ext_iff]

theorem temporal_selected (z : Process.Qubit) : temporalSelected model model.point z=
    (1/2 : ℝ) • Classification.productInput.matrix := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))*
      (temporalDensity model model.point).matrix*
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=_
  rw [temporal_density,selected_product_trace,order_half_selected_trace]
  ext i j
  norm_num [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem actual_bell_mass (z : Process.Qubit) : bellMass model model.point z=1/2 := by
  change (Matrix.trace (temporalSelected model model.point z)).re=1/2
  rw [temporal_selected,Matrix.trace_smul,Classification.productInput.trace_one]
  norm_num [Complex.real_smul]
theorem actual_bell_score (z : Process.Qubit) : bellScore model model.point z=0 := by
  have hn : (Matrix.trace (TemporalTest.chshOperator*Classification.productInput.matrix)).re=0 := by
    have h := Physics.actual_bell_score 0
    change (Matrix.trace (TemporalTest.chshOperator*temporalSelected Physics.model Physics.model.point 0)).re /
      (Matrix.trace (temporalSelected Physics.model Physics.model.point 0)).re=0 at h
    rw [Physics.temporal_selected] at h
    simpa only [if_pos rfl,ite_true,Classification.productInput.trace_one,Complex.one_re,div_one] using h
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model model.point z)).re /
    (Matrix.trace (temporalSelected model model.point z)).re=0
  rw [temporal_selected]
  simp [Matrix.mul_smul,Matrix.trace_smul,hn,Complex.real_smul]
theorem actual_temporal_negative : temporalCompatible .neg model := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (1/100 : ℝ)≤bellMass model model.point 0
    rw [actual_bell_mass]; norm_num
  · intro z hz
    change |bellScore model model.point z|+(1/100 : ℝ)≤2
    rw [actual_bell_score]; norm_num

def row : Row := ⟨.pos,.seqAGBG,.pos,.neg,.neg,.gpt⟩
theorem actual_observations : ObsCompatible model row := by
  refine ⟨?_,?_,actual_temporal_negative,?_⟩
  · change (1/40 : ℝ)+(1/1000 : ℝ)<forceSignal model
    rw [actual_force]; norm_num
  · change (1/100 : ℝ)+(1/1000 : ℝ)<entanglementSignal model
    rw [actual_negativity]; norm_num
  · change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency+
      HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold≤HybridSpectralTest.psdThreshold
    rw [OriginalNullWitness.spectral_signal_zero]
    change (0 : ℝ)+(1/100 : ℝ)*(1/(10 : ℝ)^23)^2≤(1/(10 : ℝ)^23)^2
    norm_num
theorem actual_admitted : admitted row model := by
  refine ⟨trivial,(allowed_iff _).mpr rfl,?_,?_⟩
  · intro c X h a b
    exact StarSubalgebra.mem_top
  · intro q hq
    have hh := Frame.actual_menu_legal q hq
    cases q <;> exact hh
theorem actual_compatible : model∈B row :=
  ⟨actual_admitted,actual_source_hypotheses .gpt,actual_observations⟩
theorem actual_within_family : refinementFamily.Within model := by
  refine ⟨Physics.actual_mediated_design,?_⟩
  change 2+2+4+0+0+Frame.model.menu.length≤32768
  rw [Frame.actual_menu_size]
  decide
theorem actual_guard : GuardLaw row model :=
  ⟨⟨1,Physics.actual_force_derivative⟩,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,Physics.actual_shared_temporal⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,Physics.actual_hybrid_coupling⟩,
    model,actual_within_family⟩

/-- Independent algebra law: a full orthogonal atomic frame makes every
accessible pair commute. Domain restrictions have no role in this law. -/
theorem atomic_access_commutes (m : Model) (k : ℕ)
    (P : Fin k → CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
    (h : AtomicFrame m k P)
    (X Y : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
    (hX : X∈m.access) (hY : Y∈m.access) : X*Y=Y*X := by
  have hP (i j : Fin k) : P i*P j=P j*P i := by
    by_cases hij : i=j
    · subst j; rfl
    · rw [h.2.1 i j hij,h.2.1 j i (Ne.symm hij)]
  obtain ⟨a,ha⟩ := (h.2.2.2 X).mp hX
  obtain ⟨b,hb⟩ := (h.2.2.2 Y).mp hY
  rw [ha,hb]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  calc
    (∑ j,∑ i,(b j*a i) • (P i*P j))=
        ∑ j,∑ i,(a i*b j) • (P j*P i) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (b j) (a i),hP i j]
    _=∑ i,∑ j,(a i*b j) • (P j*P i) := Finset.sum_comm

/-- Full top Mat2 access still contains a noncommuting pair even though its
selected source state is diagonal. Thus semantic ShadowG does not earn GPT Cl. -/
theorem not_gpt_classical : ¬classicality .gpt model := by
  rintro ⟨⟨k,P,hP⟩,_⟩
  have he := atomic_access_commutes model k P hP Classification.pauliX Classification.pauliZ
    (StarSubalgebra.mem_top) (StarSubalgebra.mem_top)
  have h01 := congrArg (fun Z : CMatrix Process.Qubit Process.Qubit => Z 0 1) he
  norm_num [Classification.pauliX,Classification.pauliZ,Matrix.mul_apply,Fin.sum_univ_two] at h01

theorem original_shadowG_membership : model∈B row ∧ ShadowGPredicate model ∧
    Label.shadowG∈V row :=
  ⟨actual_compatible,actual_shadowG,model,actual_compatible,actual_shadowG⟩
theorem no_universal_direct_shadowG_exclusion :
    ¬(∀ m : Model,m∈B row → ¬ShadowGPredicate m) :=
  fun h => h model actual_compatible actual_shadowG
theorem no_universal_shadowG_gpt_classification :
    ¬(∀ m : Model,m∈B row → ShadowGPredicate m → classicality .gpt m) :=
  fun h => not_gpt_classical (h model actual_compatible actual_shadowG)
theorem proposed_supported_equality_false :
    V row≠{Label.shadowQ,Label.join} := by
  intro h
  have he : Label.shadowG∈({Label.shadowQ,Label.join} : Set Label) :=
    h ▸ original_shadowG_membership.2.2
  simpa using he

theorem original_shadowG_countermodel_delivery :
    model∈B row ∧ ShadowGPredicate model ∧ BaseLawful model package ∧
    refinementFamily.Within model ∧ GuardLaw row model ∧
    (sourcePlan model).Independent (quantum model) (geometry model) ∧
    forceSignal model=1 ∧ entanglementSignal model=1/2 ∧
    (∀ z,bellMass model model.point z=1/2 ∧ bellScore model model.point z=0) ∧
    ¬classicality .gpt model ∧ Label.shadowG∈V row :=
  ⟨actual_compatible,actual_shadowG,actual_base_lawful,actual_within_family,actual_guard,
    actual_source_independence,actual_force,actual_negativity,
    fun z => ⟨actual_bell_mass z,actual_bell_score z⟩,
    not_gpt_classical,original_shadowG_membership.2.2⟩

end SixBirdsQGGR.Verdict.OriginalShadowGControl
end

