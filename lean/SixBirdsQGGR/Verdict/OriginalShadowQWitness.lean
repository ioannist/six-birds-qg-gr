import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness

/-! P6163 SOURCE ONLY. Actual SHADOW_Q membership in the original positive
TO-minus row. Only the independently chosen mediator source is fixed; every
AB density and normalized complex target remains available. No desired
factorization, lawful package, recognition or observation is an input field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalShadowQ
open Process Mediation Packages ConcreteSemantics PositivePackage FixedMediatorWords

abbrev half := PositiveBusBridge.halfMediator

/-- Raw source choice BEFORE evaluating a semantic label. Matter and target
remain unselected, and the exact interacting native word is unchanged. -/
def model : Model := {Frame.model with
  point := {Frame.model.point with mediator := half}
  domain := {Frame.model.domain with mediator := some half}}

theorem half_diagonal (c : Process.Qubit) : half.matrix c c=(1/2 : ℂ) :=
  OriginalNullWitness.half_diagonal c
theorem half_offdiagonal (i j : Process.Qubit) (h : i≠j) : half.matrix i j=0 :=
  OriginalNullWitness.half_offdiagonal i j h

theorem half_diagonal_control : diagonalControl half.matrix=half.matrix := by
  ext i j
  by_cases h : i=j
  · subst j; simp [diagonalControl]
  · simp [diagonalControl,Matrix.diagonal_apply,h,half_offdiagonal i j h]

theorem allowed_iff (p : FrozenCarrier.Preparation PositiveBusBridge.core) :
    allowed model p ↔ p.mediator=half := by
  constructor
  · intro h
    exact h.2.2.1
  · intro h
    refine ⟨trivial,trivial,h,trivial,?_⟩
    intro _ c
    change 0<((FrozenCarrier.orderControl PositiveBusBridge.core
      {model.point with mediator := p.mediator}).matrix c c).re
    rw [PositiveBusBridge.control_matrix,h,half_diagonal]
    norm_num

/-- Genuine inclusion of allowed preparations into the full P6151 regime. -/
def includePreparation (p : Preparation model) : Preparation Frame.model :=
  ⟨p.val,(PositiveBusBridge.allowed_iff p.val).mpr (fun c => by
    rw [(allowed_iff p.val).mp p.property,half_diagonal]; norm_num)⟩

def includeState (j : State model) : State Frame.model :=
  ⟨j.val,by obtain ⟨p,hp⟩ := j.property; exact ⟨includePreparation p,hp⟩⟩

theorem includeState_injective : Function.Injective includeState := by
  intro j k h
  exact Subtype.ext (congrArg (fun x : State Frame.model => x.val) h)

theorem include_quantum (j : State model) :
    quantum Frame.model (includeState j)=quantum model j := rfl
theorem include_geometry (j : State model) :
    geometry Frame.model (includeState j)=geometry model j := rfl

theorem include_formedA (j : State model) : includeState j∈formedA Frame.model := by
  obtain ⟨p,hp⟩ := j.property
  exact ⟨includePreparation p,(allowed_iff p.val).mp p.property,Subtype.ext hp⟩

theorem include_formedB (j : State model) (h : j∈formedB model) :
    includeState j∈formedB Frame.model := by
  obtain ⟨p,hrho,hpsi,hdiag,rfl⟩ := h
  exact ⟨includePreparation p,hrho,hpsi,hdiag,Subtype.ext rfl⟩

/-- Full qQ is injective on the ACTUAL native/process State, earned by its
canonical fair-M quantum face inside P6151, with arbitrary AB and target. -/
theorem quantum_injective : Function.Injective (quantum model) := by
  intro j k h
  apply includeState_injective
  exact Core.formedA_injective _ _ (include_formedA j) (include_formedA k) h

def prepare (rho : Density Classification.Path) (psi : Process.Qubit → ℂ) (hpsi : Normalized psi) :
    Preparation model :=
  ⟨PositiveBusBridge.preparation rho psi hpsi half,(allowed_iff _).mpr rfl⟩

/-- Explicit full independent preparation payload, not just a nonempty type. -/
theorem full_preparation_return (rho : Density Classification.Path) (psi : Process.Qubit → ℂ)
    (hpsi : Normalized psi) :
    (FrozenCarrier.nativeOutput model.core (prepare rho psi hpsi).val).matrix=
      (PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ) ⊗ₖ half.matrix ∧
    (actualState model (prepare rho psi hpsi)).val.2=switch psi half.matrix := by
  refine ⟨PositiveBusBridge.native_matrix _,?_⟩
  change switch psi (FrozenCarrier.orderControl PositiveBusBridge.core
    (prepare rho psi hpsi).val).matrix=switch psi half.matrix
  rw [PositiveBusBridge.control_matrix]
  rfl

def canonicalPreparation : Preparation model :=
  ⟨{FrozenCarrier.referencePreparation PositiveBusBridge.core with mediator := half},
    (allowed_iff _).mpr rfl⟩
def canonicalState : State model := actualState model canonicalPreparation

theorem canonical_formedB : canonicalState∈formedB model :=
  ⟨canonicalPreparation,rfl,rfl,half_offdiagonal,rfl⟩

theorem geometry_fixed (j : State model) :
    geometry model j=geometry model canonicalState := by
  obtain ⟨p,hp⟩ := j.property
  have hj : actualState model p=j := Subtype.ext hp
  rw [← hj]
  change geometry Frame.model (actualState Frame.model (includePreparation p))=
    geometry Frame.model (actualState Frame.model (includePreparation canonicalPreparation))
  rw [Core.geometry_actual,Core.geometry_actual]
  change (Sum.inl (fun c : Process.Qubit => (p.val.mediator.matrix c c).re),
    (fun c => p.val.mediator.matrix c c),Frame.model.force.potential,deltaN Frame.model.spectral)=
      (Sum.inl (fun c : Process.Qubit => (half.matrix c c).re),
        (fun c => half.matrix c c),Frame.model.force.potential,deltaN Frame.model.spectral)
  rw [(allowed_iff p.val).mp p.property]
  rfl

theorem formedB_is_canonical (j : State model) (h : j∈formedB model) : j=canonicalState := by
  apply includeState_injective
  exact Core.formedB_injective _ _ (include_formedB j h)
    (include_formedB canonicalState canonical_formedB) (geometry_fixed j)

/-- Physical pinching on the SAME M fixes both retained components throughout
this actual regime. No unrelated update or altered ambient parent is used. -/
theorem represented_fixed (j : State model) : dephaseObject model j.val=j.val := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  apply Prod.ext
  · change nativeOrderPinch PositiveBusBridge.model
      (FrozenCarrier.nativeOutput PositiveBusBridge.core p.val).matrix=
        (FrozenCarrier.nativeOutput PositiveBusBridge.core p.val).matrix
    rw [PositiveBusBridge.pinched_native,PositiveBusBridge.native_matrix,
      (allowed_iff p.val).mp p.property,half_diagonal_control]
  · change dephase (switch p.val.target
      (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix)=
        switch p.val.target (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix
    simp only [PositiveBusBridge.control_matrix,dephase_switch,
      (allowed_iff p.val).mp p.property,half_diagonal_control]

def liftA (a : Set.range (quantum model)) : State model := Classical.choose a.property
def liftB (_ : Set.range (geometry model)) : State model := canonicalState
def liftR (a : Set.range (represented model)) : State model := Classical.choose a.property

theorem liftA_section (a : Set.range (quantum model)) : quantum model (liftA a)=a.val :=
  Classical.choose_spec a.property
theorem liftB_section (a : Set.range (geometry model)) : geometry model (liftB a)=a.val := by
  exact (geometry_fixed (Classical.choose a.property)).symm.trans (Classical.choose_spec a.property)
theorem liftR_section (a : Set.range (represented model)) : represented model (liftR a)=a.val :=
  Classical.choose_spec a.property
theorem liftA_fixes (j : State model) : liftA ⟨quantum model j,j,rfl⟩=j :=
  quantum_injective (liftA_section _)
theorem liftB_fixes (j : State model) (h : j∈formedB model) :
    liftB ⟨geometry model j,j,rfl⟩=j := (formedB_is_canonical j h).symm

/-- Every Matching field is the literal adopted concrete field. The identity
state action is the actual physical pinching here, by represented_fixed. -/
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
  regimeDescription := "Actual restored-M CZ bus; fair diagonal M; arbitrary AB density and normalized complex target"
  auditEntries := [6163]

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j
  exact (represented_fixed j).symm
theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j :=
  Subtype.ext (liftR_section ⟨represented model j,j,rfl⟩)
theorem package_formed : package.Formed :=
  ⟨fun j _ => liftA_fixes j,liftB_fixes,fun j _ => package_ER j⟩
theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨fun j _ => liftA_fixes j,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩
theorem package_routes : package.ProtocolRoutes :=
  ⟨fun j => represented_fixed j,fun j => represented_fixed j⟩
theorem package_declared : package.Declared := by
  change ("Actual restored-M CZ bus; fair diagonal M; arbitrary AB density and normalized complex target" : String)≠"" ∧
    ([6163] : List ℕ)≠[]
  decide
theorem actual_base_lawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,
    package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

theorem actual_source_independence :
    (sourcePlan model).Independent (quantum model) (geometry model) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨p,hp⟩ := j.property
    exact ⟨(⟨⟨p.val.matter,trivial⟩,
      ⟨⟨p.val.target,p.val.target_normalized⟩,trivial⟩⟩,
      ⟨p.val.mediator,p.property.2.2⟩,()),Subtype.ext hp⟩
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
    change ((FrozenCarrier.geometryParent PositiveBusBridge.core p.val).1,
      (FrozenCarrier.geometryParent PositiveBusBridge.core p.val).2,
      model.force.potential,deltaN model.spectral)=_
    rw [he]
    rfl

theorem actual_factor : FactorsOnImage (quantum model) (geometry model) :=
  ⟨fun _ => geometry model canonicalState,geometry_fixed⟩

/-- ALL declared native words and continuation-context words, with their
literal futureQuantum/futureGeometry outputs, not a narrowed initial assay. -/
theorem actual_dynamics_through_Q : DynamicsThroughQ model := by
  intro u v
  refine ⟨fun a => (futureQuantum model u v (liftA a),futureGeometry model u v (liftA a)),?_⟩
  intro j
  dsimp only
  simp only [liftA_fixes]

private theorem query_include (q : Query PositiveBusBridge.core) (j : State model) :
    queryValue Frame.model q (includeState j)=queryValue model q j := by
  cases q <;> rfl

theorem actual_quantum_recognition : RecognizesQuantum model := by
  obtain ⟨decode,h⟩ := Frame.actual_quantum_recognition
  refine ⟨decode,?_⟩
  intro j
  simpa only [query_include,include_quantum] using h (includeState j)
theorem actual_geometry_recognition : RecognizesGeometry model := by
  obtain ⟨decode,h⟩ := Frame.actual_geometry_recognition
  refine ⟨decode,?_⟩
  intro j
  simpa only [query_include,include_geometry] using h (includeState j)
theorem actual_preparation_return : PreparationReturn model := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  exact ⟨p,Subtype.ext hp⟩

theorem actual_shadowQ : ShadowQPredicate model :=
  ⟨actual_factor,⟨package,actual_base_lawful⟩,actual_dynamics_through_Q,
    actual_quantum_recognition,actual_geometry_recognition,actual_preparation_return⟩

/-- A discriminating control at this declared regime, not a global physical
exclusion: no observable is strict against an injective quantum parent. -/
theorem every_observable_factors {X : Type*} (f : State model → X) :
    FactorsOnImage (quantum model) f :=
  (factorsOnImage_iff_fiberConstant _ _).mpr (fun j k h => congrArg f (quantum_injective h))
theorem no_strict_observable {X : Type*} (f : State model → X) :
    ¬ StrictObservable (quantum model) (geometry model) f :=
  fun h => h.1 (every_observable_factors f)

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
  change (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix=
    (FrozenCarrier.nativeOutput PositiveBusBridge.core Physics.model.point).marginalRight.matrix
  rw [PositiveBusBridge.native_matter,PositiveBusBridge.native_matter]
  rfl
theorem actual_negativity : entanglementSignal model=1/2 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix)=1/2
  rw [same_native_AB]
  exact Physics.actual_negativity

theorem temporal_density : (temporalDensity model model.point).matrix=
    half.matrix ⊗ₖ Classification.productInput.matrix := by
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    ((FrozenCarrier.orderControl PositiveBusBridge.core model.point).matrix ⊗ₖ
      Classification.productInput.matrix)*1ᴴ=_
  rw [PositiveBusBridge.control_matrix]
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    (half.matrix ⊗ₖ Classification.productInput.matrix)*1ᴴ=half.matrix ⊗ₖ Classification.productInput.matrix
  simp

/-- Generic tensor/trace law, immediately applied at the actual unchanged
fair-M point. No dense8x8 selected-density expansion is required. -/
private theorem selected_product_trace (P S : CMatrix Process.Qubit Process.Qubit)
    (R : CMatrix Classification.Path Classification.Path) :
    partialTraceRight
      (((P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))*(S ⊗ₖ R)*
        (P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=Matrix.trace (P*S*Pᴴ) • R := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  change (∑ z : Process.Qubit,(P*S*Pᴴ) z z*R i j)=Matrix.trace (P*S*Pᴴ)*R i j
  exact (Finset.sum_mul _ _ _).symm

/-- BOTH outcomes are actual sensitive half-mass branches. -/
theorem temporal_selected (z : Process.Qubit) : temporalSelected model model.point z=
    (1/2 : ℝ) • Classification.productInput.matrix := by
  have he (i j : Process.Qubit) : half.matrix i j=if i=j then (1/2 : ℂ) else 0 := by
    by_cases h : i=j
    · subst j; simpa only [if_pos rfl] using half_diagonal i
    · rw [half_offdiagonal i j h,if_neg h]
  have ht : Matrix.trace (TemporalTest.orderProjector z*half.matrix*
      (TemporalTest.orderProjector z)ᴴ)=(1/2 : ℂ) := by
    delta TemporalTest.orderProjector
    fin_cases z <;>
      norm_num [Classification.plusDensity,he,Matrix.trace,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_two,
        map_ofNat,map_div₀,Complex.mul_re,Complex.mul_im,Complex.ext_iff]
  unfold temporalSelected
  rw [temporal_density,selected_product_trace,ht]
  ext i j
  norm_num [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem actual_bell_mass (z : Process.Qubit) : bellMass model model.point z=1/2 := by
  change (Matrix.trace (temporalSelected model model.point z)).re=1/2
  rw [temporal_selected,Matrix.trace_smul,Classification.productInput.trace_one]
  norm_num [Complex.real_smul]
theorem actual_bell_score (z : Process.Qubit) : bellScore model model.point z=0 := by
  have hn : (Matrix.trace (TemporalTest.chshOperator*Classification.productInput.matrix)).re=0 := by
    have h := Physics.actual_bell_score (0 : Process.Qubit)
    have hs : temporalSelected Physics.model Physics.model.point (0 : Process.Qubit)=
        Classification.productInput.matrix := by
      exact Physics.temporal_selected (0 : Process.Qubit)
    change (Matrix.trace (TemporalTest.chshOperator*temporalSelected Physics.model Physics.model.point 0)).re /
      (Matrix.trace (temporalSelected Physics.model Physics.model.point 0)).re=0 at h
    rw [hs] at h
    simpa only [Classification.productInput.trace_one,Complex.one_re,div_one] using h
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model model.point z)).re /
    (Matrix.trace (temporalSelected model model.point z)).re=0
  simp only [temporal_selected,Matrix.mul_smul,Matrix.trace_smul]
  norm_num [Complex.real_smul,hn]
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
  · change (1/40 : ℝ)+1/1000<forceSignal model
    rw [actual_force]; norm_num
  · change (1/100 : ℝ)+1/1000<entanglementSignal model
    rw [actual_negativity]; norm_num
  · change predictedPSD OriginalNullWitness.spectral 100+
      (1/100 : ℝ)*(1/(10 : ℝ)^23)^2≤(1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num
theorem actual_admitted : admitted row model := by
  refine ⟨trivial,(allowed_iff _).mpr rfl,?_,?_⟩
  · intro c X h a b
    exact StarSubalgebra.mem_top
  · intro q hq
    have h := Frame.actual_menu_legal q hq
    cases q <;> exact h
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

/-- SAME-model existential membership in the unchanged original positive row. -/
theorem original_shadowQ_membership : model∈B row ∧ certificate row .shadowQ model ∧
    Label.shadowQ∈V row :=
  ⟨actual_compatible,actual_shadowQ,model,actual_compatible,actual_shadowQ⟩
theorem original_shadowQ_positive_delivery :
    model∈B row ∧ ShadowQPredicate model ∧ BaseLawful model package ∧
    refinementFamily.Within model ∧ GuardLaw row model ∧
    (sourcePlan model).Independent (quantum model) (geometry model) ∧
    forceSignal model=1 ∧ entanglementSignal model=1/2 ∧
    (∀ z,bellMass model model.point z=1/2 ∧ bellScore model model.point z=0) ∧
    Label.shadowQ∈V row :=
  ⟨actual_compatible,actual_shadowQ,actual_base_lawful,actual_within_family,actual_guard,
    actual_source_independence,actual_force,actual_negativity,
    fun z => ⟨actual_bell_mass z,actual_bell_score z⟩,original_shadowQ_membership.2.2⟩

end SixBirdsQGGR.Verdict.OriginalShadowQ
end

