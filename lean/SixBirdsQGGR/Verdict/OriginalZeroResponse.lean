import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalShadowGControl
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative

/-! Actual positive-coupling zero-response control, from the frozen P6203 packet.
Both required parent objects and131 exact imported roots are qualified before this owner.
Positive coupling1, nonlocal gravity-coded generators and literal duration0.
All AB densities, normalized complex targets and coherent positive-sector M
remain. Concrete new-parent lawfulness, not an old certificate cast, is earned.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalZeroResponse
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

abbrev core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,OriginalNullWitness.alphabet,[0,1],none,.shared 1 OriginalNullWitness.layout,.quantum⟩
def point : FrozenCarrier.Preparation core :=
  ⟨OriginalNullWitness.matter,OriginalNullWitness.halfMediator,
    Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩
def queryOfOld : Query PositiveBusBridge.core → Query core
  | .native E => .native E
  | .order E => .order E
def model : Model where
  core := core
  point := point
  domain := ⟨none,none,none,true⟩
  referenceMediator := OriginalNullWitness.halfMediator
  temporal := OriginalNullWitness.temporal
  temporalWord := []
  force := PositivePackage.Physics.force
  spectral := OriginalNoiseAlternative.Noise.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := OriginalNullWitness.generatorMatrix
  gravityCode _ := true
  duration _ := 0
  contextCount := 0
  contexts := Fin.elim0
  menu := PositivePackage.Frame.menu.map queryOfOld
  capacity := 32768
def row (kappa : Comparator) : Row := ⟨.pos,.seqAGBG,.neg,.neg,.pos,kappa⟩

/-- These imported operator/tensor laws read no background/source fields.
Raw preparation coordinates are reintroduced at the old theorem's actual type. -/
theorem native_operator : ProcessEmbedding.circuit core.alphabet core.word=1 :=
  OriginalNullWitness.native_circuit_identity
theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=p.matter.matrix ⊗ₖ p.mediator.matrix :=
  OriginalNullWitness.native_matrix ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_matter (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).marginalRight.matrix=p.matter.matrix :=
  OriginalNullWitness.matter_marginal ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_mediator (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.mediatorOutput core p).matrix=p.mediator.matrix :=
  OriginalNullWitness.mediator_marginal ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix :=
  OriginalNullWitness.control_matrix ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem joint_return (p : FrozenCarrier.Preparation core) : FrozenCarrier.jointReadout core p=
    (p.matter.matrix ⊗ₖ p.mediator.matrix,switch p.target p.mediator.matrix) :=
  Prod.ext (native_matrix p) (congrArg (switch p.target) (control_matrix p))
theorem allowed_iff (p : FrozenCarrier.Preparation core) : allowed model p ↔
    ∀ c,0<(p.mediator.matrix c c).re := by
  change (True ∧ True ∧ True ∧ True ∧ (true=true → ∀ c,
    0<((FrozenCarrier.orderControl core {point with mediator := p.mediator}).matrix c c).re)) ↔ _
  rw [control_matrix]
  constructor
  · intro h
    exact h.2.2.2.2 rfl
  · intro h
    exact ⟨trivial,trivial,trivial,trivial,fun _ => h⟩
def preparation (rho : Density Classification.Path) (psi : Process.Qubit → ℂ)
    (hn : Normalized psi) (sigma : Density Process.Qubit)
    (hs : ∀ c,0<(sigma.matrix c c).re) : Preparation model :=
  ⟨⟨rho,sigma,psi,hn⟩,(allowed_iff _).mpr hs⟩
theorem full_preparation_variability (rho : Density Classification.Path)
    (psi : Process.Qubit → ℂ) (hn : Normalized psi) (sigma : Density Process.Qubit)
    (hs : ∀ c,0<(sigma.matrix c c).re) :
    (preparation rho psi hn sigma hs).val.matter=rho ∧
    (preparation rho psi hn sigma hs).val.target=psi ∧
    (preparation rho psi hn sigma hs).val.mediator=sigma := ⟨rfl,rfl,rfl⟩
theorem coherent_M_allowed : allowedMediator model WitnessModel.control := by
  refine ⟨trivial,trivial,?_⟩
  intro _ c
  change 0<((FrozenCarrier.orderControl core {point with mediator := WitnessModel.control}).matrix c c).re
  rw [control_matrix]
  change 0<(WitnessModel.control.matrix c c).re
  rw [WitnessModel.control_entry]
  norm_num
theorem coherent_M_nonzero : WitnessModel.control.matrix 0 1≠0 := by
  rw [WitnessModel.control_entry]
  norm_num
theorem native_channel_identity (rho : Density Classification.Path) :
    nativeMatterChannel model rho.matrix=rho.matrix := by
  rw [nativeMatterChannel_density_return]
  exact native_matter _
theorem separable_input_retained (p : FrozenCarrier.Preparation core)
    (h : Classification.SeparableMatrix p.matter.matrix) :
    Classification.SeparableMatrix (FrozenCarrier.nativeOutput core p).marginalRight.matrix := by
  rw [native_matter]
  exact h

theorem quantum_actual (p : Preparation model) : quantum model (actualState model p)=
    (p.val.matter.matrix,(fun c => Process.branch p.val.target c),deltaD model.spectral) := by
  apply Prod.ext (native_matter p.val)
  apply Prod.ext
  swap
  · rfl
  funext c
  change conditionalComb (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
  rw [control_matrix]
  apply conditionalComb_switch_nonzero _ p.val.target_normalized
  intro hz
  have hp := (allowed_iff p.val).mp p.property c
  rw [hz] at hp
  exact (lt_irrefl 0) hp
theorem geometry_actual (p : Preparation model) : geometry model (actualState model p)=
    (.inl (fun c => (p.val.mediator.matrix c c).re),(fun c => p.val.mediator.matrix c c),
      model.force.potential,deltaN model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => ((FrozenCarrier.mediatorOutput core p.val).matrix c c).re)=_
    rw [native_mediator]
    rfl
  · apply Prod.ext
    · funext c
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
      rw [control_matrix,sectorWeight_switch _ p.val.target_normalized]
    · rfl

/-- Actual coupled range: coherent M is retained in State; dephasing is an
earned preparation operation, not a restriction deleting its coherence. -/
def dephasedPreparation (p : Preparation model) : Preparation model :=
  ⟨{p.val with mediator := diagonalDensity p.val.mediator},(allowed_iff _).mpr (fun c => by
    change 0<(Matrix.diagonal (fun i => p.val.mediator.matrix i i) c c).re
    rw [Matrix.diagonal_apply_eq]
    exact (allowed_iff p.val).mp p.property c)⟩
theorem pinched_native (p : FrozenCarrier.Preparation core) :
    nativeOrderPinch model (FrozenCarrier.nativeOutput core p).matrix=
      p.matter.matrix ⊗ₖ diagonalControl p.mediator.matrix := by
  rw [native_matrix]
  ext ⟨a,g⟩ ⟨b,h⟩
  rw [nativeOrderPinch_entry]
  change (if g=h then p.matter.matrix a b*p.mediator.matrix g h else 0)=_
  by_cases he : g=h
  · subst h; simp [diagonalControl,Matrix.kroneckerMap_apply]
  · simp [he,diagonalControl,Matrix.kroneckerMap_apply,Matrix.diagonal_apply]
theorem coupled_range_return (p : Preparation model) :
    FrozenCarrier.jointReadout core (dephasedPreparation p).val=
      dephaseObject model (FrozenCarrier.jointReadout core p.val) := by
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core (dephasedPreparation p).val).matrix=
      nativeOrderPinch model (FrozenCarrier.nativeOutput core p.val).matrix
    rw [native_matrix,pinched_native]
    rfl
  · change switch p.val.target (FrozenCarrier.orderControl core (dephasedPreparation p).val).matrix=
      dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)
    rw [control_matrix,control_matrix,dephase_switch]
    rfl
def preparationOf (j : State model) : Preparation model := Classical.choose j.property
theorem preparationOf_return (j : State model) : actualState model (preparationOf j)=j :=
  Subtype.ext (Classical.choose_spec j.property)
def action (j : State model) : State model := actualState model (dephasedPreparation (preparationOf j))
theorem actual_action (j : State model) : represented model (action j)=dephaseObject model (represented model j) := by
  have hp : FrozenCarrier.jointReadout core (preparationOf j).val=j.val :=
    congrArg Subtype.val (preparationOf_return j)
  change FrozenCarrier.jointReadout core (dephasedPreparation (preparationOf j)).val=_
  rw [coupled_range_return,hp]
  rfl

def resetA (p : Preparation model) : Preparation model :=
  ⟨⟨p.val.matter,OriginalNullWitness.halfMediator,p.val.target,p.val.target_normalized⟩,(allowed_iff _).mpr (fun c => by
    rw [OriginalNullWitness.half_diagonal]; norm_num)⟩
def resetB (p : Preparation model) : Preparation model :=
  ⟨⟨(FrozenCarrier.referencePreparation core).matter,diagonalDensity p.val.mediator,
    (FrozenCarrier.referencePreparation core).target,
    (FrozenCarrier.referencePreparation core).target_normalized⟩,(allowed_iff _).mpr (fun c => by
      change 0<(Matrix.diagonal (fun i => p.val.mediator.matrix i i) c c).re
      rw [Matrix.diagonal_apply_eq]
      exact (allowed_iff p.val).mp p.property c)⟩
theorem resetA_retains (p : Preparation model) :
    quantum model (actualState model (resetA p))=quantum model (actualState model p) := by
  rw [quantum_actual,quantum_actual]; rfl
theorem resetB_retains (p : Preparation model) :
    geometry model (actualState model (resetB p))=geometry model (actualState model p) := by
  rw [geometry_actual,geometry_actual]
  have hM (c : Process.Qubit) : (resetB p).val.mediator.matrix c c=p.val.mediator.matrix c c :=
    Matrix.diagonal_apply_eq _ _
  apply Prod.ext
  · apply congrArg Sum.inl
    funext c
    exact congrArg Complex.re (hM c)
  · exact Prod.ext (funext hM) rfl
theorem formedA_injective (j k : State model) (hj : j∈formedA model) (hk : k∈formedA model)
    (he : quantum model j=quantum model k) : j=k := by
  obtain ⟨p,hp,rfl⟩ := hj
  obtain ⟨q,hq,rfl⟩ := hk
  rw [quantum_actual,quantum_actual] at he
  have hR := congrArg Prod.fst he
  change p.val.matter.matrix=q.val.matter.matrix at hR
  have hB := congrArg (fun v : QValue => v.2.1 0) he
  have ht := PositivePackage.Product.switch_eq_of_target_products
    (PositivePackage.Product.target_products_of_branch_zero hB) OriginalNullWitness.halfMediator.matrix
  apply Subtype.ext
  change FrozenCarrier.jointReadout core p.val=FrozenCarrier.jointReadout core q.val
  rw [joint_return,joint_return,hR,hp,hq]
  exact Prod.ext rfl ht
theorem formedB_injective (j k : State model) (hj : j∈formedB model) (hk : k∈formedB model)
    (he : geometry model j=geometry model k) : j=k := by
  obtain ⟨p,hR,hT,hD,rfl⟩ := hj
  obtain ⟨q,gR,gT,gD,rfl⟩ := hk
  rw [geometry_actual,geometry_actual] at he
  have hd := congrArg (fun v : GValue model => v.2.1) he
  have hM : p.val.mediator.matrix=q.val.mediator.matrix := by
    ext i r
    by_cases hir : i=r
    · subst r; exact congrFun hd i
    · rw [hD i r hir,gD i r hir]
  apply Subtype.ext
  change FrozenCarrier.jointReadout core p.val=FrozenCarrier.jointReadout core q.val
  rw [joint_return,joint_return,hR,gR,hT,gT,hM]
def liftA (a : Set.range (quantum model)) : State model :=
  actualState model (resetA (preparationOf (Classical.choose a.property)))
def liftB (a : Set.range (geometry model)) : State model :=
  actualState model (resetB (preparationOf (Classical.choose a.property)))
def liftR (a : Set.range (represented model)) : State model := Classical.choose a.property
theorem liftA_section (a : Set.range (quantum model)) : quantum model (liftA a)=a.val := by
  rw [liftA,resetA_retains,preparationOf_return]
  exact Classical.choose_spec a.property
theorem liftB_section (a : Set.range (geometry model)) : geometry model (liftB a)=a.val := by
  rw [liftB,resetB_retains,preparationOf_return]
  exact Classical.choose_spec a.property
theorem liftR_section (a : Set.range (represented model)) : represented model (liftR a)=a.val :=
  Classical.choose_spec a.property
theorem liftA_formed (a : Set.range (quantum model)) : liftA a∈formedA model :=
  ⟨resetA (preparationOf (Classical.choose a.property)),rfl,rfl⟩
theorem liftB_formed (a : Set.range (geometry model)) : liftB a∈formedB model := by
  refine ⟨resetB (preparationOf (Classical.choose a.property)),rfl,rfl,?_,rfl⟩
  intro i k hik
  exact Matrix.diagonal_apply_ne _ hik
theorem liftA_fixes (j : State model) (hj : j∈formedA model) : liftA ⟨quantum model j,j,rfl⟩=j :=
  formedA_injective _ _ (liftA_formed _) hj (liftA_section _)
theorem liftB_fixes (j : State model) (hj : j∈formedB model) : liftB ⟨geometry model j,j,rfl⟩=j :=
  formedB_injective _ _ (liftB_formed _) hj (liftB_section _)

def package : Package model where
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
      (∀ a b,(Sum.inl a : Claim model)≠Sum.inr b),
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action _ := action
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Positive coupling1, zero-duration local protocol; all AB/complex targets/coherent positive-sector M"
  auditEntries := [6203]
theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact actual_action
theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j := Subtype.ext (liftR_section ⟨represented model j,j,rfl⟩)
theorem package_formed : package.Formed := ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩
theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩
theorem package_routes : package.ProtocolRoutes :=
  ⟨fun j => (actual_action j).symm,fun j => (actual_action j).symm⟩
theorem package_declared : package.Declared := by
  change ("Positive coupling1, zero-duration local protocol; all AB/complex targets/coherent positive-sector M" : String)≠"" ∧
    ([6203] : List ℕ)≠[]
  decide
theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

theorem menu_length : model.menu.length=4112 := by
  change (PositivePackage.Frame.menu.map queryOfOld).length=4112
  rw [List.length_map]
  exact PositivePackage.Frame.actual_menu_size
theorem actual_menu_legal : ∀ q∈model.menu,match q with
    | .native E => E.PosSemidef ∧ (1-E).PosSemidef
    | .order E => E.PosSemidef ∧ (1-E).PosSemidef := by
  intro q hq
  change q∈PositivePackage.Frame.menu.map queryOfOld at hq
  obtain ⟨oldq,ho,rfl⟩ := List.mem_map.mp hq
  have h := PositivePackage.Frame.actual_menu_legal oldq ho
  cases oldq <;> exact h
theorem actual_generator_law : GeneratorLaw model := by
  intro c
  refine ⟨OriginalNullWitness.generator_hermitian,le_refl 0,?_,?_⟩
  · intro _
    change (1 : CMatrix (Process.Qubit × Process.Qubit) (Process.Qubit × Process.Qubit))=
      NormedSpace.exp ((-Complex.I*((1:ℂ)*0)) • OriginalNullWitness.generatorMatrix)
    simp only [mul_zero,zero_smul,NormedSpace.exp_zero]
  · intro h; change true=false at h; cases h
theorem actual_mediated_design : MediatedDesign model :=
  ⟨rfl,⟨(0:Fin 2),rfl,rfl,OriginalNullWitness.generator_nonlocal⟩,
    ⟨(1:Fin 2),rfl,rfl,OriginalNullWitness.generator_nonlocal⟩⟩
theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨actual_mediated_design,?_⟩
  change 2+2+2+0+0+model.menu.length≤32768
  rw [menu_length]
  decide
theorem actual_shared_temporal : SharedWordLaw model := by
  refine ⟨1,OriginalNullWitness.layout,rfl,?_⟩
  change (1 : CMatrix (Classification.Path × Process.Qubit) (Classification.Path × Process.Qubit))=
    ((1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path)) ⊗ₖ
      (1 : CMatrix (Fin 1) (Fin 1))).submatrix
        (sharedLayout model OriginalNullWitness.layout) (sharedLayout model OriginalNullWitness.layout)
  rw [Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
theorem actual_operational_closure : OperationalClosure model := by
  intro c X h a b
  exact StarSubalgebra.mem_top
theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩
theorem actual_source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model :=
  ⟨⟨rfl,fun _ => OriginalNullWitness.actual_point_separable⟩,
    PositivePackage.Physics.actual_newton,actual_generator_law,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal,OriginalNullWitness.actual_point_separable⟩,
    fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,actual_hybrid_coupling⟩⟩
theorem point_allowed : allowed model point := (allowed_iff _).mpr (fun c => by
  change 0<(OriginalNullWitness.halfMediator.matrix c c).re
  rw [OriginalNullWitness.half_diagonal]; norm_num)
theorem actual_admitted (kappa : Comparator) : admitted (row kappa) model :=
  ⟨trivial,point_allowed,actual_operational_closure,by
    intro q hq
    have h := actual_menu_legal q hq
    cases q <;> exact h⟩
theorem actual_force : forceSignal model=1 := PositivePackage.Physics.actual_force_signal
theorem actual_coupling_positive : 0 < model.force.coupling := by
  change (0 : ℝ)<1
  norm_num
theorem actual_GIE : entanglementSignal model=0 := OriginalNullWitness.negativity_signal_zero
theorem actual_bell_mass (k : Process.Qubit) : bellMass model point k=1/2 := OriginalNullWitness.actual_bell_mass k
theorem actual_bell_score (k : Process.Qubit) : bellScore model point k=0 := OriginalNullWitness.actual_bell_score k
theorem actual_TO : temporalCompatible .neg model := OriginalNullWitness.actual_temporal_negative
theorem actual_observations (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_TO,OriginalNoiseAlternative.Noise.actual_CQ_positive⟩
  · change (1/40:ℝ)+1/1000<forceSignal model
    rw [actual_force]; norm_num
  · change entanglementSignal model+(1/1000:ℝ)≤1/100
    rw [actual_GIE]; norm_num
theorem actual_compatible (kappa : Comparator) : model∈B (row kappa) :=
  ⟨actual_admitted kappa,actual_source_hypotheses kappa,actual_observations kappa⟩
theorem actual_lawful_compatible (kappa : Comparator) : LawfulCompatible (row kappa) model :=
  ⟨actual_compatible kappa,package,actual_BaseLawful⟩
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model :=
  ⟨⟨1,PositivePackage.Physics.actual_force_derivative⟩,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal⟩,
    fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,actual_hybrid_coupling⟩,
    model,actual_within_original_family⟩
theorem actual_noncommuting_access : Classification.pauliX∈model.access ∧ Classification.pauliZ∈model.access ∧
    Classification.pauliX*Classification.pauliZ≠Classification.pauliZ*Classification.pauliX :=
  ⟨StarSubalgebra.mem_top,StarSubalgebra.mem_top,RetainedQubitFamilies.pauli_X_Z_noncommute⟩
theorem actual_not_GPT : ¬classicality .gpt model := by
  rintro ⟨⟨k,P,hP⟩,_⟩
  exact actual_noncommuting_access.2.2 (OriginalShadowGControl.atomic_access_commutes model k P hP
    Classification.pauliX Classification.pauliZ actual_noncommuting_access.1 actual_noncommuting_access.2.1)
theorem actual_not_null : ¬NullDescription model := fun h => ne_of_gt actual_coupling_positive h.1

/-- Literal original Model/family/lawful-row predicates; no new candidate
class replaces the original universe. Even this lawful quantum subfamily has
an attained zero response, so any containing scope has no positive infimum. -/
theorem original_no_positive_uniform_lower_bound (kappa : Comparator) :
    ¬∃ epsilon : ℝ,0<epsilon ∧ ∀ m : Model,
      refinementFamily.Within m → LawfulCompatible (row kappa) m →
      ¬classicality .gpt m → epsilon≤entanglementSignal m := by
  rintro ⟨epsilon,he,hall⟩
  have h := hall model actual_within_original_family (actual_lawful_compatible kappa) actual_not_GPT
  rw [actual_GIE] at h
  exact (not_le_of_gt he) h
/-- Applies to any nonnegative observed upper bound, in particular the
unchanged GIE negative envelope1/100−1/1000. -/
theorem original_no_uniform_separation (kappa : Comparator) (upper : ℝ) (hu : 0≤upper) :
    ¬∃ gap : ℝ,0<gap ∧ ∀ m : Model,
      refinementFamily.Within m → LawfulCompatible (row kappa) m →
      ¬classicality .gpt m → upper+gap≤entanglementSignal m := by
  rintro ⟨gap,hg,hall⟩
  have h := hall model actual_within_original_family (actual_lawful_compatible kappa) actual_not_GPT
  rw [actual_GIE] at h
  linarith
theorem original_negative_envelope_no_uniform_gap (kappa : Comparator) :
    ¬∃ gap : ℝ,0<gap ∧ ∀ m : Model,
      refinementFamily.Within m → LawfulCompatible (row kappa) m →
      ¬classicality .gpt m → (1/100:ℝ)-1/1000+gap≤entanglementSignal m :=
  original_no_uniform_separation kappa _ (by norm_num)
theorem original_foreclosure_refuted (kappa : Comparator) : ¬ForeclosurePredicate (row kappa) := by
  intro h
  exact (refinementFamily.lawful_witness_refutes_obstruction model actual_within_original_family
    (actual_lawful_compatible kappa)) h.1
theorem original_zero_response_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ BaseLawful model package ∧ refinementFamily.Within model ∧
    GuardLaw (row kappa) model ∧ 0 < model.force.coupling ∧ forceSignal model=1 ∧
    entanglementSignal model=0 ∧ ¬classicality .gpt model ∧ ¬NullDescription model ∧
    model.spectral.source=.otherNoise ∧ SpectralLaw model.spectral ∧
    (∀ k,bellMass model point k=1/2 ∧ bellScore model point k=0) ∧
    ¬ForeclosurePredicate (row kappa) :=
  ⟨actual_compatible kappa,actual_BaseLawful,actual_within_original_family,actual_guard kappa,
    actual_coupling_positive,actual_force,actual_GIE,actual_not_GPT,actual_not_null,rfl,
    OriginalNoiseAlternative.Noise.actual_spectral_law,fun k => ⟨actual_bell_mass k,actual_bell_score k⟩,
    original_foreclosure_refuted kappa⟩
end SixBirdsQGGR.Verdict.OriginalZeroResponse
end

