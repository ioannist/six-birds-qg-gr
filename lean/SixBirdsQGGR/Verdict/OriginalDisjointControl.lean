import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalTOPlusCore

/-! Disjoint-source countercontrol, constructed from the frozen P6205 packet. Native mediator M and order control C are
literally disjoint. Accepted native CZ and temporal GHZ operators are reused
at their actual independent input types. No field assumes positive observations,
an adapter or a verdict. The original universe and predicates are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalDisjointControl
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

abbrev Native := Classification.Path × Process.Qubit
def control : Density Process.Qubit := WitnessModel.control
abbrev core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,PositiveBusBridge.alphabet,PositiveBusBridge.word,none,.disjoint control,.quantum⟩
def point : FrozenCarrier.Preparation core :=
  ⟨Classification.productInput,Density.basis 0,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩
def queryOfOld : Query PositiveBusBridge.core → Query core
  | .native E => .native E
  | .order E => .order E
def model : Model where
  core := core
  point := point
  domain := ⟨none,none,none,true⟩
  referenceMediator := PositiveBusBridge.halfMediator
  temporal := OriginalTOPlusCore.temporal
  temporalWord := []
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator := PositivePackage.Physics.generator
  gravityCode _ := true
  duration _ := Real.pi
  contextCount := 0
  contexts := Fin.elim0
  menu := PositivePackage.Frame.menu.map queryOfOld
  capacity := 32768
def row (kappa : Comparator) : Row := ⟨.pos,.seqAGBG,.pos,.pos,.unknown,kappa⟩

theorem actual_disjoint : model.core.order=.disjoint control := rfl
theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=control.matrix := rfl
theorem control_positive (c : Process.Qubit) : 0<(control.matrix c c).re := by
  rw [control,WitnessModel.control_entry]
  norm_num
theorem allowed_all (p : FrozenCarrier.Preparation core) : allowed model p := by
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro _ c
  change 0<(control.matrix c c).re
  exact control_positive c
def preparation (rho : Density Classification.Path) (psi : Process.Qubit → ℂ)
    (hn : Normalized psi) (sigma : Density Process.Qubit) : Preparation model :=
  ⟨⟨rho,sigma,psi,hn⟩,allowed_all _⟩
theorem full_preparation_variability (rho : Density Classification.Path)
    (psi : Process.Qubit → ℂ) (hn : Normalized psi) (sigma : Density Process.Qubit) :
    (preparation rho psi hn sigma).val.matter=rho ∧
    (preparation rho psi hn sigma).val.target=psi ∧
    (preparation rho psi hn sigma).val.mediator=sigma := ⟨rfl,rfl,rfl⟩

/-- Actual independent source: native AB×M and an EXTRA control C factor.
The density is constructed using positivity/normalization-preserving tensors. -/
def jointSource (p : FrozenCarrier.Preparation core) : Density (Native × Process.Qubit) :=
  (p.matter.tensor p.mediator).tensor control
theorem source_native_return (p : FrozenCarrier.Preparation core) :
    (jointSource p).marginalRight.matrix=p.matter.matrix ⊗ₖ p.mediator.matrix := by
  ext i j
  change (∑ c,(p.matter.matrix ⊗ₖ p.mediator.matrix) i j*control.matrix c c)=_
  rw [← Finset.mul_sum,show (∑ c,control.matrix c c)=1 from control.trace_one,mul_one]
theorem source_control_return (p : FrozenCarrier.Preparation core) :
    ((jointSource p).reindex (Equiv.prodComm Native Process.Qubit)).marginalRight.matrix=control.matrix := by
  ext c d
  change (∑ x : Native,(p.matter.tensor p.mediator).matrix x x*control.matrix c d)=_
  rw [← Finset.sum_mul,show (∑ x,(p.matter.tensor p.mediator).matrix x x)=1 from
    (p.matter.tensor p.mediator).trace_one,one_mul]
def temporalLayout : (Native × Process.Qubit) ≃ ((Process.Qubit × Classification.Path) × Process.Qubit) where
  toFun q := ((q.2,q.1.1),q.1.2)
  invFun q := ((q.1.2,q.2),q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
theorem source_temporal_return (p : FrozenCarrier.Preparation core) :
    ((jointSource p).reindex temporalLayout).marginalRight.matrix=control.matrix ⊗ₖ p.matter.matrix := by
  ext ⟨c,x⟩ ⟨d,y⟩
  change (∑ m : Process.Qubit,(p.matter.matrix x y*p.mediator.matrix m m)*control.matrix c d)=_
  calc
    _=(p.matter.matrix x y*(∑ m : Process.Qubit,p.mediator.matrix m m))*control.matrix c d := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _=control.matrix c d*p.matter.matrix x y := by
      rw [show (∑ m : Process.Qubit,p.mediator.matrix m m)=1 from p.mediator.trace_one]
      ring
    _=_ := rfl
theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=
      (PositiveBusBridge.cz*p.matter.matrix*PositiveBusBridge.czᴴ) ⊗ₖ p.mediator.matrix :=
  PositiveBusBridge.native_matrix ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_matter (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).marginalRight.matrix=
      PositiveBusBridge.cz*p.matter.matrix*PositiveBusBridge.czᴴ :=
  PositiveBusBridge.native_matter ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_mediator (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.mediatorOutput core p).matrix=p.mediator.matrix :=
  PositiveBusBridge.native_mediator ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_channel_return (rho : Density Classification.Path) : nativeMatterChannel model rho.matrix=
    PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ := by
  rw [nativeMatterChannel_density_return]
  exact native_matter _
theorem native_experiment_on_joint_source (p : FrozenCarrier.Preparation core) :
    (ProcessEmbedding.circuit core.alphabet core.word ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))*
      (jointSource p).matrix*
      (ProcessEmbedding.circuit core.alphabet core.word ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))ᴴ=
    (FrozenCarrier.nativeOutput core p).matrix ⊗ₖ control.matrix := by
  change (ProcessEmbedding.circuit core.alphabet core.word ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))*
      ((p.matter.matrix ⊗ₖ p.mediator.matrix) ⊗ₖ control.matrix)*
      (ProcessEmbedding.circuit core.alphabet core.word ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))ᴴ=_
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  rfl
theorem independent_temporal_input (p : FrozenCarrier.Preparation core) :
    ((FrozenCarrier.orderControl core p).tensor p.matter).matrix=
      ((jointSource p).reindex temporalLayout).marginalRight.matrix :=
  (source_temporal_return p).symm
/-- At the tested point M=|0>, whereas the independent C=|+> has a nonzero
offdiagonal. Equality of their dimension or selected diagonal weights is not
used to identify physical factors. -/
theorem actual_control_differs_from_native_M :
    (FrozenCarrier.orderControl core point).matrix≠(FrozenCarrier.mediatorOutput core point).matrix := by
  intro h
  rw [control_matrix,native_mediator] at h
  have he := congrArg (fun X : CMatrix Process.Qubit Process.Qubit => X 0 1) h
  change control.matrix (0 : Process.Qubit) 1 = (Density.basis (0 : Process.Qubit)).matrix 0 1 at he
  norm_num [control,WitnessModel.control_entry,Density.basis_matrix,Matrix.single_apply] at he

theorem actual_force : forceSignal model=1 := PositivePackage.Physics.actual_force_signal
theorem actual_GIE : entanglementSignal model=1/2 := by
  change negativity (Classification.partialTranspose (FrozenCarrier.nativeOutput core point).marginalRight.matrix)=_
  rw [native_matter]
  have h := PositivePackage.Physics.actual_negativity
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput PositiveBusBridge.core PositivePackage.Physics.model.point).marginalRight.matrix)=1/2 at h
  rw [PositiveBusBridge.native_matter] at h
  exact h
/-- Only the actual input/control square is new; the accepted GHZ matrix
identity, phases, conditional Bell scores and margins are not re-expanded. -/
theorem temporal_density_return : (temporalDensity model point).matrix=
    (temporalDensity OriginalTOPlusCore.model OriginalTOPlusCore.model.point).matrix := by
  change OriginalTOPlusCore.temporalOperation*(control.matrix ⊗ₖ Classification.productInput.matrix)*
      OriginalTOPlusCore.temporalOperationᴴ=
    OriginalTOPlusCore.temporalOperation*((FrozenCarrier.orderControl OriginalTOPlusCore.core
      OriginalTOPlusCore.model.point).matrix ⊗ₖ Classification.productInput.matrix)*OriginalTOPlusCore.temporalOperationᴴ
  rw [OriginalTOPlusCore.control_matrix]
  rfl
theorem actual_temporal_GHZ : (temporalDensity model point).matrix=OriginalTOPlusCore.ghz :=
  temporal_density_return.trans OriginalTOPlusCore.temporal_density
theorem temporal_selected_return (k : Process.Qubit) : temporalSelected model point k=
    temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point k := by
  unfold temporalSelected
  rw [temporal_density_return]
theorem bell_mass_return (k : Process.Qubit) : bellMass model point k=
    bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point k :=
  congrArg TemporalTest.mass (temporal_selected_return k)
theorem bell_score_return (k : Process.Qubit) : bellScore model point k=
    bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point k :=
  congrArg TemporalTest.conditionalCHSH (temporal_selected_return k)
theorem actual_bell_mass (k : Process.Qubit) : bellMass model point k=1/2 :=
  (bell_mass_return k).trans (OriginalTOPlusCore.actual_bell_mass k)
theorem actual_bell_score (k : Process.Qubit) : bellScore model point k=
    if k=0 then -2*Real.sqrt 2 else 0 :=
  (bell_score_return k).trans (OriginalTOPlusCore.actual_bell_score k)
theorem actual_TO : temporalCompatible .pos model := by
  obtain ⟨k,hm,hs⟩ := OriginalTOPlusCore.actual_temporal_positive
  refine ⟨k,?_,?_⟩
  · change TemporalTest.branchSensitivity≤bellMass model point k
    rw [bell_mass_return]; exact hm
  · change 2+TemporalTest.scoreError < |bellScore model point k|
    rw [bell_score_return]; exact hs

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
theorem actual_generator_law : GeneratorLaw model := PositivePackage.Physics.actual_generator_law
theorem actual_mediated_design : MediatedDesign model :=
  ⟨rfl,⟨(0:Fin 2),rfl,rfl,PositivePackage.Physics.z_nonlocal⟩,
    ⟨(1:Fin 2),rfl,rfl,PositivePackage.Physics.x_nonlocal⟩⟩
theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨actual_mediated_design,?_⟩
  change 2+2+4+0+0+model.menu.length≤32768
  rw [menu_length]
  decide
theorem actual_operational_closure : OperationalClosure model := by
  intro c X h a b
  exact StarSubalgebra.mem_top
/-- This is the EXACT original disjoint branch of the source predicate.
It is explicitly weaker than the separate frozen same-system adapter. -/
theorem actual_temporal_attachment : TemporalAttachmentLaw model := trivial
theorem actual_source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model := by
  refine ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,
    PositivePackage.Physics.actual_newton,actual_generator_law,
    fun _ => ⟨OriginalTOPlusCore.actual_zych_law,actual_temporal_attachment,Classification.productInput_separable⟩,?_⟩
  intro h
  exact (h rfl).elim
theorem actual_admitted (kappa : Comparator) : admitted (row kappa) model :=
  ⟨trivial,allowed_all _,actual_operational_closure,by
    intro q hq
    have h := actual_menu_legal q hq
    cases q <;> exact h⟩
theorem actual_observations (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_TO,trivial⟩
  · change (1/40:ℝ)+1/1000<forceSignal model
    rw [actual_force]; norm_num
  · change (1/100:ℝ)+1/1000<entanglementSignal model
    rw [actual_GIE]; norm_num
theorem actual_compatible (kappa : Comparator) : model∈B (row kappa) :=
  ⟨actual_admitted kappa,actual_source_hypotheses kappa,actual_observations kappa⟩
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model := by
  refine ⟨⟨1,PositivePackage.Physics.actual_force_derivative⟩,
    fun _ => ⟨OriginalTOPlusCore.actual_zych_law,actual_temporal_attachment⟩,?_,model,actual_within_original_family⟩
  intro h
  have hc : (Tri.pos : Tri)=Tri.neg := h.1
  cases hc

/-- Exact typed failure on this model, not a global assertion that no other
physical embedding, changed attachment or future adapter can exist. -/
theorem no_frozen_same_system_adapter : ¬SharedWordLaw model := by
  rintro ⟨rest,e,h,_⟩
  cases h
theorem same_system_maintained_hypothesis_rejects (kappa : Comparator) :
    ¬(SourceHypotheses (row kappa) model ∧ SharedWordLaw model) :=
  fun h => no_frozen_same_system_adapter h.2
theorem actual_not_JOIN : ¬JoinPredicate model := fun h => no_frozen_same_system_adapter h.1
theorem actual_not_JOIN_certificate (kappa : Comparator) : ¬certificate (row kappa) .join model := actual_not_JOIN
theorem no_observation_to_same_system (kappa : Comparator) :
    ¬(∀ m : Model,ObsCompatible m (row kappa) → SharedWordLaw m) :=
  fun h => no_frozen_same_system_adapter (h model (actual_observations kappa))
theorem no_maintained_source_observation_to_same_system (kappa : Comparator) :
    ¬(∀ m : Model,m∈B (row kappa) → SharedWordLaw m) :=
  fun h => no_frozen_same_system_adapter (h model (actual_compatible kappa))
theorem no_universal_JOIN_bridge (kappa : Comparator) :
    ¬(∀ m : Model,m∈B (row kappa) → JoinPredicate m) :=
  fun h => actual_not_JOIN (h model (actual_compatible kappa))
/-- Actual reporting return: conclusive JOIN requires coverage and a unique
JOIN label, which together would certify this disjoint compatible member. -/
theorem no_conclusive_JOIN (kappa : Comparator) :
    ¬semantics.Primary (row kappa) (.conclusive .join) := by
  intro h
  obtain ⟨ell,hell⟩ := h.2.2.1 model (actual_compatible kappa)
  have hs : semantics.Supported (row kappa) ell := ⟨model,actual_compatible kappa,hell⟩
  have he : ell=Label.join := (h.2.2.2.1 ell).mp hs
  subst ell
  exact actual_not_JOIN_certificate kappa hell
theorem accepted_JOIN_still_supported : Label.join∈V (row .gpt) :=
  OriginalTOPlusCore.JoinReturn.original_headline_strict_row.2.2
theorem no_conclusive_headline (ell : Label) :
    ¬semantics.Primary (row .gpt) (.conclusive ell) := by
  intro h
  have he : Label.join=ell := (h.2.2.2.1 Label.join).mp accepted_JOIN_still_supported
  subst ell
  exact no_conclusive_JOIN .gpt h
theorem actual_headline_report_undetermined :
    ∃ why : Reason,semantics.report (row .gpt)=.undetermined why := by
  cases h : semantics.report (row .gpt) with
  | undetermined why => exact ⟨why,rfl⟩
  | conclusive ell =>
    have hp := semantics.report_primary (row .gpt)
    rw [h] at hp
    exact False.elim (no_conclusive_headline ell hp)
theorem original_disjoint_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ ObsCompatible model (row kappa) ∧
    SourceHypotheses (row kappa) model ∧ GuardLaw (row kappa) model ∧
    refinementFamily.Within model ∧ model.core.order=.disjoint control ∧
    forceSignal model=1 ∧ entanglementSignal model=1/2 ∧ temporalCompatible .pos model ∧
    (∀ k,bellMass model point k=1/2 ∧ bellScore model point k=if k=0 then -2*Real.sqrt 2 else 0) ∧
    ¬SharedWordLaw model ∧ ¬JoinPredicate model ∧
    ¬semantics.Primary (row kappa) (.conclusive .join) :=
  ⟨actual_compatible kappa,actual_observations kappa,actual_source_hypotheses kappa,actual_guard kappa,
    actual_within_original_family,rfl,actual_force,actual_GIE,actual_TO,
    fun k => ⟨actual_bell_mass k,actual_bell_score k⟩,no_frozen_same_system_adapter,actual_not_JOIN,
    no_conclusive_JOIN kappa⟩
end SixBirdsQGGR.Verdict.OriginalDisjointControl
end

