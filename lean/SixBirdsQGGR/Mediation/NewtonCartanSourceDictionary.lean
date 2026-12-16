import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.FixedBackgroundNewtonCartan
import SixBirdsQGGR.Mediation.NativeMediatorBasisTransport
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
P5965. SOURCE ONLY, uncompiled/uncredited. Original V2.D2.DILATION/ADAPTERS.
SHL Eq.(1) is treated as a genuine real worldline work integral. Its vanishing
is proved in the one-fixed-geometry/same-gauge case. It is NOT identified with
the independent local Newtonian Lagrangian action. The latter's accepted
finite-path/eikonal law is consumed pointwise for arbitrary finite background
and preparation/worldline tables. No source geometry is declared a GPT without
the explicit operational choice and matrix/readout dictionary below.
-/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.NewtonCartanSourceDictionary
open FixedMediatorWords ProcessEmbedding FullTier3RecordTransport Tier3AdmissionAdapter
open NativeClassicalWire FiniteGPTMediation NativeMediatorBasisTransport

abbrev ChartSpace := ℝ × FixedBackgroundNewtonCartan.Space

/-- Pullback of SHL Eq.(1) in a Newtonian chart: t_a xi^a is xi.1;
the two contracted clock factors and proper-time factor give xi.1^3.
For the actual chart worldlines below xi.1=1 and dS is absolute-time ds.
No finite work sum or action-promotion identity is used. -/
def relativeWork (mass duration : ℝ) (γ ξ : ℝ → ChartSpace)
    (reference errant : ChartSpace → ℝ) : ℝ :=
  mass * ∫ s in Icc 0 duration,
    (ξ s).1^3 * (fderiv ℝ (fun z => errant z-reference z) (γ s)) (ξ s)

theorem same_gauge_relativeWork (mass duration : ℝ) (γ ξ : ℝ → ChartSpace)
    (φ : ChartSpace → ℝ) (c : ℝ) :
    relativeWork mass duration γ ξ φ (fun z => φ z+c) = 0 := by
  have hc : (fun z => φ z+c-φ z) = fun _ => c := by funext z; ring
  simp (config := {congrConsts := false}) [relativeWork,hc,fderiv_const_apply]

theorem fixed_geometry_relativeWork (mass duration : ℝ) (γ ξ : ℝ → ChartSpace)
    (φ : ChartSpace → ℝ) : relativeWork mass duration γ ξ φ φ = 0 := by
  simpa (config := {congrConsts := false}) only [add_zero] using same_gauge_relativeWork mass duration γ ξ φ 0

/-- Discriminating analytic gauge control. Eq.(1)/fn.3 vanishes for a constant
gauge shift; m*(phi'-phi)*T is not an unconditional identity for that integral. -/
theorem gauge_work_not_static_potential_action (γ ξ : ℝ → ChartSpace) :
    relativeWork 1 1 γ ξ (fun _ => 0) (fun _ => 1) = 0 ∧
      (1:ℝ)*(1-0)*1 ≠ 0 := by
  constructor
  · simpa (config := {congrConsts := false}) using same_gauge_relativeWork 1 1 γ ξ (fun _ => 0) 1
  · norm_num

section FiniteSource
variable {G : Type} [Fintype G] [DecidableEq G]

/-- A finite collection of static Newtonian-chart test-particle models.
Worldlines may depend on the external background label. Each local entry is
the accepted genuine real-integral model. Only primitive chart/path/physical
constant data occur here; there is no factorization, classicality or return field.
The common hbar is fixed BEFORE comparison; no fitted phase scale is selected. -/
structure SourceTable (G : Type) where
  hbar : ℝ
  hbar_positive : 0 < hbar
  model : G → FixedBackgroundNewtonCartan.Data PUnit
  same_hbar : ∀ g, (model g).hbar = hbar

def Regular (D : SourceTable G) : Prop := ∀ g, FixedBackgroundNewtonCartan.Regular (D.model g)

/-- Exact inclusion of every accepted finite-background chart model. This
also exhibits inhabited source tables without assuming any desired process. -/
def restrictGeometry (D : FixedBackgroundNewtonCartan.Data G) (g : G) :
    FixedBackgroundNewtonCartan.Data PUnit where
  duration := D.duration
  duration_positive := D.duration_positive
  massA := D.massA
  massB := D.massB
  hbar := D.hbar
  massA_positive := D.massA_positive
  massB_positive := D.massB_positive
  hbar_positive := D.hbar_positive
  potential := fun _ => D.potential g
  positionA := D.positionA
  positionB := D.positionB
  velocityA := D.velocityA
  velocityB := D.velocityB
  velocityA_derivative := D.velocityA_derivative
  velocityB_derivative := D.velocityB_derivative

def fromAcceptedData (D : FixedBackgroundNewtonCartan.Data G) : SourceTable G where
  hbar := D.hbar
  hbar_positive := D.hbar_positive
  model := restrictGeometry D
  same_hbar := fun _ => rfl

theorem fromAcceptedData_regular (D : FixedBackgroundNewtonCartan.Data G)
    (hD : FixedBackgroundNewtonCartan.Regular D) : Regular (fromAcceptedData D) := by
  intro g
  constructor
  · intro a _; exact hD.integrableA a g
  · intro b _; exact hD.integrableB b g

def worldlineA (D : SourceTable G) (g : G) (a : Qubit) (s : ℝ) : ChartSpace :=
  (s,(D.model g).positionA a s)
def worldlineB (D : SourceTable G) (g : G) (b : Qubit) (s : ℝ) : ChartSpace :=
  (s,(D.model g).positionB b s)
def velocityA (D : SourceTable G) (g : G) (a : Qubit) (s : ℝ) : ChartSpace :=
  (1,(D.model g).velocityA a s)
def velocityB (D : SourceTable G) (g : G) (b : Qubit) (s : ℝ) : ChartSpace :=
  (1,(D.model g).velocityB b s)

theorem worldlineA_derivative (D : SourceTable G) (g : G) (a : Qubit)
    (s : ℝ) (hs : s ∈ Icc 0 (D.model g).duration) :
    HasDerivAt (worldlineA D g a) (velocityA D g a s) s :=
  (hasDerivAt_id s).prodMk ((D.model g).velocityA_derivative a s hs)

theorem worldlineB_derivative (D : SourceTable G) (g : G) (b : Qubit)
    (s : ℝ) (hs : s ∈ Icc 0 (D.model g).duration) :
    HasDerivAt (worldlineB D g b) (velocityB D g b s) s :=
  (hasDerivAt_id s).prodMk ((D.model g).velocityB_derivative b s hs)

def chartPotential (D : SourceTable G) (g : G) (z : ChartSpace) : ℝ :=
  (D.model g).potential PUnit.unit z.2

/-- In the fixed-classical-geometry family the actual branch and laboratory
reference use this SAME source potential, not a joint-path-selected geometry. -/
def mismatchA (D : SourceTable G) (a : Qubit) (g : G) : ℝ :=
  relativeWork (D.model g).massA (D.model g).duration
    (worldlineA D g a) (velocityA D g a) (chartPotential D g) (chartPotential D g)
def mismatchB (D : SourceTable G) (b : Qubit) (g : G) : ℝ :=
  relativeWork (D.model g).massB (D.model g).duration
    (worldlineB D g b) (velocityB D g b) (chartPotential D g) (chartPotential D g)

theorem mismatchA_zero (D : SourceTable G) (a : Qubit) (g : G) : mismatchA D a g = 0 :=
  fixed_geometry_relativeWork _ _ _ _ _
theorem mismatchB_zero (D : SourceTable G) (b : Qubit) (g : G) : mismatchB D b g = 0 :=
  fixed_geometry_relativeWork _ _ _ _ _

def actionA (D : SourceTable G) (a : Qubit) (g : G) : ℝ :=
  FixedBackgroundNewtonCartan.actionA (D.model g) a PUnit.unit
def actionB (D : SourceTable G) (b : Qubit) (g : G) : ℝ :=
  FixedBackgroundNewtonCartan.actionB (D.model g) b PUnit.unit
def totalAction (D : SourceTable G) (x : Path) (g : G) : ℝ :=
  FixedBackgroundNewtonCartan.totalAction (D.model g) x PUnit.unit

theorem action_additive (D : SourceTable G) (hD : Regular D) (x : Path) (g : G) :
    totalAction D x g = actionA D x.1 g+actionB D x.2 g :=
  FixedBackgroundNewtonCartan.totalAction_eq_add (D.model g) (hD g) x PUnit.unit

theorem action_rectangle_zero (D : SourceTable G) (hD : Regular D) (g : G) :
    totalAction D (0,0) g+totalAction D (1,1) g-
      totalAction D (0,1) g-totalAction D (1,0) g = 0 := by
  rw [action_additive D hD,action_additive D hD,action_additive D hD,action_additive D hD]
  ring

def localA (D : SourceTable G) (a : Qubit) : CMatrix G G :=
  FixedBackgroundNewtonCartan.diagonalPhase D.hbar (actionA D a)
def localB (D : SourceTable G) (b : Qubit) : CMatrix G G :=
  FixedBackgroundNewtonCartan.diagonalPhase D.hbar (actionB D b)
def totalTable (D : SourceTable G) (x : Path) : CMatrix G G :=
  FixedBackgroundNewtonCartan.diagonalPhase D.hbar (totalAction D x)

theorem totalTable_valid (D : SourceTable G) (x : Path) : IsEncoding (totalTable D x) :=
  FixedBackgroundNewtonCartan.diagonalPhase_valid _ _

/-- Exact slice return to the accepted one-background finite-path phase rule.
The work integral is not added to this action or assigned action units. -/
theorem same_background_phase_return (D : SourceTable G) (x : Path) (g : G) :
    totalTable D x g g =
      FixedBackgroundNewtonCartan.totalTable (D.model g) x PUnit.unit PUnit.unit := by
  change (Matrix.diagonal (fun h =>
      FixedBackgroundNewtonCartan.phase D.hbar (totalAction D x h))) g g =
    (Matrix.diagonal (fun h : PUnit => FixedBackgroundNewtonCartan.phase (D.model g).hbar
      (FixedBackgroundNewtonCartan.totalAction (D.model g) x h))) PUnit.unit PUnit.unit
  simp (config := {congrConsts := false}) only [Matrix.diagonal_apply_eq,D.same_hbar]
  rfl

theorem local_factorization (D : SourceTable G) (hD : Regular D) (a b : Qubit) :
    totalTable D (a,b) = localB D b*localA D a := by
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext g
  rw [action_additive D hD]
  exact FixedBackgroundNewtonCartan.phase_add _ _ _

/-- Operational choice fixed before comparison: two nondemolition local
phase couplings on path qubits and the classical external geometry register.
No AB constructor and no availability of arbitrary local unitaries. -/
def alphabet (D : SourceTable G) : NativeAlphabet Qubit G where
  lab := fun c => if c=0 then .a else .b
  operation := fun c => if c=0 then ControlledSchur.controlled (localA D)
    else ControlledSchur.controlled (localB D)
  unitary := by
    intro c
    by_cases hc : c=0
    · simp (config := {congrConsts := false}) only [if_pos hc]
      exact ControlledSchur.controlled_isometry _ (fun _ => FixedBackgroundNewtonCartan.diagonalPhase_valid _ _)
    · simp (config := {congrConsts := false}) only [if_neg hc]
      exact ControlledSchur.controlled_isometry _ (fun _ => FixedBackgroundNewtonCartan.diagonalPhase_valid _ _)

def schedule : List Qubit := [0,1]
def declared : Finset Qubit := {0,1}
def admitted (D : SourceTable G) (l : Lab) (T : CMatrix (Qubit × G) (Qubit × G)) : Prop :=
  (l=.a ∧ T=ControlledSchur.controlled (localA D)) ∨
  (l=.b ∧ T=ControlledSchur.controlled (localB D))

theorem scheduled_admission (D : SourceTable G) :
    ScheduledAdmission (alphabet D) schedule declared (admitted D) := by
  constructor
  · intro c hc
    simpa (config := {congrConsts := false}) only [schedule,List.mem_cons,List.mem_singleton,declared,Finset.mem_insert,
      Finset.mem_singleton,List.not_mem_nil,or_false] using hc
  · intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · subst c; exact Or.inl ⟨rfl,rfl⟩
    · have hc1 : c=1 := Finset.mem_singleton.mp hc
      subst c
      exact Or.inr ⟨rfl,rfl⟩

theorem circuit_dictionary (D : SourceTable G) (hD : Regular D) :
    circuit (alphabet D) schedule = ControlledSchur.controlled (totalTable D) := by
  have ha : globalOperation (alphabet D) 0 = agGate (localA D) := rfl
  have hb : globalOperation (alphabet D) 1 = bgGate (localB D) := rfl
  change (1*globalOperation (alphabet D) 1)*globalOperation (alphabet D) 0 = _
  rw [Matrix.one_mul,ha,hb,ag_dictionary,bg_dictionary,ControlledSchur.controlled_mul]
  apply congrArg ControlledSchur.controlled
  funext x
  exact (local_factorization D hD x.1 x.2).symm

/-- Actual declarations are CQ; classical support is proved from the
source-derived diagonal matrices, not postulated as an adapter field. -/
theorem local_CQ (D : SourceTable G) (c : Qubit) : CQ ((alphabet D).operation c) := by
  intro a b g h hgh
  change (if c=0 then ControlledSchur.controlled (localA D)
    else ControlledSchur.controlled (localB D)) (a,g) (b,h) = 0
  by_cases hc : c=0
  · rw [if_pos hc]
    change (if a=b then (Matrix.diagonal (fun k =>
      FixedBackgroundNewtonCartan.phase D.hbar (actionA D a k))) g h else 0) = 0
    simp (config := {congrConsts := false}) only [Matrix.diagonal_apply_ne _ hgh,ite_self]
  · rw [if_neg hc]
    change (if a=b then (Matrix.diagonal (fun k =>
      FixedBackgroundNewtonCartan.phase D.hbar (actionB D a k))) g h else 0) = 0
    simp (config := {congrConsts := false}) only [Matrix.diagonal_apply_ne _ hgh,ite_self]

/-- The actual represented coupling algebra, earned from those matrices. -/
def couplingAlgebra : StarSubalgebra ℂ (CMatrix G G) where
  carrier := Set.range Matrix.diagonal
  zero_mem' := ⟨0,Matrix.diagonal_zero'⟩
  one_mem' := ⟨1,Matrix.diagonal_one'⟩
  add_mem' := by
    rintro _ _ ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨d+e,(Matrix.diagonal_add d e).symm⟩
  mul_mem' := by
    rintro _ _ ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨d*e,(Matrix.diagonal_mul_diagonal d e).symm⟩
  algebraMap_mem' := by
    intro z
    exact ⟨_,(Matrix.algebraMap_eq_diagonal z).symm⟩
  star_mem' := by
    rintro _ ⟨d,rfl⟩
    exact ⟨star d,(Matrix.diagonal_conjTranspose d).symm⟩

theorem coupling_commutative (a b : couplingAlgebra (G := G)) : a*b=b*a := by
  apply Subtype.ext
  obtain ⟨d,hd⟩ := a.property
  obtain ⟨e,he⟩ := b.property
  change a.val*b.val=b.val*a.val
  rw [←hd,←he,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext g
  exact mul_comm _ _

theorem actual_coefficient_mem (D : SourceTable G) (c a b : Qubit) :
    coefficient ((alphabet D).operation c) a b ∈ couplingAlgebra (G := G) := by
  refine ⟨fun g => coefficient ((alphabet D).operation c) a b g g,?_⟩
  ext g h
  by_cases hgh : g=h
  · subst h; rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hgh]
    exact (local_CQ D c a b g h hgh).symm

/-- Full simplex and full hypercube, with exact density/effect Born return.
This operational definition is a construction choice, not a deduction that
an ordinary NC geometry was already a GPT in SHL or the frozen proposal. -/
theorem classical_readout (p : ClassicalState G) (e : ClassicalEffect G) :
    Classification.born (FixedBackgroundNewtonCartan.backgroundDensity p) (effectMatrix e.value) = effectEvaluation e p :=
  FixedBackgroundNewtonCartan.background_born p e

theorem full_diagonal_state_coverage (σ : Density G)
    (hσ : NativeGPTProcessApplication.DiagonalMediator σ) :
    ∃ p : ClassicalState G, FixedBackgroundNewtonCartan.backgroundDensity p=σ :=
  NativeGPTProcessApplication.diagonal_density_coverage σ hσ

theorem full_effect_hypercube (q : G → ℝ) :
    (effectMatrix q).PosSemidef ∧ (1-effectMatrix q).PosSemidef ↔
      ∀ g, 0≤q g ∧ q g≤1 := FixedBackgroundNewtonCartan.physical_effects q

/-- Actual standard classical composite: the block carrier embeds faithfully,
positivity and discard are proved returns, not desired classicality fields. -/
theorem composite_dictionary (z : G → CMatrix Path Path) :
    CQ (embedMatrix z) ∧ ((embedMatrix z).PosSemidef ↔ ∀ g, (z g).PosSemidef) ∧
      Matrix.trace (embedMatrix z) = ∑ g, Matrix.trace (z g) ∧
      partialTraceRight (embedMatrix z) = ∑ g, z g :=
  ⟨embedMatrix_CQ z,embedMatrix_positive_iff z,trace_embedMatrix z,partialTraceRight_embedMatrix z⟩

theorem source_Tier3_return {K : Type} [Fintype K] [DecidableEq K] {F : K → Type}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)] {O : Type} [Fintype O]
    (D : SourceTable G) (hD : Regular D) (C : Convention G F O) :
    Returns (alphabet D) schedule (totalTable D) (totalTable_valid D) C :=
  returns_of_circuit _ _ _ _ C (circuit_dictionary D hD)

theorem conditional_geometry_unchanged (D : SourceTable G) (p : ClassicalState G) (x : Path) :
    (stage0Conditional (totalTable D) (totalTable_valid D) (FixedBackgroundNewtonCartan.backgroundDensity p) x).matrix =
      (FixedBackgroundNewtonCartan.backgroundDensity p).matrix :=
  FixedBackgroundNewtonCartan.diagonalPhase_preserves_background _ _ p

theorem conditional_source_probability (D : SourceTable G) (p : ClassicalState G)
    (x : Path) (e : ClassicalEffect G) :
    Classification.born
      (stage0Conditional (totalTable D) (totalTable_valid D) (FixedBackgroundNewtonCartan.backgroundDensity p) x)
      (effectMatrix e.value) = effectEvaluation e p := by
  change (Matrix.trace (effectMatrix e.value *
    (stage0Conditional (totalTable D) (totalTable_valid D)
      (FixedBackgroundNewtonCartan.backgroundDensity p) x).matrix)).re = _
  rw [conditional_geometry_unchanged]
  exact classical_readout p e

/-- Full chronological classical-block/effect return on the ORIGINAL joint
carrier. Both primitive positivity and classical support preservation are
earned from the actual matrices; no whole-word return is an input field. -/
theorem source_effect_word_dictionary (D : SourceTable G) (ρ : Density Path)
    (p : ClassicalState G) (e : ClassicalEffect G) :
    nativeReadout e.value
      (nativeState (alphabet D) schedule (ρ.tensor (FixedBackgroundNewtonCartan.backgroundDensity p))).matrix =
    matrix (readout e.value (blockRun (NativeGPTProcessApplication.jointPhi (alphabet D)) schedule
      (fun g => p.weight g • HermitianGPTSeparability.ofDensity ρ))) := by
  have hp : BlockPositive (fun g => p.weight g • HermitianGPTSeparability.ofDensity ρ) :=
    fun g => ρ.positive.smul (p.nonnegative g)
  have hc (c : Qubit) : PreservesClassical (NativeGPTProcessApplication.jointPhi (alphabet D) c) :=
    AtomicMediatorAlgebra.jointPhi_preservesClassical (alphabet D) c
      (AtomicMediatorAlgebra.atomicCommutation_of_CQ _ (local_CQ D c))
  have h := native_word_readout (NativeGPTProcessApplication.jointPhi (alphabet D)) Set.univ
    (fun c _ => conjugation_positive (globalOperation (alphabet D) c))
    (fun c _ => hc c) schedule (fun _ _ => Set.mem_univ _)
    (fun g => p.weight g • HermitianGPTSeparability.ofDensity ρ) hp e.value
  rw [←NativeGPTProcessApplication.initial_embed ρ p] at h
  change nativeReadout e.value
    (HermitianGPTSeparability.matrix
      (nativeRun (NativeGPTProcessApplication.jointPhi (alphabet D)) schedule
        (HermitianGPTSeparability.ofDensity
          (ρ.tensor (NativeGPTProcessApplication.classicalDensity p))))) = _ at h
  rw [NativeGPTProcessApplication.nativeRun_nativeState] at h
  exact h

theorem actual_output_separable (D : SourceTable G) (ρ : Density Path)
    (hρ : Classification.SeparableMatrix ρ.matrix) (p : ClassicalState G) :
    Classification.SeparableMatrix
      ((nativeState (alphabet D) schedule (ρ.tensor (FixedBackgroundNewtonCartan.backgroundDensity p))).marginalRight).matrix :=
  native_separable_of_commutative_couplingAlgebra (alphabet D) couplingAlgebra coupling_commutative
    Set.univ (fun c _ a b => actual_coefficient_mem D c a b) schedule
    (fun _ _ => Set.mem_univ _) ρ hρ (FixedBackgroundNewtonCartan.backgroundDensity p)

theorem actual_operational_GGS (D : SourceTable G) (ρ : Density Path)
    (hρ : Classification.SeparableMatrix ρ.matrix) (p : ClassicalState G) :
    ¬ FiniteGPTOperationalDictionary.FrameworkEntangled
      (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.system Qubit)
      (HermitianGPTSeparability.system Path) (HermitianGPTSeparability.product Qubit Qubit)
      (HermitianGPTSeparability.ofDensity
        ((nativeState (alphabet D) schedule (ρ.tensor (FixedBackgroundNewtonCartan.backgroundDensity p))).marginalRight)) :=
  native_no_entanglement_of_commutative_couplingAlgebra (alphabet D) couplingAlgebra coupling_commutative
    Set.univ (fun c _ a b => actual_coefficient_mem D c a b) schedule
    (fun _ _ => Set.mem_univ _) ρ hρ (FixedBackgroundNewtonCartan.backgroundDensity p)

/-- Arbitrary finite maintained preparation/worldline tables. The primitive
preparation rule is exactly initially separable AB and independent classical G.
No SEP output, circuit, return, persistence or classification is a field. -/
structure Family (P : Type) where
  table : P → SourceTable G
  regular : ∀ q, Regular (table q)
  matter : P → Density Path
  initially_separable : ∀ q, Classification.SeparableMatrix (matter q).matrix
  geometry : P → ClassicalState G

theorem every_finite_preparation {P : Type} [Fintype P] (D : Family (G := G) P) (q : P) :
    ScheduledAdmission (alphabet (D.table q)) schedule declared (admitted (D.table q)) ∧
      (∀ a b g, mismatchA (D.table q) a g=0 ∧ mismatchB (D.table q) b g=0) ∧
      circuit (alphabet (D.table q)) schedule = ControlledSchur.controlled (totalTable (D.table q)) ∧
      Classification.SeparableMatrix
        ((nativeState (alphabet (D.table q)) schedule
          ((D.matter q).tensor (FixedBackgroundNewtonCartan.backgroundDensity (D.geometry q)))).marginalRight).matrix := by
  exact ⟨scheduled_admission _,fun a b g => ⟨mismatchA_zero _ a g,mismatchB_zero _ b g⟩,
    circuit_dictionary _ (D.regular q),actual_output_separable _ _ (D.initially_separable q) _⟩

/-- Concrete accepted nonconstant quadratic-potential/static-distinct-arm
family, now returned through the actual NC dictionary and native GGS. -/
def quadraticSource : SourceTable Qubit :=
  fromAcceptedData FixedBackgroundNewtonCartan.quadraticExample

theorem quadraticSource_regular : Regular quadraticSource :=
  fromAcceptedData_regular _ FixedBackgroundNewtonCartan.quadraticExample_regular

theorem quadraticSource_separable (ρ : Density Path)
    (hρ : Classification.SeparableMatrix ρ.matrix) (p : ClassicalState Qubit) :
    Classification.SeparableMatrix
      ((nativeState (alphabet quadraticSource) schedule
        (ρ.tensor (FixedBackgroundNewtonCartan.backgroundDensity p))).marginalRight).matrix :=
  actual_output_separable quadraticSource ρ hρ p

end FiniteSource

/-! Elimination control. This is the actual Newtonian pair energy for two
unit masses/G=1 at distinct collinear arms A=0,1 and B=3,4. Its nonlocal
rectangle excludes an A-only+B-only Hamiltonian on the reduced AB carrier.
It is a DIRECT AB primitive, not a counterexample to the local dictionary. -/
def pairEnergy (x : Path) : ℝ :=
  -1 / |(if x.1=0 then (0:ℝ) else 1)-(if x.2=0 then (3:ℝ) else 4)|

theorem eliminated_pair_rectangle :
    pairEnergy (0,0)+pairEnergy (1,1)-pairEnergy (0,1)-pairEnergy (1,0) = 1/12 := by
  norm_num [pairEnergy]

theorem eliminated_pair_not_local_action :
    ¬ ∃ A B : Qubit → ℝ, ∀ a b, pairEnergy (a,b)=A a+B b := by
  rintro ⟨A,B,h⟩
  have hr := eliminated_pair_rectangle
  rw [h 0 0,h 1 1,h 0 1,h 1 0] at hr
  linarith

def pairHamiltonian : CMatrix Path Path := Matrix.diagonal (fun x => (pairEnergy x : ℂ))

theorem eliminated_pair_not_local_Hamiltonian :
    ¬ ∃ A B : CMatrix Qubit Qubit,
      pairHamiltonian = A ⊗ₖ (1 : CMatrix Qubit Qubit)+(1 : CMatrix Qubit Qubit) ⊗ₖ B := by
  rintro ⟨A,B,h⟩
  apply eliminated_pair_not_local_action
  refine ⟨fun a => (A a a).re,fun b => (B b b).re,?_⟩
  intro a b
  have he := congrArg (fun X : CMatrix Path Path => (X (a,b) (a,b)).re) h
  simpa (config := {congrConsts := false}) [pairHamiltonian,Matrix.kroneckerMap_apply,Matrix.one_apply] using he

end SixBirdsQGGR.Mediation.NewtonCartanSourceDictionary
end
