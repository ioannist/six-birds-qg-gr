import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.SectorGramComparator
import SixBirdsQGGR.Foundation.PinchingChannel
import SixBirdsQGGR.Dynamics.TrackBFullMatrixParents
import SixBirdsQGGR.Verdict.FrozenCarrier
import SixBirdsQGGR.Verdict.TemporalTest
import SixBirdsQGGR.Verdict.HybridSpectralTest
import SixBirdsQGGR.Join.PackageSemantics
import SixBirdsQGGR.Join.Foreclosure
import SixBirdsQGGR.Foundation.Negativity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Original V2.V.SEMANTICS: concrete definition/freeze candidate, SOURCE ONLY.
Primitive records contain operators, preparations, sources, events and budgets.
No primitive record contains a semantic label, score, certificate or verdict.
Source equations below are conditional admissibility predicates, not claims of
physical existence, row witnesses, model coverage or empirical adequacy.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Verdict.ConcreteSemantics
open Process Mediation Packages

inductive Event where
  | a1 | b1 | a2 | b2 | c1 | c2 | d
  deriving DecidableEq

abbrev Point := ℝ × (Fin 3 → ℝ)
def Spacelike (p q : Point) : Prop := (p.1-q.1)^2 < ∑ i, (p.2 i-q.2 i)^2
def CausalBefore (p q : Point) : Prop :=
  p.1 < q.1 ∧ (∑ i, (p.2 i-q.2 i)^2) ≤ (q.1-p.1)^2

structure LocalPrimitive where
  matrix : CMatrix Qubit Qubit
  legal : IsEncoding matrix

structure TemporalSource where
  a1 : LocalPrimitive
  b1 : LocalPrimitive
  a2 : LocalPrimitive
  b2 : LocalPrimitive
  operation : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path)
  legal : IsEncoding operation
  events : Qubit → Event → Point
  choiceX : Qubit → ℝ
  choiceY : Qubit → ℝ
  jointChoices : Qubit → Qubit → ℝ
  jointChoicesGivenSource : ℝ → Qubit → Qubit → ℝ
  localizationRadius : Qubit → Event → ℝ

def orderBranch (s : TemporalSource) (c : Qubit) : CMatrix Classification.Path Classification.Path :=
  if c=0 then (s.b1.matrix*s.a1.matrix) ⊗ₖ (s.b2.matrix*s.a2.matrix)
  else (s.a1.matrix*s.b1.matrix) ⊗ₖ (s.a2.matrix*s.b2.matrix)

def ZychPrimitiveLaw (s : TemporalSource) : Prop :=
  s.operation = ControlledSchur.controlled (orderBranch s) ∧
  (∀ x, 0 < s.choiceX x) ∧ (∑ x, s.choiceX x)=1 ∧
  (∀ y, 0 < s.choiceY y) ∧ (∑ y, s.choiceY y)=1 ∧
  (∀ x y, s.jointChoices x y=s.choiceX x*s.choiceY y) ∧
  (∀ sourceSeed x y, s.jointChoicesGivenSource sourceSeed x y=s.jointChoices x y) ∧
  (∀ c e, s.localizationRadius c e=0) ∧
  (∀ c, if c=0 then
    CausalBefore (s.events c .a1) (s.events c .b1) ∧
    CausalBefore (s.events c .a2) (s.events c .b2)
    else CausalBefore (s.events c .b1) (s.events c .a1) ∧
      CausalBefore (s.events c .b2) (s.events c .a2)) ∧
  (∀ c, ∀ e ∈ [Event.a1,Event.b1], CausalBefore (s.events c e) (s.events c .c1)) ∧
  (∀ c, ∀ e ∈ [Event.a2,Event.b2], CausalBefore (s.events c e) (s.events c .c2)) ∧
  (∀ c, (∀ x ∈ [Event.a1,Event.b1], ∀ y ∈ [Event.a2,Event.b2],
      Spacelike (s.events c x) (s.events c y)) ∧
    Spacelike (s.events c .c1) (s.events c .c2) ∧
    Spacelike (s.events c .c1) (s.events c .d) ∧
    Spacelike (s.events c .c2) (s.events c .d))

structure ForceSource where
  coupling : ℝ
  massA : ℝ
  massB : ℝ
  separation : ℝ
  potential : ℝ → ℝ
  forceUnit : ℝ

def NewtonSourceLaw (s : ForceSource) : Prop :=
  0 ≤ s.coupling ∧ 0 < s.massA ∧ 0 < s.massB ∧
  0 < s.separation ∧ 0 < s.forceUnit ∧
  (∀ r, 0 < r → s.potential r = -s.coupling*s.massA*s.massB/r)

inductive SpectrumSource where
  | original (p : HybridSpectralTest.ScaleFreeParameters)
  | einstein (p : HybridSpectralTest.ScaleFreeParameters)
  | environmental (p : HybridSpectralTest.EnvironmentalParameters)
  | otherNoise

/-- Centered source waveforms are raw primitives on two independent uniform
seeds. Delta kernels and the geodesic strain are COMPUTED from them. -/
structure SpectralSource where
  source : SpectrumSource
  mass : ℝ
  length : ℝ
  noiseMultiplier : ℝ
  decoherenceForce : ℝ → ℝ → ℝ
  classicalForce : ℝ → ℝ → ℝ
  deviation : ℝ → ℝ → ℝ → ℝ

def seeds : Measure ℝ := volume.restrict (Set.Icc 0 1)
def covariance (s : SpectralSource) (t : ℝ) : ℝ :=
  ∫ u, ∫ v,
    (s.decoherenceForce u t+s.classicalForce v t)*
      (s.decoherenceForce u 0+s.classicalForce v 0) ∂seeds ∂seeds
def deltaD (s : SpectralSource) (t : ℝ) : ℝ :=
  (∫ u, s.decoherenceForce u t*s.decoherenceForce u 0 ∂seeds)/s.length^2
def deltaN (s : SpectralSource) (t : ℝ) : ℝ :=
  (∫ v, s.classicalForce v t*s.classicalForce v 0 ∂seeds)/s.length^2
/-- Abel prescription for the source Fourier integral, so white/long-memory
limits are not silently discarded by Bochner's zero-for-nonintegrable default.
Admissibility below requires existence of this limit, independently of a sign. -/
def fourierRegularized (f : ℝ → ℝ) (omega eta : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I*(omega*t))*
    (Real.exp (-eta*|t|)*f t)
def fourier (f : ℝ → ℝ) (omega : ℝ) : ℂ :=
  limUnder (nhdsWithin (0:ℝ) (Set.Ioi 0)) (fourierRegularized f omega)
def FourierAdmissible (f : ℝ → ℝ) (omega : ℝ) : Prop :=
  (∀ eta : ℝ, 0 < eta → Integrable (fun t : ℝ =>
    Complex.exp (Complex.I*(omega*t))*(Real.exp (-eta*|t|)*f t))) ∧
  Filter.Tendsto (fourierRegularized f omega)
    (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (fourier f omega))
def predictedPSD (s : SpectralSource) (omega : ℝ) : ℝ :=
  (fourier (covariance s) omega).re/(s.mass^2*s.length^2*omega^4)
def saturatedPSD (s : SpectralSource) (omega : ℝ) : ℝ :=
  match s.source with
  | .original p => HybridSpectralTest.originalPSD p omega
  | .einstein p => HybridSpectralTest.einsteinPSD p omega
  | .environmental p => HybridSpectralTest.strainPSD p omega
  | .otherNoise => predictedPSD s omega

def namedDecoherencePSD (s : SpectralSource) (omega : ℝ) : ℝ :=
  match s.source with
  | .original p => p.d0/Real.pi^2*(1-p.beta)*
      (1/(3*p.length^3)-2/(15*p.length^5*omega^2)+1/(35*p.length^7*omega^4))
  | .einstein p => 8*p.d0/Real.pi^2*
      (1/(9*p.length^3)-2/(45*p.length^5*omega^2)+1/(105*p.length^7*omega^4))
  | .environmental p => HybridSpectralTest.decoherencePSD p omega
  | .otherNoise => (fourier (deltaD s) omega).re/(s.mass^2*omega^4)
def namedNoisePSD (s : SpectralSource) (omega : ℝ) : ℝ :=
  match s.source with
  | .otherNoise => (fourier (deltaN s) omega).re/(s.mass^2*omega^4)
  | _ => s.noiseMultiplier*(saturatedPSD s omega-namedDecoherencePSD s omega)

def namedPSD (s : SpectralSource) (omega : ℝ) : ℝ :=
  namedDecoherencePSD s omega+namedNoisePSD s omega

def SpectralParametersMatch (s : SpectralSource) : Prop :=
  match s.source with
  | .original p | .einstein p => s.length=p.length ∧ 1 ≤ s.noiseMultiplier
  | .environmental _ => 1 ≤ s.noiseMultiplier
  | .otherNoise => True

/-- Actual geodesic/source Eq18--20 and the selected source family equation.
The tested finite band is explicit. No field is a desired CQ sign. -/
def SpectralLaw (s : SpectralSource) : Prop :=
  0 < s.mass ∧ 0 < s.length ∧ SpectralParametersMatch s ∧
  (∀ t, (∫ u, s.decoherenceForce u t ∂seeds)=0 ∧
    (∫ v, s.classicalForce v t ∂seeds)=0) ∧
  (∀ u v t, s.mass*deriv (deriv (s.deviation u v)) t =
    s.decoherenceForce u t+s.classicalForce v t) ∧
  (∀ t, covariance s t=s.length^2*(deltaD s t+deltaN s t)) ∧
  (∀ omega ∈ Set.Icc (90:ℝ) 110,
    FourierAdmissible (covariance s) omega ∧
    FourierAdmissible (deltaD s) omega ∧
    FourierAdmissible (deltaN s) omega ∧
    predictedPSD s omega=
      ((fourier (deltaD s) omega).re+(fourier (deltaN s) omega).re)/(s.mass^2*omega^4) ∧
    (fourier (deltaD s) omega).re/(s.mass^2*omega^4)=namedDecoherencePSD s omega ∧
    (fourier (deltaN s) omega).re/(s.mass^2*omega^4)=namedNoisePSD s omega ∧
    predictedPSD s omega=namedPSD s omega ∧
    0 ≤ namedDecoherencePSD s omega ∧ 0 ≤ namedNoisePSD s omega ∧ 0 ≤ predictedPSD s omega)

structure Domain (T : FrozenCarrier.Theory) where
  matter : Option (Density Classification.Path)
  target : Option {v : Qubit → ℂ // Normalized v}
  mediator : Option (Density (Fin T.mediatorSize))
  positiveOrder : Bool

def selected {A : Type} (choice : Option A) (x : A) : Prop :=
  match choice with | none => True | some a => x=a

inductive Query (T : FrozenCarrier.Theory) where
  | native (effect : CMatrix (Classification.Path × Fin T.mediatorSize) (Classification.Path × Fin T.mediatorSize))
  | order (effect : CMatrix Wire Wire)

structure Model where
  core : FrozenCarrier.Theory
  point : FrozenCarrier.Preparation core
  domain : Domain core
  referenceMediator : Density (Fin core.mediatorSize)
  temporal : TemporalSource
  temporalWord : List (Fin core.primitiveCount)
  force : ForceSource
  spectral : SpectralSource
  access : StarSubalgebra ℂ (CMatrix (Fin core.mediatorSize) (Fin core.mediatorSize))
  pathSectorCount : ℕ
  pathSector : Classification.Path → Fin pathSectorCount
  generator : Fin core.primitiveCount → CMatrix (Qubit × Fin core.mediatorSize) (Qubit × Fin core.mediatorSize)
  gravityCode : Fin core.primitiveCount → Bool
  duration : Fin core.primitiveCount → ℝ
  contextCount : ℕ
  contexts : Fin contextCount → KrausChannel Final
  menu : List (Query core)
  capacity : ℕ

def allowedMediator (m : Model) (rho : Density (Fin m.core.mediatorSize)) : Prop :=
  selected m.domain.mediator rho ∧
  (match m.core.background with
    | .classical | .nc _ => ∀ i j, i ≠ j → rho.matrix i j=0
    | _ => True) ∧
  (m.domain.positiveOrder=true → ∀ c,
    0 < ((FrozenCarrier.orderControl m.core {m.point with mediator := rho}).matrix c c).re)

def allowed (m : Model) (p : FrozenCarrier.Preparation m.core) : Prop :=
  selected m.domain.matter p.matter ∧
  selected m.domain.target ⟨p.target,p.target_normalized⟩ ∧ allowedMediator m p.mediator

abbrev Preparation (m : Model) := {p : FrozenCarrier.Preparation m.core // allowed m p}
abbrev Object (m : Model) :=
  CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize) × CMatrix Wire Wire
abbrev State (m : Model) := Set.range (fun p : Preparation m => FrozenCarrier.jointReadout m.core p.val)
abbrev QValue := CMatrix Classification.Path Classification.Path × (Qubit → CMatrix Wire Wire) × (ℝ → ℝ)
abbrev GValue (m : Model) := FrozenCarrier.GravityValue.{0} m.core × (Qubit → ℂ) × (ℝ → ℝ) × (ℝ → ℝ)

def quantumObject (m : Model) (j : Object m) : QValue :=
  (partialTraceRight j.1,conditionalComb j.2,deltaD m.spectral)
def geometryObject (m : Model) (j : Object m) : GValue m :=
  ((match m.core.background with
    | .qft => .inr D2FinalApplication.gravityState
    | _ => .inl (fun i => (partialTraceRight (j.1.submatrix
        (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
        (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) i i).re)),
    sectorWeight j.2,m.force.potential,deltaN m.spectral)
def quantum (m : Model) (j : State m) : QValue := quantumObject m j.val
def geometry (m : Model) (j : State m) : GValue m := geometryObject m j.val

def actualState (m : Model) (p : Preparation m) : State m :=
  ⟨FrozenCarrier.jointReadout m.core p.val,p,rfl⟩
def represented (m : Model) : State m → Object m := Subtype.val

/-! P6142 replacement candidate, SOURCE ONLY. The SAME declared order factor
is classically observed in both retained representations. Within-sector native
correlations are retained. In the disjoint-source branch the native state is
unchanged. Parent maps, admissibility, source/observation/classicality tests and
model/family/horizon are unchanged. Range/action applicability is not automatic.
-/
def mediatorOrderLabel (m : Model) (g : Fin m.core.mediatorSize) : Qubit :=
  match m.core.order with
  | .shared _ e => (e g).1
  | .disjoint _ => 0

def nativeOrderPinch (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :=
  pinching (fun p : Classification.Path × Fin m.core.mediatorSize => mediatorOrderLabel m p.2) X

def dephaseObject (m : Model) (R : Object m) : Object m :=
  (nativeOrderPinch m R.1,dephase R.2)
def comparison (m : Model) (j : State m) := dephaseObject m j.val

theorem nativeOrderPinch_entry (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize))
    (a b : Classification.Path) (g h : Fin m.core.mediatorSize) :
    nativeOrderPinch m X (a,g) (b,h)=
      if mediatorOrderLabel m g=mediatorOrderLabel m h then X (a,g) (b,h) else 0 := rfl

/-- Actual TP Kraus realization; complete positivity includes every ancillary
matrix block by the accepted pinching construction. -/
theorem nativeOrderPinch_kraus (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :
    krausMap (KrausChannel.ofPinching
      (fun p : Classification.Path × Fin m.core.mediatorSize => mediatorOrderLabel m p.2)).operator X=
      nativeOrderPinch m X :=
  KrausChannel.ofPinching_formula _ X

theorem nativeOrderPinch_positive (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize))
    (hX : X.PosSemidef) : (nativeOrderPinch m X).PosSemidef :=
  Sbtq.recordPinch_posSemidef _ X hX

theorem nativeOrderPinch_trace (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :
    Matrix.trace (nativeOrderPinch m X)=Matrix.trace X := Sbtq.trace_recordPinch _ X

theorem nativeOrderPinch_idempotent (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :
    nativeOrderPinch m (nativeOrderPinch m X)=nativeOrderPinch m X := by
  ext ⟨a,g⟩ ⟨b,h⟩
  simp only [nativeOrderPinch_entry]
  split_ifs <;> rfl

/-- Literal AB marginal, on ALL complex matrices, without positivity. -/
theorem nativeOrderPinch_matter (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :
    partialTraceRight (nativeOrderPinch m X)=partialTraceRight X := by
  ext a b
  simp [partialTraceRight,nativeOrderPinch_entry]

/-- Literal native mediator DIAGONAL, also on ALL complex matrices. -/
theorem nativeOrderPinch_mediator_diagonal (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize))
    (g : Fin m.core.mediatorSize) :
    partialTraceRight ((nativeOrderPinch m X).submatrix
      (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
      (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) g g=
    partialTraceRight (X.submatrix
      (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
      (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) g g := by
  simp [partialTraceRight,Matrix.submatrix_apply,nativeOrderPinch_entry]

theorem nativeOrderPinch_disjoint (m : Model) (rho : Density Qubit)
    (h : m.core.order=.disjoint rho)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize)) :
    nativeOrderPinch m X=X := by
  ext ⟨a,g⟩ ⟨b,k⟩
  simp [nativeOrderPinch_entry,mediatorOrderLabel,h]

/-- Classical CQ native composites are fixed, regardless of the declared
shared layout. This pays the immediate P6137 null-route repair. -/
theorem nativeOrderPinch_fixed_CQ (m : Model)
    (X : CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize))
    (hX : NativeClassicalWire.CQ X) : nativeOrderPinch m X=X := by
  ext ⟨a,g⟩ ⟨b,h⟩
  rw [nativeOrderPinch_entry]
  split_ifs with he
  · rfl
  · have hgh : g≠h := fun hg => he (congrArg (mediatorOrderLabel m) hg)
    exact (hX a b g h hgh).symm

theorem dephaseObject_idempotent (m : Model) (X : Object m) :
    dephaseObject m (dephaseObject m X)=dephaseObject m X := by
  exact Prod.ext (nativeOrderPinch_idempotent m X.1) (dephase_idempotent X.2)

/-- BOTH original literal parents retained on arbitrary complex Object. -/
theorem quantumObject_dephaseObject (m : Model) (X : Object m) :
    quantumObject m (dephaseObject m X)=quantumObject m X := by
  exact Prod.ext (nativeOrderPinch_matter m X.1)
    (Prod.ext (Dynamics.TrackBFullMatrixParents.conditionalComb_dephase X.2) rfl)

theorem geometryObject_dephaseObject (m : Model) (X : Object m) :
    geometryObject m (dephaseObject m X)=geometryObject m X := by
  apply Prod.ext
  · cases hb : m.core.background <;> simp only [geometryObject,dephaseObject,hb]
    all_goals first
    | rfl
    | apply congrArg Sum.inl
      funext g
      exact congrArg Complex.re (nativeOrderPinch_mediator_diagonal m X.1 g)
  · exact Prod.ext (Dynamics.TrackBFullMatrixParents.sectorWeight_dephase X.2) rfl

theorem comparison_parent_return (m : Model) (j : State m) :
    quantumObject m (comparison m j)=quantum m j ∧
    geometryObject m (comparison m j)=geometry m j :=
  ⟨quantumObject_dephaseObject m j.val,geometryObject_dephaseObject m j.val⟩
def schedule (m : Model) (_ : State m) : List (Fin m.core.primitiveCount) × List (Fin m.core.primitiveCount) :=
  (m.core.word,m.temporalWord)

def temporalDensity (m : Model) (p : FrozenCarrier.Preparation m.core) : Density (Qubit × Classification.Path) :=
  ((FrozenCarrier.orderControl m.core p).tensor p.matter).encode m.temporal.operation m.temporal.legal
def temporalSelected (m : Model) (p : FrozenCarrier.Preparation m.core) (outcome : Qubit) : CMatrix Classification.Path Classification.Path :=
  let K := TemporalTest.orderProjector outcome ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)
  partialTraceRight ((K*(temporalDensity m p).matrix*Kᴴ).submatrix
    (Equiv.prodComm Qubit Classification.Path).symm (Equiv.prodComm Qubit Classification.Path).symm)
def bellMass (m : Model) (p : FrozenCarrier.Preparation m.core) (outcome : Qubit) : ℝ :=
  TemporalTest.mass (temporalSelected m p outcome)
def bellScore (m : Model) (p : FrozenCarrier.Preparation m.core) (outcome : Qubit) : ℝ :=
  TemporalTest.conditionalCHSH (temporalSelected m p outcome)

def sharedLayout (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) :
    (Classification.Path × Fin m.core.mediatorSize) ≃ ((Qubit × Classification.Path) × Fin rest) :=
  ((Equiv.prodCongr (Equiv.refl Classification.Path) e).trans (Equiv.prodAssoc Classification.Path Qubit (Fin rest)).symm).trans
    (Equiv.prodCongr (Equiv.prodComm Classification.Path Qubit) (Equiv.refl (Fin rest)))

def SharedWordLaw (m : Model) : Prop :=
  ∃ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
    m.core.order=.shared rest e ∧
    ProcessEmbedding.circuit m.core.alphabet m.temporalWord =
      (m.temporal.operation ⊗ₖ (1 : CMatrix (Fin rest) (Fin rest))).submatrix
        (sharedLayout m e) (sharedLayout m e)

/-- The separate source is actual data and an actual unitary experiment.
No equality of density values is used to identify disjoint physical factors. -/
def TemporalAttachmentLaw (m : Model) : Prop :=
  match m.core.order with | .shared _ _ => SharedWordLaw m | .disjoint _ => True

def GeneratorLaw (m : Model) : Prop :=
  ∀ c, (m.generator c).IsHermitian ∧ 0 ≤ m.duration c ∧
    (m.gravityCode c=true → m.core.alphabet.operation c =
      NormedSpace.exp (((-Complex.I*(m.force.coupling*m.duration c) : ℂ)) • m.generator c)) ∧
    (m.gravityCode c=false → ∃ A G,
      IsEncoding A ∧ IsEncoding G ∧ m.core.alphabet.operation c=A ⊗ₖ G)

def CompositeAccess (m : Model) (X : CMatrix (Qubit × Fin m.core.mediatorSize) (Qubit × Fin m.core.mediatorSize)) : Prop :=
  ∀ a b, X.submatrix (fun g => (a,g)) (fun g => (b,g)) ∈ m.access
def OperationalClosure (m : Model) : Prop :=
  ∀ c X, CompositeAccess m X →
    CompositeAccess m ((m.core.alphabet.operation c)ᴴ*X*m.core.alphabet.operation c)

/-- Full atomic state/effect algebra, with multiplicities retained. This is
a TEST definition; deriving its instrument/GGS return belongs to D2.ADAPTERS. -/
def AtomicFrame (m : Model) (k : ℕ)
    (P : Fin k → CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)) : Prop :=
  (∀ i, (P i).IsHermitian ∧ P i*P i=P i ∧ P i ≠ 0) ∧
  (∀ i j, i ≠ j → P i*P j=0) ∧ (∑ i, P i)=1 ∧
  (∀ X, X ∈ m.access ↔ ∃ c : Fin k → ℂ, X=∑ i, c i • P i)

def fullNativeCircuit (m : Model) :
    CMatrix (Classification.Path × Fin m.core.mediatorSize) (Classification.Path × Fin m.core.mediatorSize) :=
  ProcessEmbedding.circuit m.core.alphabet m.core.word *
    (match m.core.direct with
    | none => 1
    | some d => d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)))

/-- Native matter channel at the SAME model's mixed M input. This includes
an actual direct-AB primitive when present, exactly as FrozenCarrier.nativeOutput. -/
def nativeMatterChannel (m : Model) : CMatrix Classification.Path Classification.Path → CMatrix Classification.Path Classification.Path :=
  SectorGramComparator.nativeChannel (fullNativeCircuit m) m.point.mediator

/-- The reconstructed channel is the actual frozen native output for every
complex density input, with the SAME word, optional direct gate and mixed M. -/
theorem nativeMatterChannel_density_return (m : Model) (rho : Density Classification.Path) :
    nativeMatterChannel m rho.matrix =
      (FrozenCarrier.nativeOutput m.core {m.point with matter := rho}).marginalRight.matrix := by
  let U := ProcessEmbedding.circuit m.core.alphabet m.core.word
  change partialTraceRight
      ((U*(match m.core.direct with
        | none => (1 : CMatrix (Classification.Path × Fin m.core.mediatorSize)
          (Classification.Path × Fin m.core.mediatorSize))
        | some d => d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)))) *
       (rho.matrix ⊗ₖ m.point.mediator.matrix) *
       (U*(match m.core.direct with
        | none => (1 : CMatrix (Classification.Path × Fin m.core.mediatorSize)
          (Classification.Path × Fin m.core.mediatorSize))
        | some d => d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))))ᴴ) =
    partialTraceRight (U*(match m.core.direct with
      | none => rho.tensor m.point.mediator
      | some d => (rho.encode d.operation d.unitary).tensor m.point.mediator).matrix*Uᴴ)
  cases h : m.core.direct with
  | none =>
    change partialTraceRight ((U*1)*(rho.matrix ⊗ₖ m.point.mediator.matrix)*(U*1)ᴴ)=
      partialTraceRight (U*(rho.matrix ⊗ₖ m.point.mediator.matrix)*Uᴴ)
    simp only [Matrix.mul_one]
  | some d =>
    change partialTraceRight
        ((U*(d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)))) *
          (rho.matrix ⊗ₖ m.point.mediator.matrix) *
          (U*(d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))))ᴴ)=
      partialTraceRight (U*((d.operation*rho.matrix*d.operationᴴ) ⊗ₖ m.point.mediator.matrix)*Uᴴ)
    have htensor :
        (d.operation*rho.matrix*d.operationᴴ) ⊗ₖ m.point.mediator.matrix =
          (d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))) *
            (rho.matrix ⊗ₖ m.point.mediator.matrix) *
            (d.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rw [htensor]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

def classicality (kappa : Comparator) (m : Model) : Prop :=
  match kappa with
  | .gpt => (∃ k P, AtomicFrame m k P) ∧ OperationalClosure m
  | .alg => (∀ a b : m.access,
      (a : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))*
        (b : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))=
      (b : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))*
        (a : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))) ∧ OperationalClosure m
  | .sec => SectorGramComparator.Test m.pathSector (fullNativeCircuit m) m.point.mediator
  | .nc => ∃ D, m.core.background=.nc D ∧ FrozenCarrier.NCPrimitiveLaw m.core D
  | .qft => m.core.background=.qft

/-- The row coordinate selects the named test; it does NOT assert it passes.
B, H and semantic certificates remain the actual parent-relative definitions. -/
def rowClassicality (r : Row) (m : Model) : Prop := classicality r.comparator m

theorem rowClassicality_sec (r : Row) (m : Model) (h : r.comparator=.sec) :
    rowClassicality r m ↔
      SectorGramComparator.Test m.pathSector (fullNativeCircuit m) m.point.mediator := by
  simp only [rowClassicality,h,classicality]

theorem sector_test_of_actual_channel (m : Model) (G : CMatrix Classification.Path Classification.Path)
    (hchannel : ∀ R : CMatrix Classification.Path Classification.Path,
      nativeMatterChannel m R=ControlledSchur.schur G R)
    (hsector : SectorNative.SectorDiagonal m.pathSector G) :
    classicality .sec m :=
  SectorGramComparator.test_of_actual_channel m.pathSector (fullNativeCircuit m)
    m.point.mediator G hchannel hsector

/-- The named gravity spectrum and E0/native generators use the SAME Newton
coupling and source length/mass. A separate, freely chosen spectrum cannot be
silently substituted for the tested gravitational source. -/
def HybridCouplingLaw (m : Model) : Prop :=
  m.spectral.mass=m.force.massA ∧ m.spectral.length=m.force.separation ∧
  (match m.spectral.source with
  | .original p | .einstein p => m.force.coupling=1/p.mp^2
  | .environmental p => m.force.coupling=1/p.mp^2
  | .otherNoise => True)

def temporalKnown (r : Row) : Prop := r.order ≠ .unknown
def hybridKnown (r : Row) : Prop := r.hybrid ≠ .unknown
def SourceHypotheses (r : Row) (m : Model) : Prop :=
  FrozenCarrier.structuralHypotheses r ⟨m.core,m.point⟩ ∧ NewtonSourceLaw m.force ∧ GeneratorLaw m ∧
  (temporalKnown r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧
    Classification.SeparableMatrix m.point.matter.matrix) ∧
  (hybridKnown r → SpectralLaw m.spectral ∧ HybridCouplingLaw m)

def admitted (_ : Row) (m : Model) : Prop :=
  FrozenCarrier.retainedModelClass ⟨m.core,m.point⟩ ∧ allowed m m.point ∧
    OperationalClosure m ∧ (∀ q ∈ m.menu, match q with
      | .native E => E.PosSemidef ∧ (1-E).PosSemidef
      | .order E => E.PosSemidef ∧ (1-E).PosSemidef)

def forceSignal (m : Model) : ℝ := |deriv m.force.potential m.force.separation|/m.force.forceUnit
def entanglementSignal (m : Model) : ℝ :=
  negativity (Classification.partialTranspose (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)

def thresholdCompatible (o : Tri) (x threshold error : ℝ) : Prop :=
  match o with | .pos => threshold+error < x | .neg => x+error ≤ threshold | .unknown => True
def temporalCompatible (o : Tri) (m : Model) : Prop :=
  match o with
  | .pos => ∃ z, TemporalTest.branchSensitivity ≤ bellMass m m.point z ∧
      2+TemporalTest.scoreError < |bellScore m m.point z|
  | .neg => (∃ z, TemporalTest.branchSensitivity ≤ bellMass m m.point z) ∧
      ∀ z, TemporalTest.branchSensitivity ≤ bellMass m m.point z →
        |bellScore m m.point z|+TemporalTest.scoreError ≤ 2
  | .unknown => True

def ObsCompatible (m : Model) (r : Row) : Prop :=
  thresholdCompatible r.med (forceSignal m) (1/40) (1/1000) ∧
  thresholdCompatible r.gie (entanglementSignal m) (1/100) (1/1000) ∧
  temporalCompatible r.order m ∧
  thresholdCompatible r.hybrid (predictedPSD m.spectral HybridSpectralTest.testedFrequency)
    HybridSpectralTest.psdThreshold (HybridSpectralTest.relativeMargin*HybridSpectralTest.psdThreshold)

def hypotheses (r : Row) (m : Model) : Prop := SourceHypotheses r m
def baseCompatible (r : Row) (m : Model) : Prop := admitted r m ∧ hypotheses r m ∧ ObsCompatible m r

def queryValue (m : Model) (q : Query m.core) (j : State m) : ℝ :=
  match q with
  | .native E => (Matrix.trace (E*j.val.1)).re
  | .order E => (Matrix.trace (E*j.val.2)).re/4

structure Assay (m : Model) where
  entries : List (Fin m.menu.length × ℝ)

def assayValue (m : Model) (a : Assay m) (j : State m) : ℝ :=
  (a.entries.map (fun p => p.2*queryValue m (m.menu.get p.1) j)).sum
def queryCost (m : Model) (q : Query m.core) : ℕ :=
  match q with
  | .native _ => 2+m.core.word.length+(if m.core.direct.isSome then 1 else 0)
  | .order _ => 2+m.temporalWord.length
def assayCost (m : Model) (a : Assay m) : ℕ :=
  1+(a.entries.map (fun p => queryCost m (m.menu.get p.1))).sum

abbrev QuantumSeed (m : Model) :=
  {rho : Density Classification.Path // selected m.domain.matter rho} ×
    {v : {w : Qubit → ℂ // Normalized w} // selected m.domain.target v}
abbrev GeometrySeed (m : Model) := {rho : Density (Fin m.core.mediatorSize) // allowedMediator m rho}

def seedPreparation (m : Model) (a : QuantumSeed m) (b : GeometrySeed m) : Preparation m :=
  ⟨⟨a.1.val,b.val,a.2.val.val,a.2.val.property⟩,a.1.property,a.2.property,b.property⟩
def sourcePlan (m : Model) : SourcePlan (State m) QValue (GValue m) (QuantumSeed m) (GeometrySeed m) Unit where
  prepare a b _ := actualState m (seedPreparation m a b)
  readA a :=
    let p : FrozenCarrier.Preparation m.core := ⟨a.1.val,m.referenceMediator,a.2.val.val,a.2.val.property⟩
    ((FrozenCarrier.quantumParent m.core p).1,(FrozenCarrier.quantumParent m.core p).2,deltaD m.spectral)
  readB b :=
    let p := {FrozenCarrier.referencePreparation m.core with mediator := b.val}
    ((FrozenCarrier.geometryParent.{0} m.core p).1,(FrozenCarrier.geometryParent.{0} m.core p).2,m.force.potential,deltaN m.spectral)

abbrev QuantumQuestion :=
  (CMatrix Classification.Path Classification.Path) ⊕ (Qubit × CMatrix Wire Wire) ⊕ ℝ
abbrev GeometryQuestion (m : Model) :=
  ((Fin m.core.mediatorSize) ⊕ FiniteGPTMediation.ClassicalEffect PUnit.{1}) ⊕ Qubit ⊕ ℝ ⊕ ℝ
abbrev Claim (m : Model) := QuantumQuestion ⊕ GeometryQuestion m
abbrev Package (m : Model) :=
  PackageData (State m) (Object m) QValue (GValue m) Unit QuantumQuestion (GeometryQuestion m)
    (Claim m) (QValue → ℝ) (GValue m → ℝ) (State m → ℝ) Unit

def formedA (m : Model) : Set (State m) := {j | ∃ p : Preparation m,
  p.val.mediator=m.referenceMediator ∧ actualState m p=j}
def formedB (m : Model) : Set (State m) := {j | ∃ p : Preparation m,
  p.val.matter=(FrozenCarrier.referencePreparation m.core).matter ∧
  p.val.target=(FrozenCarrier.referencePreparation m.core).target ∧
  (∀ i k, i≠k → p.val.mediator.matrix i k=0) ∧ actualState m p=j}

def quantumAnswer (q : QuantumQuestion) (v : QValue) : ℝ :=
  match q with
  | .inl E => (Matrix.trace (E*v.1)).re
  | .inr (.inl (c,E)) => (Matrix.trace (E*v.2.1 c)).re/4
  | .inr (.inr t) => v.2.2 t

def geometryAnswer (m : Model) (q : GeometryQuestion m) (v : GValue m) : ℝ :=
  match q with
  | .inl (.inl i) => match v.1 with | .inl p => p i | .inr _ => 0
  | .inl (.inr e) => match v.1 with
      | .inl _ => 0
      | .inr p => FiniteGPTMediation.effectEvaluation e p
  | .inr (.inl c) => (v.2.1 c).re
  | .inr (.inr (.inl t)) => v.2.2.1 t
  | .inr (.inr (.inr t)) => v.2.2.2 t

def claimAnswer (m : Model) (k : Claim m) (j : State m) : ℝ :=
  match k with
  | .inl q => quantumAnswer q (quantum m j)
  | .inr q => geometryAnswer m q (geometry m j)

/-- Freeze every F51 semantic field, including claims/status translations and
routes. The existential package cannot choose unrelated status predicates. -/
def Matching (m : Model) (d : Package m) : Prop :=
  d.laws.interpretA=id ∧ d.laws.interpretB=id ∧
  d.laws.observeA=quantum m ∧ d.laws.observeB=geometry m ∧
  d.laws.qU=represented m ∧ d.laws.πA=quantumObject m ∧ d.laws.πB=geometryObject m ∧
  d.laws.routeUA=dephaseObject m ∧ d.laws.routeUB=dephaseObject m ∧
  d.laws.routeA=id ∧ d.laws.routeB=id ∧
  d.laws.claimA=Sum.inl ∧ d.laws.claimB=Sum.inr ∧
  d.laws.statusA=quantumAnswer ∧ d.laws.statusB=geometryAnswer m ∧
  d.laws.statusU=claimAnswer m ∧
  d.laws.translateA=(fun f => f ∘ quantum m) ∧
  d.laws.translateB=(fun f => f ∘ geometry m) ∧
  d.formedA=formedA m ∧ d.formedB=formedB m ∧ d.formedR=Set.univ ∧
  d.laws.parentFormed=((∀ j ∈ formedA m, d.EA j=j) ∧
    (∀ j ∈ formedB m, d.EB j=j)) ∧
  d.laws.rolePreserved=(Function.Injective (Sum.inl : QuantumQuestion → Claim m) ∧
    Function.Injective (Sum.inr : GeometryQuestion m → Claim m) ∧
    (∀ a b, (Sum.inl a : Claim m) ≠ Sum.inr b)) ∧
  d.laws.residualPasses=(fun _ : Unit => ∀ j,
    quantumObject m (dephaseObject m j.val)=quantum m j ∧
    geometryObject m (dephaseObject m j.val)=geometry m j) ∧
  d.routeWordA=[()] ∧ d.routeWordB=[()] ∧
  (∀ j, d.L (d.action () j)=dephaseObject m (d.L j))

def BaseLawful (m : Model) (d : Package m) : Prop :=
  Matching m d ∧ d.Sections ∧ d.Formed ∧ d.laws.Exact ∧ d.ProtocolRoutes ∧ d.Declared ∧
    (∀ j, quantum m (d.ER j)=quantum m j ∧ geometry m (d.ER j)=geometry m j)

def futureObject (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (j : State m) : Object m :=
  (ProcessEmbedding.circuit m.core.alphabet u*j.val.1*(ProcessEmbedding.circuit m.core.alphabet u)ᴴ,
    Continuation.run j.val.2 (v.map m.contexts))
def futureQuantum (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (j : State m) : QValue :=
  (partialTraceRight (futureObject m u v j).1,conditionalComb (futureObject m u v j).2,deltaD m.spectral)
def futureGeometry (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (j : State m) : GValue m :=
  ((match m.core.background with
    | .qft => .inr D2FinalApplication.gravityState
    | _ => .inl (fun i => (partialTraceRight ((futureObject m u v j).1.submatrix
        (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
        (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) i i).re)),
    sectorWeight (futureObject m u v j).2,m.force.potential,deltaN m.spectral)

def DynamicsThroughQ (m : Model) : Prop :=
  ∀ u v, ∃ f : Set.range (quantum m) → QValue × GValue m,
    ∀ j, f ⟨quantum m j,j,rfl⟩=(futureQuantum m u v j,futureGeometry m u v j)
def DynamicsThroughG (m : Model) : Prop :=
  ∀ u v, ∃ f : Set.range (geometry m) → QValue × GValue m,
    ∀ j, f ⟨geometry m j,j,rfl⟩=(futureQuantum m u v j,futureGeometry m u v j)

/-- Full recognition/preparation return is an equation about the actual source
and actual Born menu; it is not Hilbert representability or a declaration tag. -/
def RecognizesQuantum (m : Model) : Prop :=
  ∃ decode : (Fin m.menu.length → ℝ) → QValue,
    ∀ j, decode (fun i => queryValue m (m.menu.get i) j)=quantum m j
def RecognizesGeometry (m : Model) : Prop :=
  ∃ decode : (Fin m.menu.length → ℝ) → GValue m,
    ∀ j, decode (fun i => queryValue m (m.menu.get i) j)=geometry m j
def PreparationReturn (m : Model) : Prop :=
  Function.Surjective (fun p : Preparation m => actualState m p)

abbrev StrictData (m : Model) :=
  StrictPackageData (State m) (Object m) QValue (GValue m) Unit
    (List (Fin m.core.primitiveCount) × List (Fin m.core.primitiveCount)) ℝ
    (Object m) (QuantumSeed m) (GeometrySeed m) Unit
    QuantumQuestion (GeometryQuestion m) (Claim m) (QValue → ℝ) (GValue m → ℝ) (State m → ℝ) Unit

def JoinPredicate (m : Model) : Prop :=
  SharedWordLaw m ∧ ∃ (a : Assay m) (d : StrictData m),
    Matching m d.package ∧ d.namedRefinement=comparison m ∧ d.schedule=schedule m ∧
    (∀ s, d.program s=[]) ∧ d.probe=assayValue m a ∧ d.sources=sourcePlan m ∧
    d.preparationCost=1 ∧ d.readoutCost=assayCost m a-1 ∧
    (∀ s, d.paid s=assayCost m a ∧ d.allowance s=m.capacity) ∧
    d.costUnit="adopted apparatus invocations" ∧
    (∃ debit : Fin (assayCost m a) ↪ Fin m.capacity, True) ∧
    RecognizesQuantum m ∧ RecognizesGeometry m ∧ PreparationReturn m ∧ d.Certificate

def ShadowQPredicate (m : Model) : Prop :=
  FactorsOnImage (quantum m) (geometry m) ∧
    (∃ d : Package m, BaseLawful m d) ∧ DynamicsThroughQ m ∧
    RecognizesQuantum m ∧ RecognizesGeometry m ∧ PreparationReturn m
def ShadowGPredicate (m : Model) : Prop :=
  FactorsOnImage (geometry m) (quantum m) ∧
    (∃ d : Package m, BaseLawful m d) ∧ DynamicsThroughG m ∧
    RecognizesQuantum m ∧ RecognizesGeometry m ∧ PreparationReturn m

def NonlocalGenerator (m : Model) (c : Fin m.core.primitiveCount) : Prop :=
  ¬ ∃ A G, m.generator c=A ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)) +
    (1 : CMatrix Qubit Qubit) ⊗ₖ G
def MediatedDesign (m : Model) : Prop :=
  m.core.direct=none ∧
  (∃ a, m.core.alphabet.lab a=.a ∧ m.gravityCode a=true ∧ NonlocalGenerator m a) ∧
  (∃ b, m.core.alphabet.lab b=.b ∧ m.gravityCode b=true ∧ NonlocalGenerator m b)
def modelSize (m : Model) : ℕ :=
  m.core.mediatorSize+m.core.primitiveCount+m.core.word.length+m.temporalWord.length+m.contextCount+m.menu.length
def horizon : ℕ := 32768
def refinementFamily : RefinementFamily Model where
  admitted := {m | MediatedDesign m}
  size := modelSize
  horizon := horizon

def LawfulCompatible (r : Row) (m : Model) : Prop :=
  baseCompatible r m ∧ ∃ d : Package m, BaseLawful m d
def ForeclosurePredicate (r : Row) : Prop :=
  refinementFamily.NoLawfulRefinement (LawfulCompatible r) ∧
  (∀ m, refinementFamily.Within m → ¬ LawfulCompatible r m)

def certificate (r : Row) (ell : Label) (m : Model) : Prop :=
  match ell with
  | .join => JoinPredicate m
  | .shadowQ => ShadowQPredicate m
  | .shadowG => ShadowGPredicate m
  | .foreclosure => ForeclosurePredicate r


def NullDescription (m : Model) : Prop :=
  m.force.coupling=0 ∧
  (∃ A B G, IsEncoding A ∧ IsEncoding B ∧ IsEncoding G ∧
    fullNativeCircuit m=(A ⊗ₖ B) ⊗ₖ G) ∧
  (∃ C A B, IsEncoding C ∧ IsEncoding A ∧ IsEncoding B ∧
    m.temporal.operation=C ⊗ₖ (A ⊗ₖ B))

def relevantOrder (r : Row) : Prop := r.gie=.pos ∧ r.mechanism=.seqAGBG
def relevantHybrid (r : Row) : Prop := r.gie=.neg ∧ r.order=.neg
def MissingRelevant (r : Row) : Prop :=
  r.med=.unknown ∨ r.gie=.unknown ∨
    (relevantOrder r ∧ r.order=.unknown) ∨ (relevantHybrid r ∧ r.hybrid=.unknown)
def GuardLaw (r : Row) (m : Model) : Prop :=
  (∃ d, HasDerivAt m.force.potential d m.force.separation) ∧
  (relevantOrder r → ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m) ∧
  (relevantHybrid r → SpectralLaw m.spectral ∧ HybridCouplingLaw m) ∧
  (∃ c, refinementFamily.Within c)
def Unchecked (r : Row) : Prop :=
  r.mechanism=.unresolved ∨ ∃ m, baseCompatible r m ∧ ¬ GuardLaw r m

/-- THE concrete populated semantics value. No input is a semantic predicate,
label assignment, desired report or certificate. Every field above is fixed
from raw operators/source equations and original parent-relative definitions. -/
def semantics : Semantics Row Model where
  admitted := admitted
  hypotheses := hypotheses
  obsCompatible := ObsCompatible
  certificate := certificate
  requiresInteracting _ := True
  nullDescription _ := NullDescription
  missingRelevant := MissingRelevant
  uncheckedGuard := Unchecked

def B (r : Row) : Set Model := {m | semantics.Compatible r m}
def V (r : Row) : Set Label := {ell | semantics.Supported r ell}

theorem compatible_return (r : Row) (m : Model) :
    m ∈ B r ↔ admitted r m ∧ SourceHypotheses r m ∧ ObsCompatible m r := Iff.rfl
theorem existential_return (r : Row) (ell : Label) :
    ell ∈ V r ↔ ∃ m, m ∈ B r ∧ certificate r ell m := Iff.rfl

theorem admitted_carrier_nonempty (r : Row) (m : Model) (h : admitted r m) :
    Nonempty (State m) := ⟨actualState m ⟨m.point,h.2.1⟩⟩

theorem join_has_same_system (r : Row) (m : Model) (h : certificate r .join m) :
    SharedWordLaw m := h.1
theorem shadowQ_has_actual_factor (r : Row) (m : Model) (h : certificate r .shadowQ m) :
    FactorsOnImage (quantum m) (geometry m) := h.1
theorem shadowG_has_actual_factor (r : Row) (m : Model) (h : certificate r .shadowG m) :
    FactorsOnImage (geometry m) (quantum m) := h.1
theorem foreclosure_has_full_family (r : Row) (m : Model) (h : certificate r .foreclosure m) :
    ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r c := h.2

end SixBirdsQGGR.Verdict.ConcreteSemantics

end

/-! P6142 audit requests only; ROOT owns actual compilation and axioms. -/
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_entry
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_kraus
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_positive
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_trace
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_idempotent
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_matter
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_mediator_diagonal
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_disjoint
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeOrderPinch_fixed_CQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.dephaseObject_idempotent
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.quantumObject_dephaseObject
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.geometryObject_dephaseObject
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.comparison_parent_return

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.nativeMatterChannel_density_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.rowClassicality_sec
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.sector_test_of_actual_channel
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.compatible_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.existential_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.admitted_carrier_nonempty
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.join_has_same_system
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.shadowQ_has_actual_factor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.shadowG_has_actual_factor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.foreclosure_has_full_family
