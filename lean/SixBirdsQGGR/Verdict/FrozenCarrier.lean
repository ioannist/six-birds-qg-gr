import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.D2FinalApplication
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Operational.Represent
import SixBirdsQGGR.Verdict.Report

/-! Concrete retained finite-M/QFT/NC native carrier and original L3 register.
SOURCE ONLY. This is a construction of literal raw model/readout choices,
not the completed original V.SEMANTICS predicate instance. The remaining
original observation/hypothesis/label rules are explicitly not assumed fields.
All source theories, including direct/null and disjoint-system alternatives,
remain data before any row, outcome or physical label is evaluated.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.FrozenCarrier
open Process Mediation

/-- Actual attachment choices, rather than a Boolean claiming same-system.
The shared branch specifies a literal subsystem equivalence. The disjoint
branch keeps an independent order-control density as an explicit alternative. -/
inductive OrderAttachment (n : ℕ) where
  | shared (rest : ℕ) (layout : Fin n ≃ Qubit × Fin rest)
  | disjoint (control : Density Qubit)

/-- Source-specific interpretation is frozen independently of the comparator
coordinate. κ_QFT tests the gravity subtheory, never the full field mediator. -/
inductive Background (n : ℕ) where
  | quantum
  | classical
  | nc (source : NewtonCartanSourceDictionary.SourceTable (Fin n))
  | qft

structure DirectPrimitive where
  operation : CMatrix Classification.Path Classification.Path
  unitary : IsEncoding operation

/-- Only independent raw circuit primitives and source/layout choices occur
here. No output, semantic label, target certificate, H_r or observation predicate
is supplied as an assumed field. Every finite native dimension is retained. -/
structure Theory where
  mediatorSize : ℕ
  mediator_positive : 0 < mediatorSize
  primitiveCount : ℕ
  alphabet : ProcessEmbedding.NativeAlphabet (Fin primitiveCount) (Fin mediatorSize)
  word : List (Fin primitiveCount)
  direct : Option DirectPrimitive
  order : OrderAttachment mediatorSize
  background : Background mediatorSize

/-- Fixed independently varied input data. AB is not restricted to a single
grid or product pure input; the maintained initial separability/product-M law
can be stated in the future row hypothesis without changing this carrier. -/
structure Preparation (T : Theory) where
  matter : Density Classification.Path
  mediator : Density (Fin T.mediatorSize)
  target : Qubit → ℂ
  target_normalized : Normalized target

def initial (T : Theory) (p : Preparation T) : Density (Classification.Path × Fin T.mediatorSize) :=
  p.matter.tensor p.mediator

def directInput (T : Theory) (p : Preparation T) : Density (Classification.Path × Fin T.mediatorSize) :=
  match T.direct with
  | none => initial T p
  | some d => (p.matter.encode d.operation d.unitary).tensor p.mediator

def nativeOutput (T : Theory) (p : Preparation T) : Density (Classification.Path × Fin T.mediatorSize) :=
  ProcessEmbedding.nativeState T.alphabet T.word (directInput T p)

/-- The order source is constructed from the SAME mediator density in the
shared-layout branch. No second source is silently identified with it. -/
def orderControl (T : Theory) (p : Preparation T) : Density Qubit :=
  match T.order with
  | .shared _ e => (p.mediator.reindex e).marginalRight
  | .disjoint ρ => ρ

def orderProcess (T : Theory) (p : Preparation T) : CMatrix Wire Wire :=
  switch p.target (orderControl T p).matrix

def mediatorOutput (T : Theory) (p : Preparation T) : Density (Fin T.mediatorSize) :=
  ((nativeOutput T p).reindex (Equiv.prodComm Classification.Path (Fin T.mediatorSize))).marginalRight

/-- Actual AB parent and original unweighted conditional-comb parent, not the
full joint native/occupation object substituted for a quantum parent. -/
def quantumParent (T : Theory) (p : Preparation T) :
    CMatrix Classification.Path Classification.Path × (Qubit → CMatrix Wire Wire) :=
  ((nativeOutput T p).marginalRight.matrix, conditionalComb (orderProcess T p))

abbrev GravityValue (T : Theory) :=
  (Fin T.mediatorSize → ℝ) ⊕ FiniteGPTMediation.ClassicalState PUnit

/-- Literal gravity-parent choice. The QFT branch returns the WHOLE accepted
singleton gravitational subtheory; its quantum field remains in nativeOutput
and the accepted full occupation realization, not in a classical-M assertion. -/
def gravityParent (T : Theory) (p : Preparation T) : GravityValue T :=
  match T.background with
  | .qft => Sum.inr D2FinalApplication.gravityState
  | _ => Sum.inl (fun i => ((mediatorOutput T p).matrix i i).re)

/-- The original order sector weights accompany the declared gravity parent.
The two components are retained separately instead of equating gravity/M. -/
def geometryParent (T : Theory) (p : Preparation T) :
    GravityValue T × (Qubit → ℂ) :=
  (gravityParent T p, sectorWeight (orderProcess T p))

def jointReadout (T : Theory) (p : Preparation T) :
    CMatrix (Classification.Path × Fin T.mediatorSize) (Classification.Path × Fin T.mediatorSize) × CMatrix Wire Wire :=
  ((nativeOutput T p).matrix, orderProcess T p)

/-- Scientific states identify raw preparations with the same retained
objects. Global target-ket phase and source descriptions are not additional
physical distinctions or silently substituted parent readouts. -/
abbrev Carrier (T : Theory) := Set.range (jointReadout T)

def quantumOnCarrier (T : Theory) (s : Carrier T) :
    CMatrix Classification.Path Classification.Path × (Qubit → CMatrix Wire Wire) :=
  (partialTraceRight s.val.1, conditionalComb s.val.2)

def gravityOnCarrier (T : Theory) (s : Carrier T) : GravityValue T :=
  match T.background with
  | .qft => Sum.inr D2FinalApplication.gravityState
  | _ => Sum.inl (fun i =>
      (partialTraceRight (s.val.1.submatrix
        (Equiv.prodComm Classification.Path (Fin T.mediatorSize)).symm
        (Equiv.prodComm Classification.Path (Fin T.mediatorSize)).symm) i i).re)

def geometryOnCarrier (T : Theory) (s : Carrier T) : GravityValue T × (Qubit → ℂ) :=
  (gravityOnCarrier T s, sectorWeight s.val.2)

def actualState (T : Theory) (p : Preparation T) : Carrier T :=
  ⟨jointReadout T p,p,rfl⟩

theorem reached_quantum_return (T : Theory) (p : Preparation T) :
    quantumOnCarrier T (actualState T p)=quantumParent T p := rfl

theorem reached_geometry_return (T : Theory) (p : Preparation T) :
    geometryOnCarrier T (actualState T p)=geometryParent T p := by
  cases h : T.background <;> rfl

/-- Every declared theory has actual normalized source states, before labels
or a row are considered. This is not an empty/two-name model universe. -/
def referencePreparation (T : Theory) : Preparation T where
  matter := Density.basis (0,0)
  mediator := Density.basis ⟨0,T.mediator_positive⟩
  target := Parents.basisTarget 0
  target_normalized := Parents.basisTarget_normalized 0

theorem actual_carrier_nonempty (T : Theory) : Nonempty (Carrier T) :=
  ⟨actualState T (referencePreparation T)⟩

/-- Literal source operation matching, fixed without any desired row/label.
It retains the complete source alphabet through an actual finite equivalence. -/
def NCPrimitiveLaw (T : Theory)
    (D : NewtonCartanSourceDictionary.SourceTable (Fin T.mediatorSize)) : Prop :=
  NewtonCartanSourceDictionary.Regular D ∧ T.direct=none ∧
    ∃ e : Fin T.primitiveCount ≃ Qubit,
      (∀ c, T.alphabet.lab c = (NewtonCartanSourceDictionary.alphabet D).lab (e c)) ∧
      (∀ c, T.alphabet.operation c = (NewtonCartanSourceDictionary.alphabet D).operation (e c))

/-- Actual positive CQ-support preservation for each primitive on the full
declared classical composite; a diagonal selected state alone does not pay it. -/
def ClassicalPrimitiveLaw (T : Theory) : Prop :=
  T.direct=none ∧ ∀ c (X : CMatrix (Classification.Path × Fin T.mediatorSize) (Classification.Path × Fin T.mediatorSize)),
    X.PosSemidef → NativeClassicalWire.CQ X →
      NativeClassicalWire.CQ
        (ProcessEmbedding.globalOperation T.alphabet c * X *
          (ProcessEmbedding.globalOperation T.alphabet c)ᴴ)

abbrev Model := Σ T : Theory, Preparation T

/-- Concrete retained native model class, fixed before rows. No label is read.
The choice is a finite-Hilbert/CQ/NC/full-field completion, and does not silently
claim to include arbitrary non-Hilbert/nonstandard-composite GPT models. -/
def retainedModelClass (m : Model) : Prop :=
  match m.1.background with
  | .classical => ClassicalPrimitiveLaw m.1 ∧
      NativeClassicalWire.CQ (initial m.1 m.2).matrix
  | .nc D => NCPrimitiveLaw m.1 D ∧
      NativeClassicalWire.CQ (initial m.1 m.2).matrix
  | .quantum | .qft => True

/-- An independent mechanism predicate. A coupling scalar has no role in it.
Unresolved mechanism admits both actual alternatives without declaring either. -/
def mechanismCompatible (a : Mechanism) (T : Theory) : Prop :=
  match a with
  | .seqAGBG => T.direct=none
  | .direct => ∃ d, T.direct=some d
  | .unresolved => True

/-- The original maintained separable-AB/product-M premise is stated exactly
when the sequential-mediated branch is asserted. Native product-M preparation
is already the concrete initial constructor, not a desired-output field. -/
def structuralHypotheses (r : Row) (m : Model) : Prop :=
  mechanismCompatible r.mechanism m.1 ∧
    (r.mechanism = .seqAGBG → Classification.SeparableMatrix m.2.matter.matrix)

/-- Exact coupling-block commutation condition, retaining every local matrix
entry. This does not supply the full algebraic state/effect/CP-instrument
dictionary; that separate original D2 adapter remains with its owner. -/
def algebraicCouplingCondition (T : Theory) : Prop :=
  ∀ (c d : Fin T.primitiveCount) (a b i j : Qubit),
    (T.alphabet.operation c).submatrix (fun g => (a,g)) (fun g => (b,g)) *
      (T.alphabet.operation d).submatrix (fun g => (i,g)) (fun g => (j,g)) =
    (T.alphabet.operation d).submatrix (fun g => (i,g)) (fun g => (j,g)) *
      (T.alphabet.operation c).submatrix (fun g => (a,g)) (fun g => (b,g))

theorem quantum_parent_return (T : Theory) (p : Preparation T) :
    (quantumParent T p).1 = partialTraceRight (jointReadout T p).1 ∧
    (quantumParent T p).2 = conditionalComb (jointReadout T p).2 :=
  ⟨rfl,rfl⟩

theorem actual_order_validity (T : Theory) (p : Preparation T) :
    ProjectorValid (orderProcess T p) :=
  switch_projector_valid p.target p.target_normalized (orderControl T p)

theorem shared_order_source (T : Theory) (p : Preparation T) (rest : ℕ)
    (e : Fin T.mediatorSize ≃ Qubit × Fin rest) (h : T.order = .shared rest e) :
    (orderControl T p).matrix = partialTraceRight (p.mediator.reindex e).matrix := by
  simp only [orderControl, h]
  rfl

theorem disjoint_order_source (T : Theory) (p : Preparation T) (ρ : Density Qubit)
    (h : T.order = .disjoint ρ) : orderControl T p=ρ := by
  simp only [orderControl,h]

theorem geometry_order_weights (T : Theory) (p : Preparation T) (c : Qubit) :
    (geometryParent T p).2 c = (orderControl T p).matrix c c :=
  sectorWeight_switch p.target p.target_normalized (orderControl T p).matrix c

theorem qft_gravity_is_separate (T : Theory) (p : Preparation T)
    (h : T.background = .qft) : gravityParent T p = .inr D2FinalApplication.gravityState := by
  simp only [gravityParent,h]

/-- Exact physical return of the finite native AB parent on the accepted full
occupation construction, for every native theory/preparation above. This does
not identify the disjoint order experiment with the mediator. -/
theorem qft_quantum_parent_return (T : Theory) (p : Preparation T) :
    D2FinalApplication.quantumProjection (M := Fin T.mediatorSize)
      (D2FinalApplication.physicalState T.alphabet T.word (directInput T p)) =
        (quantumParent T p).1 :=
  D2FinalApplication.actual_quantum_parent T.alphabet T.word (directInput T p)

end SixBirdsQGGR.Verdict.FrozenCarrier

end

#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.reached_quantum_return
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.reached_geometry_return
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.actual_carrier_nonempty
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.quantum_parent_return
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.actual_order_validity
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.shared_order_source
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.disjoint_order_source
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.geometry_order_weights
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.qft_gravity_is_separate
#print axioms SixBirdsQGGR.Verdict.FrozenCarrier.qft_quantum_parent_return
