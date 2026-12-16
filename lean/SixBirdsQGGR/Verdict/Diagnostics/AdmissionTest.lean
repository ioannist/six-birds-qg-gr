import SixBirdsQGGR.Verdict.Positive.Settlement

/- Read-only review tests against the original compatibility predicates.
   Run separately from the project modules. No production theorem imports this file. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
open scoped Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.AdmissionTest
open Mediation ConcreteSemantics

/-- An uncoupled direct slot is used by the actual JOIN constructor on every
direct row. At the same four signs and comparator the sequential row lacks
the foreclosure label, even though attaching this slot has no effect on AB. -/
theorem actual_direct_slot (r : Row) (hd : r.mechanism = .direct) :
    (Instances.joinWitness r).val.core.direct = some Adequacy.idDirect ∧
    (Instances.joinWitness r).val ∈ B r ∧ JoinPredicate (Instances.joinWitness r).val ∧
    ForeclosurePredicate r ∧ ¬ ForeclosurePredicate {r with mechanism := .seqAGBG} := by
  refine ⟨?_,(Instances.joinWitness r).property.1,(Instances.joinWitness r).property.2,
    (Instances.foreclosure_iff_direct r).mpr hd,?_⟩
  · unfold Instances.joinWitness
    dsimp only
    rw [dif_pos hd]
    split <;> split <;> rfl
  · rw [Instances.foreclosure_iff_direct]
    exact fun h => Mechanism.noConfusion h

theorem slot_effect (T : FrozenCarrier.Theory) (h : T.direct = some Adequacy.idDirect)
    (p : FrozenCarrier.Preparation T) :
    (FrozenCarrier.nativeOutput T p).matrix =
    (ProcessEmbedding.nativeState T.alphabet T.word (FrozenCarrier.initial T p)).matrix := by
  have he : p.matter.encode Adequacy.idDirect.operation Adequacy.idDirect.unitary = p.matter := by
    cases p.matter with
    | mk x hx ht =>
      simp only [Density.encode, Adequacy.idDirect, Matrix.one_mul, Matrix.conjTranspose_one,
        Matrix.mul_one]
  unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
  rw [h]
  simp only [he]
  rfl

/-- Keep the source, force, spectrum, alphabet and generator laws of a
compatible model. Use its *output* as the new preparation, on a quantum
background with unrestricted preparations. Take the empty native word and
the identity direct slot. No order measurement is requested in this test. -/
def already (m : Model) : Model where
  core := { m.core with word := [], direct := some Adequacy.idDirect, background := .quantum }
  point := ⟨(FrozenCarrier.nativeOutput m.core m.point).marginalRight,
            m.point.mediator, m.point.target, m.point.target_normalized⟩
  domain := ⟨none,none,none,false⟩
  referenceMediator := m.referenceMediator
  temporal := m.temporal
  temporalWord := m.temporalWord
  force := m.force
  spectral := m.spectral
  access := m.access
  pathSectorCount := m.pathSectorCount
  pathSector := m.pathSector
  generator := m.generator
  gravityCode := m.gravityCode
  duration := m.duration
  contextCount := m.contextCount
  contexts := m.contexts
  menu := []
  capacity := m.capacity

theorem unchanged (m : Model) :
    (FrozenCarrier.nativeOutput (already m).core (already m).point).marginalRight.matrix =
    (already m).point.matter.matrix := by
  let T := (already m).core
  let p := (already m).point
  change partialTraceRight (FrozenCarrier.nativeOutput T p).matrix = p.matter.matrix
  rw [slot_effect T rfl p]
  change partialTraceRight (ProcessEmbedding.nativeState T.alphabet [] (FrozenCarrier.initial T p)).matrix = _
  rw [ProcessEmbedding.nativeState_nil]
  ext i j
  change (∑ k : Fin T.mediatorSize, p.matter.matrix i j * p.mediator.matrix k k) = p.matter.matrix i j
  rw [← Finset.mul_sum, show ∑ k, p.mediator.matrix k k = 1 from p.mediator.trace_one, mul_one]

/-- At every sign combination in this slice, the implemented predicate
admits a positive output with identical input, with no native operation.
Membership is all that the counterexample claims. -/
theorem unchanged_positive (r : Row) (hm : r.mechanism ≠ .seqAGBG)
    (ht : r.order = .unknown) (hg : r.gie = .pos) :
    ∃ n ∈ B r, n.core.word = [] ∧ n.core.direct = some Adequacy.idDirect ∧
      (FrozenCarrier.nativeOutput n.core n.point).marginalRight.matrix = n.point.matter.matrix ∧
      (1/100 : ℝ) + 1/1000 < negativity (Classification.partialTranspose n.point.matter.matrix) := by
  obtain ⟨m, h⟩ := Instances.every_row_inhabited r
  obtain ⟨ha, ⟨_,hn,hgen,_,hs⟩, hf, he, _, hy⟩ := (compatible_return r m).mp h
  have hpos : (1/100 : ℝ) + 1/1000 < entanglementSignal m := by
    rw [hg] at he
    exact he
  refine ⟨already m,?_,rfl,rfl,unchanged m,hpos⟩
  refine (compatible_return r (already m)).mpr ⟨?_,⟨?_,hn,hgen,?_,hs⟩,hf,?_,?_,hy⟩
  · exact ⟨trivial,⟨trivial,trivial,trivial,trivial, by simp [already]⟩,
      ha.2.2.1,fun _ hq => (List.not_mem_nil hq).elim⟩
  · refine ⟨?_,fun hseq => (hm hseq).elim⟩
    cases hv : r.mechanism with
    | seqAGBG => exact (hm hv).elim
    | direct => exact ⟨Adequacy.idDirect,rfl⟩
    | unresolved => trivial
  · exact fun known => (known ht).elim
  · unfold entanglementSignal
    rw [unchanged]
    exact he
  · rw [ht]
    trivial

#print axioms actual_direct_slot
#print axioms slot_effect
#print axioms unchanged_positive
end SixBirdsQGGR.Verdict.AdmissionTest
