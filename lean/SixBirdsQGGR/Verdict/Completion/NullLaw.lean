import SixBirdsQGGR.Mediation.SeparableOperation
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage
import SixBirdsQGGR.Verdict.RowWitnesses
import SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.NullTest
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowWitnesses

open HeadlineShadowGQFTExclusion

/-!
Direct products are preserved by multiplication and adjoint on any
finite mediator. The identities refer to operators on the whole
system. A fitted matter marginal at just one preparation would not
suffice for cancelling the native word below.
-/
def ProductOp {M : Type} (U : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ A B G, U = (A ⊗ₖ B) ⊗ₖ G

theorem product_mul {M : Type} [Fintype M] {U V : CMatrix (Whole M) (Whole M)}
    (hU : ProductOp U) (hV : ProductOp V) : ProductOp (U * V) := by
  obtain ⟨A,B,C,rfl⟩ := hU
  obtain ⟨D,E,F,rfl⟩ := hV
  exact ⟨A*D,B*E,C*F,by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]⟩

theorem product_adjoint {M : Type} {U : CMatrix (Whole M) (Whole M)}
    (hU : ProductOp U) : ProductOp Uᴴ := by
  obtain ⟨A,B,C,rfl⟩ := hU
  exact ⟨Aᴴ,Bᴴ,Cᴴ,by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]⟩

theorem zero_letter (m : Model) (h : GeneratorLaw m) (hz : m.force.coupling = 0)
    (c : Fin m.core.primitiveCount) :
    ProductOp (ProcessEmbedding.globalOperation m.core.alphabet c) := by
  have hp : ∃ A G, m.core.alphabet.operation c = A ⊗ₖ G := by
    cases t : m.gravityCode c with
    | false =>
      obtain ⟨A,G,_,_,hp⟩ := (h c).2.2.2 t
      exact ⟨A,G,hp⟩
    | true =>
      refine ⟨1,1,?_⟩
      rw [(h c).2.2.1 t, hz]
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_smul, NormedSpace.exp_zero,
        Matrix.one_kronecker_one]
  obtain ⟨A,G,hp⟩ := hp
  rcases ProcessEmbedding.globalOperation_local m.core.alphabet c with hl | hr
  · rw [hl,hp]
    exact ⟨A,1,G,localLiftA_kronecker A G⟩
  · rw [hr,hp]
    exact ⟨1,A,G,localLiftB_kronecker A G⟩

theorem zero_word (m : Model) (h : GeneratorLaw m) (hz : m.force.coupling = 0)
    (w : List (Fin m.core.primitiveCount)) :
    ProductOp (ProcessEmbedding.circuit m.core.alphabet w) := by
  induction w with
  | nil => exact ⟨1,1,1,by simp only [ProcessEmbedding.circuit,Matrix.one_kronecker_one]⟩
  | cons c _ ih => exact product_mul ih (zero_letter m h hz c)

theorem direct_local (m : Model) (h : GeneratorLaw m) (hn : NullDescription m)
    (D : FrozenCarrier.DirectPrimitive) (hd : m.core.direct = some D) :
    ∃ A B, D.operation = A ⊗ₖ B := by
  let U := ProcessEmbedding.circuit m.core.alphabet m.core.word
  have hw : ProductOp U := zero_word m h hn.1 _
  obtain ⟨A,B,G,_,_,_,hf⟩ := hn.2.1
  have hp : ProductOp (fullNativeCircuit m) := ⟨A,B,G,hf⟩
  have hs : Uᴴ * fullNativeCircuit m =
      D.operation ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)) := by
    have hu : Uᴴ * U = 1 := ProcessEmbedding.circuit_valid _ _
    unfold fullNativeCircuit
    rw [hd]
    change Uᴴ * (U * _) = _
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have sub := product_mul (product_adjoint hw) hp
  rw [hs] at sub
  obtain ⟨L,R,C,he⟩ := sub
  let i : Fin m.core.mediatorSize := ⟨0,m.core.mediator_positive⟩
  refine ⟨C i i • L,R,?_⟩
  ext x y
  have he' := congrArg (fun T => T (x,i) (y,i)) he
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] at he'
  rw [he']
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem marginal_return (m : Model) (hn : NullDescription m)
    (hs : Classification.SeparableMatrix m.point.matter.matrix) :
    Classification.SeparableMatrix
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨A,B,G,ha,hb,hg,hf⟩ := hn.2.1
  have ht := nativeMatterChannel_density_return m m.point.matter
  change nativeMatterChannel m m.point.matter.matrix =
    (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix at ht
  rw [← ht,nativeMatterChannel,SectorGramComparator.nativeChannel,hf,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hx (R : CMatrix Classification.Path Classification.Path) :
      partialTraceRight (R ⊗ₖ (G * m.point.mediator.matrix * Gᴴ)) = R := by
    ext x y
    change (∑ i, R x y * (G * m.point.mediator.matrix * Gᴴ) i i) = R x y
    rw [← Finset.mul_sum, show ∑ i, (G * m.point.mediator.matrix * Gᴴ) i i = 1 from
      (m.point.mediator.encode G hg).trace_one, mul_one]
  rw [hx]
  exact (SeparableOperation.separable_local_encoding_iff A B ha hb _).mpr hs

/-- On a product temporal operation, selection supplies a nonnegative
scalar. No division at a branch of zero mass is used. -/
theorem selected_return (m : Model) (hn : NullDescription m)
    (hs : Classification.SeparableMatrix m.point.matter.matrix) (z : Qubit) :
    IsPSDProductSum (temporalSelected m m.point z) := by
  obtain ⟨C,A,B,_,_,_,hf⟩ := hn.2.2
  let R := (FrozenCarrier.orderControl m.core m.point).matrix
  let K := TemporalTest.orderProjector z
  let L := A ⊗ₖ B
  let U := K * (C * R * Cᴴ) * Kᴴ
  let S := L * m.point.matter.matrix * Lᴴ
  have hp : U.PosSemidef := ((FrozenCarrier.orderControl m.core m.point).positive
    |>.mul_mul_conjTranspose_same C).mul_mul_conjTranspose_same K
  have ht := Complex.nonneg_iff.mp hp.trace_nonneg
  have htrace : ((U.trace).re : ℂ) = U.trace := Complex.ext rfl ht.2.symm
  have he : temporalSelected m m.point z = ((U.trace).re : ℂ) • S := by
    rw [htrace]
    unfold temporalSelected
    change partialTraceRight
      (((K ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) *
      (m.temporal.operation * (R ⊗ₖ m.point.matter.matrix) * m.temporal.operationᴴ) *
      (K ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ).submatrix _ _) = _
    rw [hf]
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext x y
    change (∑ i, U i i * S x y) = (∑ i, U i i) * S x y
    rw [Finset.sum_mul]
  rw [he]
  exact isPSDProductSum_smul ht.1
    (isPSDProductSum_conj_local A B (isPSDProductSum_of_separable hs))

theorem null_conditions {r : Row} {m : Model} (hm : m ∈ B r) (hn : NullDescription m) :
    r.med ≠ .pos ∧ r.order ≠ .pos ∧
    (r.gie = .pos → ¬ Classification.SeparableMatrix m.point.matter.matrix) := by
  obtain ⟨_,⟨_,hnewt,_,ht,_⟩,hf,hg,ho,_⟩ := (compatible_return _ _).mp hm
  refine ⟨fun h => ?_,fun h => ?_,fun h hs => ?_⟩
  · rw [h] at hf
    change (1/40 : ℝ) + 1/1000 < forceSignal m at hf
    rw [OriginalDisjointCoverage.zero_coupling_force m hnewt hn.1] at hf
    norm_num at hf
  · rw [h] at ho
    have hk : temporalKnown r := by unfold temporalKnown; rw [h]; decide
    obtain ⟨z,hz⟩ := toPlus_not_pos_product_sum m ho
    obtain ⟨ι,hi,A,B,hA,hB,he⟩ := selected_return m hn (ht hk).2.2 z
    exact hz A B hA hB he
  · rw [h] at hg
    change (1/100 : ℝ) + 1/1000 < entanglementSignal m at hg
    rw [entanglementSignal,negativity_zero_of_separable _ (marginal_return m hn hs)] at hg
    norm_num at hg

end SixBirdsQGGR.Verdict.Completion.NullTest
end
