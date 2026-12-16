import SixBirdsQGGR.Completion.NullNative
import SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-!
Product temporal operations give positive product sums on both selected
branches, including branches of zero weight. Use only the positive-mass
CHSH bound, not the exclusion strategy in the file that contains it.
Original CHSH source f224637ad079a6dc4e2293353f169dc87c4a6737c2732580f48cb08f1d32b13a
Original Newton source 885a4dedc3a74c5dc6696224acf76d8894095202f39dcb417e2166985d37af4d
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


open HeadlineShadowGQFTExclusion

theorem selected_split (m : Model) (hn : NullDescription m)
    (hp : Classification.SeparableMatrix m.point.matter.matrix) (z : Qubit) :
    IsPSDProductSum (temporalSelected m m.point z) := by
  obtain ⟨C,A,B,_,_,_,ht⟩ := hn.2.2
  let P := TemporalTest.orderProjector z
  let S := (FrozenCarrier.orderControl m.core m.point).matrix
  let M := (A ⊗ₖ B) * m.point.matter.matrix * (A ⊗ₖ B)ᴴ
  let N := P * (C * S * Cᴴ) * Pᴴ
  have hn' : N.PosSemidef :=
    ((FrozenCarrier.orderControl m.core m.point).positive.mul_mul_conjTranspose_same C).mul_mul_conjTranspose_same P
  have hn0 := hn'.trace_nonneg
  have he : temporalSelected m m.point z = Matrix.trace N • M := by
    let K := P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)
    change partialTraceRight ((K * (m.temporal.operation * (S ⊗ₖ m.point.matter.matrix) *
      m.temporal.operationᴴ) * Kᴴ).submatrix (Equiv.prodComm Qubit Classification.Path).symm
      (Equiv.prodComm Qubit Classification.Path).symm) = _
    unfold K
    rw [ht,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker P (1 : CMatrix Classification.Path Classification.Path),
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
    ext i j
    change (∑ k : Qubit, N k k * M i j) = Matrix.trace N * M i j
    exact (Finset.sum_mul _ _ _).symm
  have hc : ((Matrix.trace N).re : ℂ) = Matrix.trace N := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hn0).2
  rw [he,← hc]
  exact isPSDProductSum_smul (Complex.nonneg_iff.mp hn0).1
    (isPSDProductSum_conj_local A B (isPSDProductSum_of_separable hp))

theorem temporal_excluded (r : Row) (m : Model) (hb : m ∈ B r)
    (hn : NullDescription m) : r.order ≠ .pos := by
  intro ho
  have hk : temporalKnown r := by unfold temporalKnown; rw [ho]; decide
  have h : temporalCompatible r.order m := hb.2.2.2.2.1
  rw [ho] at h
  obtain ⟨z,hz⟩ := toPlus_not_pos_product_sum m h
  obtain ⟨ι, _, A, B, hA, hB, he⟩ := selected_split m hn (hb.2.1.2.2.2.1 hk).2.2 z
  exact hz A B hA hB he

theorem force_excluded (r : Row) (m : Model) (hb : m ∈ B r)
    (hn : NullDescription m) : r.med ≠ .pos := by
  intro h
  have hf : thresholdCompatible r.med (forceSignal m) (1/40) (1/1000) := hb.2.2.1
  rw [h,OriginalDisjointCoverage.zero_coupling_force m hb.2.1.2.1 hn.1] at hf
  norm_num [thresholdCompatible] at hf

theorem gie_excluded (r : Row) (m : Model) (hb : m ∈ B r) (hn : NullDescription m)
    (hp : Classification.SeparableMatrix m.point.matter.matrix) : r.gie ≠ .pos := by
  intro h
  have hg : thresholdCompatible r.gie (entanglementSignal m) (1/100) (1/1000) := hb.2.2.2.1
  rw [h,entanglementSignal,RowWitnesses.negativity_zero_of_separable _ (native_product m hn hp)] at hg
  norm_num [thresholdCompatible] at hg

theorem necessary (r : Row) (hn : semantics.NullCompatible r) :
    r.med ≠ .pos ∧ r.order ≠ .pos ∧ (r.gie ≠ .pos ∨
      (r.order = .unknown ∧ r.mechanism ≠ .seqAGBG)) := by
  obtain ⟨_,m,hb,h⟩ := hn
  refine ⟨force_excluded r m hb h,temporal_excluded r m hb h,?_⟩
  by_cases hg : r.gie = .pos
  · right
    have hu := fun hp => gie_excluded r m hb h hp hg
    exact ⟨Classical.byContradiction fun hk => hu (hb.2.1.2.2.2.1 hk).2.2, fun hs => hu (hb.2.1.1.2 hs)⟩
  · exact Or.inl hg

theorem necessary_audited (r : Row) (hn : Earned.audited.NullCompatible r) :
    r.med ≠ .pos ∧ r.order ≠ .pos ∧ r.gie ≠ .pos ∧ r.mechanism ≠ .direct := by
  obtain ⟨_,m,hb,h⟩ := hn
  obtain ⟨ha,ht⟩ := (Earned.passes r m).mp hb
  exact ⟨force_excluded r m ha h,temporal_excluded r m ha h,gie_excluded r m ha h ht.1,
    direct_excluded r m ha ht h⟩

end SixBirdsQGGR.Completion.Reasons
