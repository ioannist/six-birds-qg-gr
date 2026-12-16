import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IINonPrep
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSector

/-! Prepared-range sectors and exact readouts for the strict rank-two Type II route. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISector

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossSector

open private comparison_sign_factor compressedEffect_commutes_of_reflection diagonal_commute_entry
  nativeMatterReadoutLinear
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private comparison_matter_sign_from_weighted twice_sign_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private hsInner hsInner_self_eq_zero_iff
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The basis-label tensor of a matter vector. -/
def labelKet (a : Label B) (u : Path → ℂ) : Whole (Label B) → ℂ :=
  fun x => if x.2 = a then u x.1 else 0

omit [Nonempty B] in
private theorem kronecker_diagonal_mulVec_labelKet (A : Matter) (f : Label B → ℂ)
    (a : Label B) (u : Path → ℂ) :
    (A ⊗ₖ Matrix.diagonal f).mulVec (labelKet a u) =
      f a • labelKet a (A.mulVec u) := by
  funext x
  change (∑ y : Path × Label B,
    A x.1 y.1 * Matrix.diagonal f x.2 y.2 * (if y.2 = a then u y.1 else 0)) =
      f a * (if x.2 = a then ∑ p : Path, A x.1 p * u p else 0)
  rw [Fintype.sum_prod_type]
  have hSum (p : Path) :
      (∑ b : Label B, A x.1 p * Matrix.diagonal f x.2 b * (if b = a then u p else 0)) =
        A x.1 p * Matrix.diagonal f x.2 a * u p := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [hSum]
  by_cases hx : x.2 = a
  · simp only [Matrix.diagonal_apply, hx, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  · simp [hx]

/-- A strict context has both signs on the order-zero bus labels of any reached comparison. -/
theorem ctx_strict_mixed_bus_signs (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx) (A : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      A ⊗ₖ Matrix.diagonal f) :
    ∃ b d, f (0,b) ≠ f (0,d) := by
  by_contra! h
  apply hStrict (ctx_isDiagonalB1_of_comparison_sign_support ctx A f hf hOpp hCompare ?_)
  intro p q i j hij
  exact (hij (h i.2 j.2)).elim

/-- Reached comparison determines the order reflection on the prepared range. For a strict flat
preparation it assigns a physical order eigenvalue to every prepared label-basis column. -/
theorem ctx_r2_ii_range_sector_law (ctx : QuantumContext B)
    (hReach : ∀ ρ : Density (Label B), (∀ c, 0 < (partialTraceRight ρ.matrix c c).re) →
      ∃ σ : Density (Label B),
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) *
            reachedOrderReflection ctx = ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
        (∀ i, σ.matrix i i = ρ.matrix i i) ∧
        partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix)) :
    let Ω := ctx.ω.matrix ⊗ₖ (1 : Mediator B)
    let Z : Gate B := outputOrderSign Prod.fst
    ∃ (K : Matter) (f : Label B → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
      (∀ X : Mediator B, reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) *
        reachedOrderReflection ctx = ctx.ω.matrix ⊗ₖ
          (Matrix.diagonal f * X * Matrix.diagonal f)) ∧
      (∀ v ∈ Set.range Ω.mulVec,
        (reachedOrderReflection ctx).mulVec v = (K ⊗ₖ Matrix.diagonal f).mulVec v) ∧
      (¬ IsDiagonalB1 ctx → ∃ b d, f (0,b) ≠ f (0,d)) ∧
      (ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix →
        ¬ IsDiagonalB1 ctx →
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
          ∀ (a : Label B) (ψ : Path → ℂ), ψ ∈ Set.range ctx.ω.matrix.mulVec →
            Z.mulVec (ctx.T.mulVec (labelKet a ψ)) =
              (s * f a) • ctx.T.mulVec (labelKet a ψ)) := by
  dsimp only
  obtain ⟨f, hf, hOpp, hFactor, A, hWeighted, _⟩ := comparison_sign_factor ctx hReach
  have hFix := hFactor (1 : Mediator B)
  rw [Matrix.mul_one, twice_sign_diagonal f hf] at hFix
  obtain ⟨K, hK, hComm, hKA, hSq⟩ :=
    comparison_matter_sign_from_weighted ctx f hf A hWeighted hFix
  change reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
    A ⊗ₖ Matrix.diagonal f at hWeighted
  rw [← hKA] at hWeighted
  refine ⟨K, f, hf, hOpp, hK, hComm, hSq, hFactor, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWeighted, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  · intro hStrict
    exact ctx_strict_mixed_bus_signs ctx hStrict (K * ctx.ω.matrix) f hf hOpp hWeighted
  · intro hFlat hStrict
    obtain ⟨s, hs, hScalar⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        K * ctx.ω.matrix = s • ctx.ω.matrix := by
      rcases ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq
          hWeighted hStrict with hp | hm
      · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hp⟩
      · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using hm⟩
    refine ⟨s, hs, ?_⟩
    rintro a _ ⟨v, rfl⟩
    have hTransport : outputOrderSign Prod.fst * ctx.T *
          (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
        ctx.T * ((s • ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
      rw [hScalar] at hWeighted
      have h := congrArg (ctx.T * ·) hWeighted
      simpa only [reachedOrderReflection, ← Matrix.mul_assoc,
        (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul] using h
    have hIn := kronecker_diagonal_mulVec_labelKet ctx.ω.matrix (fun _ => 1) a v
    rw [Matrix.diagonal_one, one_smul] at hIn
    have h := congrArg (fun U : Gate B => U.mulVec (labelKet a v)) hTransport
    dsimp only at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hIn,
      ← Matrix.mulVec_mulVec, kronecker_diagonal_mulVec_labelKet, Matrix.smul_mulVec,
      Matrix.mulVec_smul] at h
    have hKet : labelKet a (s • ctx.ω.matrix.mulVec v) =
        s • labelKet a (ctx.ω.matrix.mulVec v) := by
      funext x
      by_cases hx : x.2 = a <;> simp [labelKet, hx]
    simpa only [hKet, Matrix.mulVec_smul, smul_smul, mul_comm (f a) s] using h

/-- Cross-sector matrix units are invisible to both readouts under every admitted word.
The strict phase is therefore block diagonal in the same comparison signs. -/
theorem ctx_r2_ii_off_sector_kernel (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hComparison : ∀ X : Mediator B, reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f))
    (i j : Label B) (hij : f i ≠ f j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
  have hE := compressedEffect_commutes_of_reflection ctx f hf hComparison
  constructor
  · intro k
    rw [trace_mul_matUnit]
    by_contra hn
    exact hij (diagonal_commute_entry (hE k) hn).symm
  · intro c
    rw [trace_mul_matUnit]
    have hn : j ≠ i := fun e => hij (congrArg f e.symm)
    simp [orderProj, hn]

/-- The native matter and population readouts of any signed word factor through the actual
diagonal and single phase coordinate. -/
theorem ctx_r2_ii_output_decomposition (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (X : Mediator B) :
    (nativeMatterReadout W ctx.ω.matrix X =
      (∑ i, X i i • nativeMatterReadout W ctx.ω.matrix (matUnit i i)) +
        ((H * X).trace / (H * H).trace) • nativeMatterReadout W ctx.ω.matrix H) ∧
    (∀ k,
      let E := compressedEffect ctx.ω.matrix W k
      (E * X).trace = (∑ i, X i i * E i i) +
        ((H * X).trace / (H * H).trace) * (E * H).trace) := by
  let D := Matrix.diagonal fun i => X i i
  let c := (H * X).trace / (H * H).trace
  have hNorm : (H * H).trace ≠ 0 := by
    intro hz
    apply hNe ((hsInner_self_eq_zero_iff H).mp ?_)
    rw [hsInner, hH.eq, hz, Complex.zero_re]
  have hTraceD : (H * D).trace = 0 := by
    simp [D, Matrix.trace, Matrix.mul_diagonal, hDiag]
  have hResidual : InQuantumShadowKernel ctx.ω.matrix ctx.T (X - D - c • H) := by
    apply (hKernel _).mpr
    constructor
    · intro i
      simp [D, Matrix.sub_apply, Matrix.smul_apply, hDiag]
    · dsimp only [c]
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, hTraceD,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ hNorm,
        sub_zero, sub_self]
  obtain ⟨hMatter, hPop⟩ := ctx.hAnn W hW _ hResidual
  have hSum : D = ∑ i, X i i • matUnit i i := by
    dsimp only [D]
    rw [← Matrix.sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hUnit : matUnit i i = Matrix.single i i (1 : ℂ) := by
      ext a b
      simp [matUnit, Matrix.single_apply, eq_comm]
    rw [hUnit, Matrix.smul_single, smul_eq_mul, mul_one]
  constructor
  · let Φ := nativeMatterReadoutLinear W ctx.ω.matrix
    change Φ X = (∑ i, X i i • Φ (matUnit i i)) + c • Φ H
    change Φ (X - D - c • H) = 0 at hMatter
    have hAdd : Φ X - Φ D = c • Φ H := by
      apply sub_eq_zero.mp
      simpa only [map_sub, map_smul] using hMatter
    rw [sub_eq_iff_eq_add, add_comm, hSum, map_sum] at hAdd
    simpa only [map_smul] using hAdd
  · intro k E
    have hZero : (E * (X - D - c • H)).trace = 0 := hPop k
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, sub_eq_zero, sub_eq_iff_eq_add,
      add_comm, hSum, Matrix.mul_sum, Matrix.trace_sum] at hZero
    simpa only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_matUnit] using hZero

/-- All off-diagonal matter and population responses of every extracted letter
share the same strict phase coefficient. -/
theorem ctx_strict_r2_ii_letterwise_single_coherence (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx) (wordLetters : List (LocalLetter B))
    (hLetters : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) :
    ∃ H : Mediator B, H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      ∀ l ∈ wordLetters, ∀ i j : Label B, i ≠ j →
        (nativeMatterReadout l.toMatrix ctx.ω.matrix (matUnit i j) =
          (H j i / (H * H).trace) • nativeMatterReadout l.toMatrix ctx.ω.matrix H) ∧
        (∀ k,
          let E := compressedEffect ctx.ω.matrix l.toMatrix k
          E j i = (H j i / (H * H).trace) * (E * H).trace) := by
  obtain ⟨H, hH, hDiag, hNe, _, hKernel, _⟩ :=
    (quantum_shadow_dichotomy ctx).resolve_left hStrict
  refine ⟨H, hH, hDiag, hNe, ?_⟩
  intro l hl i j hij
  have hDiagUnit (a : Label B) : matUnit i j a a = 0 := by
    exact if_neg fun ⟨hi, hj⟩ => hij (hi.symm.trans hj)
  have h := ctx_r2_ii_output_decomposition ctx H hH hDiag hNe hKernel
    l.toMatrix (hLetters l hl) (matUnit i j)
  simpa only [trace_mul_matUnit, hDiagUnit, zero_smul, zero_mul,
    Finset.sum_const_zero, zero_add] using h

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISector
