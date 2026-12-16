import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossBlock
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-! Exact Strict-B2 partial-transpose decomposition, component-decoupled
mediator-matrix PSD return to full-cone PPT and native `not_gie_of_ppt`,
and cross-order coarrival necessity for no-cross strict phases across
arbitrary finite nonempty buses `B`. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical Kronecker Matrix MatrixOrder ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial HeadlineShadowGQuantumB2NativeR2NoCrossBlock
open Matrix

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Section 1: Exact Strict-B2 Partial-Transpose Decomposition -/

/-- Partial-transposed terminal matter readout `Φ(X) = PT(terminalMatter ctx X)`. -/
def terminalPT (ctx : QuantumContext B) (X : BusMat B) : Matter :=
  Classification.partialTranspose (terminalMatter ctx X)

omit [Nonempty B] in
private theorem partialTranspose_add (A C : Matter) :
    Classification.partialTranspose (A + C) =
      Classification.partialTranspose A + Classification.partialTranspose C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [Nonempty B] in
private theorem partialTranspose_sub (A C : Matter) :
    Classification.partialTranspose (A - C) =
      Classification.partialTranspose A - Classification.partialTranspose C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [Nonempty B] in
private theorem partialTranspose_smul (z : ℂ) (A : Matter) :
    Classification.partialTranspose (z • A) = z • Classification.partialTranspose A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [Nonempty B] in
private theorem partialTranspose_zero :
    Classification.partialTranspose (0 : Matter) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [Nonempty B] in
private theorem partialTranspose_isHermitian {A : Matter} (hA : A.IsHermitian) :
    (Classification.partialTranspose A).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  exact congrFun (congrFun hA.eq (a, d)) (c, b)

private theorem terminalMatter_add (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalMatter ctx (X + Y) = terminalMatter ctx X + terminalMatter ctx Y := by
  unfold terminalMatter
  rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp [partialTraceRight, Finset.sum_add_distrib]

private theorem terminalMatter_smul_complex (ctx : QuantumContext B) (z : ℂ) (X : BusMat B) :
    terminalMatter ctx (z • X) = z • terminalMatter ctx X := by
  unfold terminalMatter
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]

private theorem terminalMatter_sub (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalMatter ctx (X - Y) = terminalMatter ctx X - terminalMatter ctx Y := by
  rw [sub_eq_add_neg, show -Y = (-1 : ℂ) • Y by simp, terminalMatter_add,
    terminalMatter_smul_complex]
  simp [sub_eq_add_neg]

private theorem terminalMatter_sum {ι : Type*} (s : Finset ι)
    (ctx : QuantumContext B) (f : ι → BusMat B) :
    terminalMatter ctx (∑ k ∈ s, f k) = ∑ k ∈ s, terminalMatter ctx (f k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using terminalMatter_smul_complex ctx 0 0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, terminalMatter_add, ih]

private theorem terminalMatter_isHermitian (ctx : QuantumContext B)
    {X : BusMat B} (hX : X.IsHermitian) :
    (terminalMatter ctx X).IsHermitian := by
  have hK : (ctx.ω.matrix ⊗ₖ X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hX.eq]
  have hW : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]
  rw [Matrix.IsHermitian]
  ext p q
  simp only [terminalMatter, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrFun (congrFun hW.eq (p, k)) (q, k)

private theorem terminalPT_add (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
  rw [terminalPT, terminalMatter_add, partialTranspose_add]; rfl

private theorem terminalPT_sub (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X - Y) = terminalPT ctx X - terminalPT ctx Y := by
  rw [terminalPT, terminalMatter_sub, partialTranspose_sub]; rfl

private theorem terminalPT_smul (ctx : QuantumContext B) (z : ℂ) (X : BusMat B) :
    terminalPT ctx (z • X) = z • terminalPT ctx X := by
  rw [terminalPT, terminalMatter_smul_complex, partialTranspose_smul]; rfl

private theorem terminalPT_sum {ι : Type*} (s : Finset ι)
    (ctx : QuantumContext B) (f : ι → BusMat B) :
    terminalPT ctx (∑ k ∈ s, f k) = ∑ k ∈ s, terminalPT ctx (f k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using terminalPT_smul ctx 0 0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, terminalPT_add, ih]

private theorem terminalPT_isHermitian (ctx : QuantumContext B)
    {X : BusMat B} (hX : X.IsHermitian) :
    (terminalPT ctx X).IsHermitian :=
  partialTranspose_isHermitian (terminalMatter_isHermitian ctx hX)

omit [Nonempty B] in
private theorem trace_hermitian_sq_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : CMatrix ι ι} (hH : H.IsHermitian) (hn : H ≠ 0) :
    (H * H).trace ≠ 0 := by
  have hRe : ((H * H).trace).re = ∑ i : ι, ∑ j : ι, Complex.normSq (H i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : H j i = star (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj]
    simp
  have hEx : ∃ i j : ι, H i j ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    exact hn (Matrix.ext hAll)
  obtain ⟨i₀, j₀, hij⟩ := hEx
  have hPos : 0 < ((H * H).trace).re := by
    rw [hRe]
    have hTerm : 0 < Complex.normSq (H i₀ j₀) := Complex.normSq_pos.mpr hij
    have hInner : Complex.normSq (H i₀ j₀) ≤ ∑ j : ι, Complex.normSq (H i₀ j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
    have hOuter : (∑ j : ι, Complex.normSq (H i₀ j)) ≤
        ∑ i : ι, ∑ j : ι, Complex.normSq (H i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
  intro hz
  rw [hz, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

omit [Nonempty B] in
private theorem trace_hermitian_sq_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : CMatrix ι ι} (hH : H.IsHermitian) :
    star (H * H).trace = (H * H).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq]

/-- Exact Strict-B2 partial-transpose decomposition: for EVERY mediator matrix `X`,
`Φ(X) = ∑ i, X i i • Φ(E_{ii}) + tr(H X) • Φ((tr(H^2))⁻¹ • H)`. -/
theorem ctx_strict_terminalPT_decomp (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (X : BusMat B) :
    terminalPT ctx X =
      (∑ i : Label B, X i i • terminalPT ctx (Matrix.single i i 1)) +
        (H * X).trace • terminalPT ctx (((H * H).trace)⁻¹ • H) := by
  let D : BusMat B := ∑ i : Label B, X i i • Matrix.single i i (1 : ℂ)
  let c : ℂ := (H * X).trace
  let Hnorm : BusMat B := ((H * H).trace)⁻¹ • H
  let Xperp : BusMat B := X - D - c • Hnorm
  have htr : (H * H).trace ≠ 0 := trace_hermitian_sq_ne_zero hH hn
  have hDiagD (i : Label B) : D i i = X i i := by
    simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  have hTraceHD : (H * D).trace = 0 := by
    simp only [D, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_single]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hd i]
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xperp := by
    apply (hk Xperp).mpr
    refine ⟨fun i => ?_, ?_⟩
    · simp [Xperp, Hnorm, hDiagD i, hd i]
    · simp only [Xperp, Hnorm, Matrix.mul_sub, Matrix.trace_sub, hTraceHD, sub_zero,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, c]
      have hMul : (H * X).trace * (((H * H).trace)⁻¹ * (H * H).trace) = (H * X).trace := by
        rw [inv_mul_cancel₀ htr, mul_one]
      rw [hMul, sub_self]
  have hAnn0 : terminalMatter ctx Xperp = 0 := (ctx.hAnn ctx.T ctx.hT_mem Xperp hKer).1
  have hPT0 : terminalPT ctx Xperp = 0 := by
    rw [terminalPT, hAnn0, partialTranspose_zero]
  have hXeq : X = D + c • Hnorm + Xperp := by
    simp [Xperp]
  conv_lhs => rw [hXeq]
  rw [terminalPT_add, terminalPT_add, hPT0, add_zero, terminalPT_sum, terminalPT_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [terminalPT_smul]

/-! ### Section 2: Mediator Matrix `M_y`, Component Decoupling & Full-Cone PPT -/

/-- The mediator matrix `M_y = diag_i(y† Φ(E_{ii}) y) + (y† Φ(H / tr(H^2)) y) • H`
associated to a matter vector `y : Path → ℂ`. -/
def mediatorMatrix (ctx : QuantumContext B) (H : BusMat B) (y : Path → ℂ) : BusMat B :=
  Matrix.diagonal (fun i => star y ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec y) +
    (star y ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H)).mulVec y) • H

/-- Restriction of `mediatorMatrix ctx H y` to a connected component `c : GraphComp H hH`. -/
def mediatorMatrixComp (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (y : Path → ℂ) (c : GraphComp H hH) :
    CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
  (mediatorMatrix ctx H y).submatrix Subtype.val Subtype.val

private theorem isHermitian_quadForm_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : A.IsHermitian) (y : ι → ℂ) :
    star (star y ⬝ᵥ A.mulVec y) = star y ⬝ᵥ A.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : star (A j i) = A i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
  rw [hji]
  ring

/-- `mediatorMatrix ctx H y` is Hermitian whenever `H` is Hermitian. -/
theorem mediatorMatrix_isHermitian (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (y : Path → ℂ) :
    (mediatorMatrix ctx H y).IsHermitian := by
  have hSingleH (i : Label B) : (Matrix.single i i (1 : ℂ) : BusMat B).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : i = b ∧ i = a
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (i = a ∧ i = b) := fun ⟨ha, hb⟩ => h ⟨hb, ha⟩
      simp [h, h']
  have hHnormH : (((H * H).trace)⁻¹ • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, star_inv₀,
      trace_hermitian_sq_real hH]
  have hDiagH : (Matrix.diagonal (fun i =>
      star y ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec y)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simpa using isHermitian_quadForm_star (terminalPT_isHermitian ctx (hSingleH a)) y
    · simp [hab, Ne.symm hab]
  have hScalar : star (star y ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H)).mulVec y) =
      star y ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H)).mulVec y :=
    isHermitian_quadForm_star (terminalPT_isHermitian ctx hHnormH) y
  rw [mediatorMatrix, Matrix.IsHermitian, Matrix.conjTranspose_add, hDiagH.eq,
    Matrix.conjTranspose_smul, hScalar, hH.eq]

/-- Exact rank-1 quadratic form identity:
`y† Φ(x x†) y = x† M_y x` for every matter vector `y` and mediator vector `x`. -/
theorem ctx_strict_quadForm_terminalPT_rankOne (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x : Label B → ℂ) (y : Path → ℂ) :
    star y ⬝ᵥ (terminalPT ctx (Matrix.vecMulVec x (star x))).mulVec y =
      star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x := by
  let X : BusMat B := Matrix.vecMulVec x (star x)
  have hDecomp := ctx_strict_terminalPT_decomp ctx H hH hd hn hk X
  rw [hDecomp]
  have hQuadAdd (A C : Matter) :
      star y ⬝ᵥ (A + C).mulVec y = star y ⬝ᵥ A.mulVec y + star y ⬝ᵥ C.mulVec y := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hQuadSmul (z : ℂ) (A : Matter) :
      star y ⬝ᵥ (z • A).mulVec y = z * (star y ⬝ᵥ A.mulVec y) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQuadSum (s : Finset (Label B)) (f : Label B → Matter) :
      star y ⬝ᵥ (∑ i ∈ s, f i).mulVec y = ∑ i ∈ s, star y ⬝ᵥ (f i).mulVec y := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hQuadAdd, ih]
  rw [hQuadAdd, hQuadSum Finset.univ
    (fun i : Label B => X i i • terminalPT ctx (Matrix.single i i 1)), hQuadSmul]
  simp_rw [hQuadSmul]
  have hTraceHX : (H * X).trace = star x ⬝ᵥ H.mulVec x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hTraceHX]
  rw [mediatorMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  · simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply, X,
      Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  · ring

/-- Component-by-component block-diagonal decoupling of `M_y`:
`M_y ⪰ 0` if and only if every graph component submatrix `M_y|_c ⪰ 0`. -/
theorem mediatorMatrix_posSemidef_iff_components (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (y : Path → ℂ) :
    (mediatorMatrix ctx H y).PosSemidef ↔
      ∀ c : GraphComp H hH, (mediatorMatrixComp ctx H hH y c).PosSemidef := by
  let M := mediatorMatrix ctx H y
  have hMH : M.IsHermitian := mediatorMatrix_isHermitian ctx H hH y
  have hBlockZero : ∀ i j : Label B, compOf H hH i ≠ compOf H hH j → M i j = 0 := by
    intro i j hne
    have hij : i ≠ j := fun h => hne (congrArg _ h)
    have hHij : H i j = 0 := by
      by_contra h0
      apply hne
      exact (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, h0⟩)
    simp [M, mediatorMatrix, Matrix.diagonal_apply_ne _ hij, hHij]
  constructor
  · intro hPos c
    exact hPos.submatrix Subtype.val
  · intro hComp
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMH, fun x => ?_⟩
    have hSplit :
        star x ⬝ᵥ M.mulVec x =
          ∑ c : GraphComp H hH,
            star (fun i : {i : Label B // compOf H hH i = c} => x i.1) ⬝ᵥ
              (mediatorMatrixComp ctx H hH y c).mulVec
                (fun i : {i : Label B // compOf H hH i = c} => x i.1) := by
      have hOuter :
          star x ⬝ᵥ M.mulVec x =
            ∑ i : Label B, ∑ j : Label B,
              if compOf H hH i = compOf H hH j then star (x i) * M i j * x j else 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : compOf H hH i = compOf H hH j
        · rw [if_pos hc, mul_assoc]
        · rw [if_neg hc, hBlockZero i j hc, zero_mul, mul_zero]
      rw [hOuter]
      have hFiber (c : GraphComp H hH) :
          star (fun i : {i : Label B // compOf H hH i = c} => x i.1) ⬝ᵥ
            (mediatorMatrixComp ctx H hH y c).mulVec
              (fun i : {i : Label B // compOf H hH i = c} => x i.1) =
            ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c),
              ∑ j : Label B,
                if compOf H hH i = compOf H hH j then star (x i) * M i j * x j else 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mediatorMatrixComp,
          Matrix.submatrix_apply, Finset.mul_sum]
        have hSub (f : Label B → ℂ) :
            (∑ a : {i : Label B // compOf H hH i = c}, f a.1) =
              ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c), f i := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Label B => compOf H hH i = c))
            (fun i => by simp)]
        rw [hSub (fun i => ∑ j : {j : Label B // compOf H hH j = c}, star (x i) * (M i j.1 * x j.1))]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hic : compOf H hH i = c := (Finset.mem_filter.mp hi).2
        rw [hSub (fun j => star (x i) * (M i j * x j)), Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hic]
        by_cases hjc : compOf H hH j = c
        · rw [if_pos hjc, if_pos hjc.symm, mul_assoc]
        · rw [if_neg hjc, if_neg (Ne.symm hjc)]
      simp_rw [hFiber]
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hSplit]
    exact Finset.sum_nonneg fun c _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hComp c)).2 _

/-- Full-cone PPT return: if `M_y|_c ⪰ 0` for every matter vector `y` and every
graph component `c : GraphComp H hH`, then `PT(terminalMatter ctx ρ) ⪰ 0` for
every PSD mediator density `ρ ⪰ 0`. -/
theorem ctx_strict_terminal_full_cone_ppt_of_component_My_psd (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hMy : ∀ (y : Path → ℂ) (c : GraphComp H hH),
      (mediatorMatrixComp ctx H hH y c).PosSemidef)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  let U : BusMat B := hρ.isHermitian.eigenvectorUnitary
  let ev : Label B → ℝ := hρ.isHermitian.eigenvalues
  have hSpec : ρ = ∑ k : Label B,
      ((ev k : ℝ) : ℂ) • Matrix.vecMulVec (fun i => U i k) (star (fun i => U i k)) := by
    have hS : ρ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
      simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hρ.isHermitian.spectral_theorem
    ext i j
    rw [hS, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hSpec, terminalPT_sum]
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  rw [terminalPT_smul]
  have hRank1 (x : Label B → ℂ) :
      (terminalPT ctx (Matrix.vecMulVec x (star x))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hXX : (Matrix.vecMulVec x (star x)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star x).isHermitian
    refine ⟨terminalPT_isHermitian ctx hXX, fun y => ?_⟩
    rw [ctx_strict_quadForm_terminalPT_rankOne ctx H hH hd hn hk x y]
    have hMpsd : (mediatorMatrix ctx H y).PosSemidef :=
      (mediatorMatrix_posSemidef_iff_components ctx H hH y).mpr (hMy y)
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMpsd).2 x
  have hEvNN : 0 ≤ ev k := hρ.eigenvalues_nonneg k
  have hCast : ((ev k : ℝ) : ℂ) • terminalPT ctx
      (Matrix.vecMulVec (fun i => U i k) (star (fun i => U i k))) =
      (ev k : ℝ) • terminalPT ctx
      (Matrix.vecMulVec (fun i => U i k) (star (fun i => U i k))) := rfl
  rw [hCast]
  exact (hRank1 (fun i => U i k)).smul hEvNN

/-- Native threshold return directly through `quantum_model_to_context_with_native_layout`
and `HeadlineShadowGDecision.not_gie_of_ppt`: whenever the extracted strict-phase context
satisfies componentwise `M_y|_c ⪰ 0`, the literal model cannot pass the GIE threshold. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_My_psd
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hExtract : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)) (hH : H.IsHermitian),
          (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ (y : Path → ℂ) (c : GraphComp H hH),
            (mediatorMatrixComp ctx H hH y c).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hOrder, hω, hWord, hCirc, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hMy⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [← hOut]
  exact ctx_strict_terminal_full_cone_ppt_of_component_My_psd ctx H hH hd hn hk hMy
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

/-! ### Section 3: Unconditional Cross-Order Coarrival Necessity for No-Cross Strict B2 -/

omit [Nonempty B] in
private theorem compressedEffect_posSemidef {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Matter) (hω : ω.PosSemidef)
    (T : CMatrix (Whole M) (Whole M)) (k : M) :
    (compressedEffect ω T k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨compressedEffect_isHermitian ω hω.isHermitian T k, fun x => ?_⟩
  let P : CMatrix (Whole M) (Whole M) := (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)
  let X : CMatrix M M := Matrix.vecMulVec x (star x)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp only [P, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, star_mul']
    by_cases hp : p2 = p1 <;> by_cases hm1 : k = m2 <;> by_cases hm2 : k = m1
    · subst hp; subst hm1; subst hm2; simp
    · simp [hp, hm1]
    · simp [hp, hm2]
    · simp [hp, hm1, hm2]
    · simp [hp, Ne.symm hp]
    · simp [hp, Ne.symm hp]
    · simp [hp, Ne.symm hp]
    · simp [hp, Ne.symm hp]
  have hP_idem : P * P = P := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]
  have hQuadEq :
      star x ⬝ᵥ (compressedEffect ω T k).mulVec x =
        ((P * T) * (ω ⊗ₖ X) * (P * T)ᴴ).trace := by
    have hL : star x ⬝ᵥ (compressedEffect ω T k).mulVec x =
        (compressedEffect ω T k * X).trace := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, X, Matrix.vecMulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hR : (compressedEffect ω T k * X).trace =
        (Tᴴ * P * T * (ω ⊗ₖ X)).trace := by
      let A : CMatrix (Whole M) (Whole M) := Tᴴ * P * T
      change (∑ a : M, ∑ b : M, (∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b)) * X b a) =
        ∑ r : Whole M, ∑ s : Whole M, A r s * (ω ⊗ₖ X) s r
      have hRHS : (∑ r : Whole M, ∑ s : Whole M, A r s * (ω ⊗ₖ X) s r) =
          ∑ q : Path, ∑ a : M, ∑ p : Path, ∑ b : M, A (q, a) (p, b) * (ω p q * X b a) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
      rw [hRHS]
      simp_rw [Finset.sum_mul]
      calc
        ∑ a : M, ∑ b : M, ∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b) * X b a
            = ∑ a : M, ∑ p : Path, ∑ q : Path, ∑ b : M, ω p q * A (q, a) (p, b) * X b a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ a : M, ∑ q : Path, ∑ p : Path, ∑ b : M, ω p q * A (q, a) (p, b) * X b a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ q : Path, ∑ a : M, ∑ p : Path, ∑ b : M, A (q, a) (p, b) * (ω p q * X b a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hR]
    calc
      (Tᴴ * P * T * (ω ⊗ₖ X)).trace = (Tᴴ * (P * P) * T * (ω ⊗ₖ X)).trace := by rw [hP_idem]
      _ = ((P * T)ᴴ * ((P * T) * (ω ⊗ₖ X))).trace := by
            simp only [Matrix.conjTranspose_mul, hP_herm.eq, Matrix.mul_assoc]
      _ = ((P * T) * (ω ⊗ₖ X) * (P * T)ᴴ).trace := by
            rw [Matrix.trace_mul_comm]
  rw [hQuadEq]
  have hPSD : ((P * T) * (ω ⊗ₖ X) * (P * T)ᴴ).PosSemidef :=
    (hω.kronecker (Matrix.posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same (P * T)
  exact hPSD.trace_nonneg

omit [Nonempty B] in
private theorem posSemidef_row_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : A.PosSemidef) {i : ι} (hi : A i i = 0) (j : ι) :
    A i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact hi
  · by_contra hne
    let a : ℂ := A i j
    let x : ι → ℂ := fun k => if k = i then -(a * ((A j j).re + 1 : ℂ)) else if k = j then 1 else 0
    -- Even simpler: test x = t • e_i + e_j where t = -(star a) * r for r = (A j j).re + 1 > 0!
    -- Wait: x† A x = |t|² A_ii + t̄ a + t ā + A_jj = 0 - 2 r |a|² + A_jj!
    -- Choose r > (A_jj).re / (2 |a|²) directly!
    clear x
    have hjj_nonneg : 0 ≤ (A j j).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single j 1)
      have hEval : star (Pi.single j (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single j 1) = A j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hEval] at h
      exact (Complex.nonneg_iff.mp h).1
    have hNormPos : 0 < Complex.normSq a := Complex.normSq_pos.mpr hne
    let r : ℝ := ((A j j).re + 1) / (2 * Complex.normSq a)
    let t : ℂ := -(r : ℂ) * a
    let v : ι → ℂ := fun k => if k = i then t else if k = j then 1 else 0
    have hv : 0 ≤ star v ⬝ᵥ A.mulVec v :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
    have hCalc : star v ⬝ᵥ A.mulVec v =
        star t * t * A i i + star t * A i j + t * A j i + A j j := by
      have hInner (p : ι) : A.mulVec v p = A p i * t + A p j := by
        simp only [Matrix.mulVec, dotProduct, v]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)),
          Finset.sum_pair hij]
        · simp [Ne.symm hij]
        · intro k _ hk
          have hki : k ≠ i := fun h => hk (by simp [h])
          have hkj : k ≠ j := fun h => hk (by simp [h])
          simp [hki, hkj]
      simp only [dotProduct, Pi.star_apply, hInner]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)),
        Finset.sum_pair hij]
      · simp only [v, ite_true, if_neg (Ne.symm hij), star_one, one_mul]
        ring
      · intro k _ hk
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkj : k ≠ j := fun h => hk (by simp [h])
        simp [v, hki, hkj]
    have hji : A j i = star a := by
      simpa [Matrix.conjTranspose_apply, a] using (congrFun (congrFun hA.isHermitian.eq j) i).symm
    rw [hCalc, hi, mul_zero, zero_add, hji] at hv
    have hTerm : star t * a + t * star a = (-2 * r * Complex.normSq a : ℝ) := by
      simp only [t, a, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ (A i j) * A i j = (Complex.normSq (A i j) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have hmul' : A i j * starRingEnd ℂ (A i j) = (Complex.normSq (A i j) : ℂ) :=
        Complex.mul_conj _
      push_cast
      linear_combination -(r : ℂ) * hmul - (r : ℂ) * hmul'
    rw [show star t * A i j + t * star a + A j j = (star t * a + t * star a) + A j j from rfl,
      hTerm] at hv
    have hRe := (Complex.nonneg_iff.mp hv).1
    simp only [Complex.add_re, Complex.ofReal_re] at hRe
    have hCancel : -2 * r * Complex.normSq a = -((A j j).re + 1) := by
      dsimp only [r]
      have hne0 : Complex.normSq a ≠ 0 := ne_of_gt hNormPos
      field_simp [hne0]
    rw [hCancel] at hRe
    linarith

/-- Unconditional cross-order coarrival necessity for Strict B2:
for EVERY finite nonempty bus `B`, EVERY strict Hermitian zero-diagonal phase `H ≠ 0`,
and EVERY `ctx` realizing the exact `(n+1)`-dimensional shadow kernel `D_M ⊕ ℝ H`,
there MUST exist an outcome `k` and inputs `i₀` (order 0), `i₁` (order 1) such that
BOTH `compressedEffect ctx.ω.matrix ctx.T k i₀ i₀ ≠ 0` AND
`compressedEffect ctx.ω.matrix ctx.T k i₁ i₁ ≠ 0` (even without assuming `hCross`). -/
theorem ctx_strict_exists_cross_order_coarrival (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (k i₀ i₁ : Label B), i₀.1 = 0 ∧ i₁.1 = 1 ∧
      compressedEffect ctx.ω.matrix ctx.T k i₀ i₀ ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T k i₁ i₁ ≠ 0 := by
  by_contra hNo
  push_neg at hNo
  let E (k : Label B) : BusMat B := compressedEffect ctx.ω.matrix ctx.T k
  have hEPSD (k : Label B) : (E k).PosSemidef :=
    compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T k
  have hSumE : ∑ k : Label B, E k = 1 :=
    sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1
  let K₀ : Finset (Label B) :=
    Finset.univ.filter fun k => ∃ i₀ : Label B, i₀.1 = 0 ∧ E k i₀ i₀ ≠ 0
  let K₁ : Finset (Label B) := Finset.univ \ K₀
  have hK₀_zero_ord1 : ∀ k ∈ K₀, ∀ i₁ j : Label B, i₁.1 = 1 → E k i₁ j = 0 := by
    intro k hk₀ i₁ j hi₁
    obtain ⟨i₀, hi₀, hne₀⟩ := (Finset.mem_filter.mp hk₀).2
    have hdiag : E k i₁ i₁ = 0 := hNo k i₀ i₁ hi₀ hi₁ hne₀
    exact posSemidef_row_zero_of_diag_zero (hEPSD k) hdiag j
  have hK₁_zero_ord0 : ∀ k ∈ K₁, ∀ i₀ j : Label B, i₀.1 = 0 → E k i₀ j = 0 := by
    intro k hk₁ i₀ j hi₀
    have hnot : k ∉ K₀ := (Finset.mem_sdiff.mp hk₁).2
    have hdiag : E k i₀ i₀ = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨i₀, hi₀, hne⟩⟩)
    exact posSemidef_row_zero_of_diag_zero (hEPSD k) hdiag j
  -- Extract real diagonal + H-coefficient for every E k.
  have hCol (k : Label B) :=
    ctx_strict_effects_collinear_H ctx H hH hd hn hk ctx.T ctx.hT_mem k
  let c (k : Label B) : ℝ := (hCol k).choose_spec.choose
  let d (k : Label B) : Label B → ℝ := (hCol k).choose
  have hEeq (k : Label B) :
      E k = Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • H :=
    (hCol k).choose_spec.choose_spec
  -- Pick a nonzero edge (u, v) of H; by hCross, u.1 = v.1.
  have hExEdge : ∃ u v : Label B, u ≠ v ∧ H u v ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply hn
    ext u v
    by_cases huv : u = v
    · subst huv; exact hd u
    · exact hAll u v huv
  obtain ⟨u, v, huv, hHuv⟩ := hExEdge
  have hSumC : ∑ k : Label B, (c k : ℂ) = 0 := by
    have h1 := congrFun (congrFun hSumE u) v
    simp only [Matrix.sum_apply, hEeq, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv,
      Matrix.smul_apply, smul_eq_mul, zero_add, Matrix.one_apply_ne huv, ← Finset.sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right hHuv
  have hPart : ∀ f : Label B → ℂ, ∑ k ∈ K₀, f k + ∑ k ∈ K₁, f k = ∑ k : Label B, f k := by
    intro f
    have hDisj : Disjoint K₀ K₁ := disjoint_sdiff_self_right
    have hUn : K₀ ∪ K₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ K₀)
    rw [← Finset.sum_union hDisj, hUn]
  have hSumC₀ : ∑ k ∈ K₀, (c k : ℂ) = 0 := by
    rcases (by decide : ∀ t : Qubit, t = 0 ∨ t = 1) u.1 with hu | hu
    · have hC1 : ∀ k ∈ K₁, (c k : ℂ) = 0 := by
        intro k hk₁
        have hz := hK₁_zero_ord0 k hk₁ u v hu
        rw [hEeq k, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add,
          Matrix.smul_apply, smul_eq_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_right hHuv
      have hTot := hPart (fun k => (c k : ℂ))
      rw [Finset.sum_eq_zero hC1, add_zero, hSumC] at hTot
      exact hTot
    · have hC0 : ∀ k ∈ K₀, (c k : ℂ) = 0 := by
        intro k hk₀
        have hz := hK₀_zero_ord1 k hk₀ u v hu
        rw [hEeq k, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add,
          Matrix.smul_apply, smul_eq_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_right hHuv
      exact Finset.sum_eq_zero hC0
  -- Hence ∑ k ∈ K₀, E k = orderProj 0 and ∑ k ∈ K₁, E k = orderProj 1!
  have hOrder0 : ∑ k ∈ K₀, E k = orderProj 0 := by
    ext i j
    simp only [Matrix.sum_apply, orderProj, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rcases (by decide : ∀ t : Qubit, t = 0 ∨ t = 1) i.1 with hi | hi
      · rw [if_pos rfl, if_pos hi]
        have hTot := hPart (fun k => E k i i)
        have hK1z : ∑ k ∈ K₁, E k i i = 0 :=
          Finset.sum_eq_zero fun k hk₁ => hK₁_zero_ord0 k hk₁ i i hi
        have h1 : ∑ k : Label B, E k i i = 1 := by
          simpa [Matrix.sum_apply] using congrFun (congrFun hSumE i) i
        rw [hK1z, add_zero, h1] at hTot
        exact hTot
      · rw [if_pos rfl, if_neg (by rw [hi]; decide)]
        exact Finset.sum_eq_zero fun k hk₀ => hK₀_zero_ord1 k hk₀ i i hi
    · rw [if_neg hij]
      simp_rw [hEeq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
        Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, hSumC₀, zero_mul]
  have hOrder1 : ∑ k ∈ K₁, E k = orderProj 1 := by
    have hDisj : Disjoint K₀ K₁ := disjoint_sdiff_self_right
    have hUn : K₀ ∪ K₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ K₀)
    have hSumMat : (∑ k ∈ K₀, E k) + (∑ k ∈ K₁, E k) = 1 := by
      rw [← Finset.sum_union hDisj, hUn, hSumE]
    have hOrdSum : (orderProj 0 : BusMat B) + orderProj 1 = 1 := by
      ext i j
      simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rcases (by decide : ∀ t : Qubit, t = 0 ∨ t = 1) i.1 with hi | hi <;> simp [hi]
      · simp [hij]
    rw [hOrder0] at hSumMat
    calc
      ∑ k ∈ K₁, E k = ((orderProj 0 : BusMat B) + ∑ k ∈ K₁, E k) - orderProj 0 := by abel
      _ = 1 - orderProj 0 := by rw [hSumMat]
      _ = ((orderProj 0 : BusMat B) + orderProj 1) - orderProj 0 := by rw [hOrdSum]
      _ = orderProj 1 := by abel
  -- Now exhibit a nonzero X in span(H, E_{ii}) orthogonal to all n effects E k!
  let L : (Option (Label B) → ℂ) →ₗ[ℂ] (Label B → ℂ) :=
    { toFun := fun coeff k =>
        coeff none * (E k * H).trace +
          ∑ i : Label B, coeff (some i) * (E k * Matrix.single i i 1).trace
      map_add' := fun f g => by
        ext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r f => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun x _ => by ring }
  have hDimLt : Module.finrank ℂ (Label B → ℂ) < Module.finrank ℂ (Option (Label B) → ℂ) := by
    simp [Fintype.card_option]
  have hKerNeBot : LinearMap.ker L ≠ ⊥ := by
    intro hBot
    have hInj : Function.Injective L := LinearMap.ker_eq_bot.mp hBot
    have hLe : Module.finrank ℂ (Option (Label B) → ℂ) ≤ Module.finrank ℂ (Label B → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective hInj
    omega
  obtain ⟨coeff, hMemKer, hCoeffNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  let X : BusMat B :=
    coeff none • H + ∑ i : Label B, coeff (some i) • Matrix.single i i (1 : ℂ)
  have hTraceE (k : Label B) : (E k * X).trace = 0 := by
    have hLk := congrFun (LinearMap.mem_ker.mp hMemKer) k
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, X, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum] using hLk
  have hInKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨hTraceE, fun ord => ?_⟩
    rcases (by decide : ∀ t : Qubit, t = 0 ∨ t = 1) ord with rfl | rfl
    · rw [← hOrder0, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun k _ => hTraceE k
    · rw [← hOrder1, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun k _ => hTraceE k
  obtain ⟨hXdiag, hXH⟩ := (hk X).mp hInKer
  have hCoeffSome (i : Label B) : coeff (some i) = 0 := by
    have hi := hXdiag i
    simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd i, mul_zero, zero_add,
      Matrix.sum_apply, Matrix.single_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [hji]
    · simp
  have hXeqH : X = coeff none • H := by
    simp [X, hCoeffSome]
  rw [hXeqH, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hXH
  have hCoeffNone : coeff none = 0 :=
    (mul_eq_zero.mp hXH).resolve_right (trace_hermitian_sq_ne_zero hH hn)
  apply hCoeffNe
  ext o
  cases o with
  | none => exact hCoeffNone
  | some i => exact hCoeffSome i

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets := env.constants.toList.filterMap fun (name, _) =>
    if (env.getModuleIdxFor? name).isNone then some name else none
  let collect : Lean.CollectAxioms.M Unit := targets.forM Lean.CollectAxioms.collect
  let (_, state) := (collect.run env).run {}
  let axioms := state.axioms.toList
  let extra := axioms.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  logInfo m!"CHECKED={targets.length} AXIOMS={axioms} EXTRA={extra}"
  unless extra.isEmpty do
    throwError m!"Unexpected axioms {extra}"
