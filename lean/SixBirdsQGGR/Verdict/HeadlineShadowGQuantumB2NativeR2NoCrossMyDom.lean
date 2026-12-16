import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

/-!
# Signed-Dual `M_y` Gram Splitting, `11/1000` Componentwise Domination Return, and
Unconditional `Tᴴ` Rank-1 Clique Rigidity for No-Cross `IG`/`GI`
(`ROUTE-B2-R2-IGGI-NOCROSS-SIGNED-DUAL-MY-DOMINATION`)

This module mechanizes three clean, unconditional, arbitrary-finite-bus (`{B : Type}`)
uniform theorems for `V2.V.ROWS.Q.2.IGGI_NOCROSS`:

1. **Exact Positive/Negative Gram Splitting of `M_y` & `11/1000` Domination Return (§1):**
   Using `compressedMatterEffect ctx O` and Module #100's Sanpera–Tarrach–Vidal theorem
   (`two_qubit_partialTranspose_at_most_one_neg_eigenvalue`), we split `(|y⟩⟨y|)^Γ = ptPosPart y - ptNegPart y`
   with `ptPosPart y ⪰ 0`, `ptNegPart y ⪰ 0`, and `rank(ptNegPart y) ≤ 1`, yielding
   `mediatorMatrix ctx H y = mediatorMatrixPos ctx y - mediatorMatrixNeg ctx y`
   where BOTH `mediatorMatrixPos ctx y` and `mediatorMatrixNeg ctx y` are PSD,
   component-block-diagonal across `GraphComp H hH`, and sign-sector-block-diagonal across `f i ≠ f j`.
   We return BOTH exact componentwise Gram domination (`M_y^-|_c ⪯ M_y^+|_c` → `not_gie_of_ppt`)
   AND relaxed `11/1000` componentwise Gram domination (`M_y^-|_c ⪯ (11/1000) I_c + M_y^+|_c`
   → direct `not_gie_of_posSemidef_add_margin` via Module #100).

2. **Unconditional `ctx.Tᴴ` Rank-1 Clique Rigidity Impossibility (§2):**
   `ctx_no_strict_nocross_of_output_uniform_factored_T` proves `False` for EVERY Strict B2
   no-cross `QuantumContext B` whose terminal has output-uniform factored form
   `matterBlock ctx.T r k = V r k • (Wout * U k)` — with completely arbitrary entangling
   output unitary `Wout : Matter` (e.g. Codex's `CZ_{AB} * R_A(3/5, 4/5)`), arbitrary
   non-permutation mediator unitary `V`, arbitrary input-controlled `U k`, ZERO clock-rank
   hypotheses, ZERO `hCompare`, and ZERO individual-letter hypotheses (completely invariant
   under arbitrary word refactorizations such as `(p g pᴴ)(q g qᴴ)`!).

3. **Unconditional `ctx.Tᴴ * ctx.D ^ s` Non-Edge Pullback Annihilation (§3):**
   For arbitrary non-factored `ctx.T`, proves `ctx.Tᴴ * ctx.D ^ s ∈ ctx.G` and exact matter
   and population pullback annihilation on every non-edge `H r_a r_b = 0` (covering both
   cross-order pairs via `hCross` and cross-sign pairs via Module #100's
   `ctx_strict_H_zero_across_sign_sectors`), exposing the exact clock-orbit law for the
   remaining non-factored class.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMyDom

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossBlock
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private strict_phase_not_diagonal from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: `compressedMatterEffect`, Positive/Negative Gram Splitting of `M_y`,
and Relaxed `11/1000` Componentwise Gram Domination Return -/

/-- Pullback of any terminal matter observable `O : Matter` to the mediator:
`(compressedMatterEffect ctx O) i j = Tr(O * terminalMatter ctx (E_{j, i}))`. -/
def compressedMatterEffect (ctx : QuantumContext B) (O : Matter) : BusMat B :=
  fun i j => ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
    (ctx.Tᴴ * (O ⊗ₖ (1 : BusMat B)) * ctx.T) (q, i) (p, j)

omit [Nonempty B] in
private theorem partialTranspose_involutive (A : Matter) :
    Classification.partialTranspose (Classification.partialTranspose A) = A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [Nonempty B] in
private theorem trace_mul_partialTranspose (A C : Matter) :
    (Classification.partialTranspose A * C).trace =
      (A * Classification.partialTranspose C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Classification.partialTranspose,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_comm]

/-- Exact Hilbert–Schmidt duality pairing:
`Tr(compressedMatterEffect ctx O * X) = Tr(O * terminalMatter ctx X)` for every `O, X`. -/
theorem trace_compressedMatterEffect_mul (ctx : QuantumContext B) (O : Matter) (X : BusMat B) :
    (compressedMatterEffect ctx O * X).trace = (O * terminalMatter ctx X).trace := by
  let A : Gate B := ctx.Tᴴ * (O ⊗ₖ (1 : BusMat B)) * ctx.T
  have hL : (compressedMatterEffect ctx O * X).trace = (A * (ctx.ω.matrix ⊗ₖ X)).trace := by
    change (∑ i : Label B, ∑ j : Label B,
        (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * A (q, i) (p, j)) * X j i) =
      ∑ r : Whole (Label B), ∑ s : Whole (Label B), A r s * (ctx.ω.matrix ⊗ₖ X) s r
    have hRHS : (∑ r : Whole (Label B), ∑ s : Whole (Label B), A r s * (ctx.ω.matrix ⊗ₖ X) s r) =
        ∑ q : Path, ∑ i : Label B, ∑ p : Path, ∑ j : Label B,
          A (q, i) (p, j) * (ctx.ω.matrix p q * X j i) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      rfl
    rw [hRHS]
    simp_rw [Finset.sum_mul]
    calc
      ∑ i : Label B, ∑ j : Label B, ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q * A (q, i) (p, j) * X j i
          = ∑ i : Label B, ∑ p : Path, ∑ q : Path, ∑ j : Label B,
              ctx.ω.matrix p q * A (q, i) (p, j) * X j i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ i : Label B, ∑ q : Path, ∑ p : Path, ∑ j : Label B,
            ctx.ω.matrix p q * A (q, i) (p, j) * X j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ q : Path, ∑ i : Label B, ∑ p : Path, ∑ j : Label B,
            A (q, i) (p, j) * (ctx.ω.matrix p q * X j i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  have hMid : (A * (ctx.ω.matrix ⊗ₖ X)).trace =
      ((O ⊗ₖ (1 : BusMat B)) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
    dsimp only [A]
    calc
      (ctx.Tᴴ * (O ⊗ₖ (1 : BusMat B)) * ctx.T * (ctx.ω.matrix ⊗ₖ X)).trace
          = ((O ⊗ₖ (1 : BusMat B)) * ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((O ⊗ₖ (1 : BusMat B)) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hL, hMid]
  let M : Gate B := ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ
  have hLHS : ((O ⊗ₖ (1 : BusMat B)) * M).trace =
      ∑ p : Path, ∑ k : Label B, ∑ q : Path, ∑ l : Label B,
        (O p q * (1 : BusMat B) k l) * M (q, l) (p, k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  have hRHS : (O * partialTraceRight M).trace =
      ∑ p : Path, ∑ q : Path, ∑ k : Label B, O p q * M (q, k) (p, k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Finset.mul_sum]
  change ((O ⊗ₖ (1 : BusMat B)) * M).trace = (O * partialTraceRight M).trace
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Matrix.one_apply_ne (Ne.symm hlk)]
  · simp

/-- `compressedMatterEffect ctx O` is Hermitian whenever `O` is Hermitian. -/
theorem compressedMatterEffect_isHermitian (ctx : QuantumContext B)
    {O : Matter} (hO : O.IsHermitian) :
    (compressedMatterEffect ctx O).IsHermitian := by
  let A : Gate B := ctx.Tᴴ * (O ⊗ₖ (1 : BusMat B)) * ctx.T
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hK : (O ⊗ₖ (1 : BusMat B))ᴴ = O ⊗ₖ (1 : BusMat B) := by
      rw [Matrix.conjTranspose_kronecker, hO.eq, Matrix.conjTranspose_one]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, compressedMatterEffect, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hω_eq : star (ctx.ω.matrix q p) = ctx.ω.matrix p q := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ctx.ω.positive.isHermitian.eq p) q
  have hA_eq : star (A (p, j) (q, i)) = A (q, i) (p, j) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq (q, i)) (p, j)
  change star (ctx.ω.matrix q p) * star (A (p, j) (q, i)) = ctx.ω.matrix p q * A (q, i) (p, j)
  rw [hA_eq, hω_eq]

/-- `compressedMatterEffect ctx O` is PSD whenever `O` is PSD. -/
theorem compressedMatterEffect_posSemidef (ctx : QuantumContext B)
    {O : Matter} (hO : O.PosSemidef) :
    (compressedMatterEffect ctx O).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨compressedMatterEffect_isHermitian ctx hO.isHermitian, fun x => ?_⟩
  let X : BusMat B := Matrix.vecMulVec x (star x)
  have hQuad : star x ⬝ᵥ (compressedMatterEffect ctx O).mulVec x =
      (compressedMatterEffect ctx O * X).trace := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, X, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hQuad, trace_compressedMatterEffect_mul]
  have hMatPSD : (terminalMatter ctx X).PosSemidef := by
    have hWhole : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).PosSemidef :=
      (ctx.ω.positive.kronecker (Matrix.posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same ctx.T
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian]
      ext p q
      simp only [terminalMatter, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrFun (congrFun hWhole.isHermitian.eq (p, k)) (q, k)
    · have hSum : star v ⬝ᵥ (terminalMatter ctx X).mulVec v =
          ∑ k : Label B, star (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) ⬝ᵥ
            (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).mulVec
              (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) := by
        let W : Gate B := ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ
        have hL1 : star v ⬝ᵥ (terminalMatter ctx X).mulVec v =
            ∑ p : Path, ∑ q : Path, ∑ k : Label B, star (v p) * (W (p, k) (q, k) * v q) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, terminalMatter, partialTraceRight,
            Finset.mul_sum, Finset.sum_mul, W]
        have hR1 (k : Label B) :
            star (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) ⬝ᵥ
              W.mulVec (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) =
            ∑ p : Path, ∑ q : Path, star (v p) * (W (p, k) (q, k) * v q) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte]
            · intro l _ hlk; simp [hlk]
            · simp
          · intro l _ hlk; simp [hlk]
          · simp
        rw [hL1]
        calc
          ∑ p : Path, ∑ q : Path, ∑ k : Label B, star (v p) * (W (p, k) (q, k) * v q)
              = ∑ p : Path, ∑ k : Label B, ∑ q : Path, star (v p) * (W (p, k) (q, k) * v q) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ k : Label B, ∑ p : Path, ∑ q : Path, star (v p) * (W (p, k) (q, k) * v q) :=
                Finset.sum_comm
          _ = ∑ k : Label B, star (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) ⬝ᵥ
                W.mulVec (fun r : Whole (Label B) => if r.2 = k then v r.1 else 0) :=
                Finset.sum_congr rfl fun k _ => (hR1 k).symm
      rw [hSum]
      exact Finset.sum_nonneg fun k _ =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hWhole).2 _
  -- `Tr(O * M) ≥ 0` for PSD `O, M` via `CFC.sqrt`:
  have hONonneg : (0 : Matter) ≤ O := Matrix.nonneg_iff_posSemidef.mpr hO
  have hSq : CFC.sqrt O * CFC.sqrt O = O := CFC.sqrt_mul_sqrt_self O hONonneg
  have hSqrtPos : (CFC.sqrt O).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg O)
  have hConj : (CFC.sqrt O * terminalMatter ctx X * CFC.sqrt O).PosSemidef := by
    have hEq : CFC.sqrt O * terminalMatter ctx X * CFC.sqrt O =
        CFC.sqrt O * terminalMatter ctx X * (CFC.sqrt O)ᴴ := by
      rw [hSqrtPos.isHermitian.eq]
    rw [hEq]
    exact hMatPSD.mul_mul_conjTranspose_same (CFC.sqrt O)
  have hTrEq : (O * terminalMatter ctx X).trace =
      (CFC.sqrt O * terminalMatter ctx X * CFC.sqrt O).trace := by
    conv_lhs => rw [← hSq, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hTrEq]
  exact hConj.trace_nonneg

/-- `compressedMatterEffect` is linear in `O` (subtraction form). -/
theorem compressedMatterEffect_sub (ctx : QuantumContext B) (O₁ O₂ : Matter) :
    compressedMatterEffect ctx (O₁ - O₂) =
      compressedMatterEffect ctx O₁ - compressedMatterEffect ctx O₂ := by
  have hK : (O₁ - O₂) ⊗ₖ (1 : BusMat B) = O₁ ⊗ₖ (1 : BusMat B) - O₂ ⊗ₖ (1 : BusMat B) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kroneckerMap_apply, sub_mul]
  ext i j
  simp only [compressedMatterEffect, hK, Matrix.sub_mul, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib]

/-- Under Strict B2 kernel `hk`, `compressedMatterEffect ctx O` vanishes on every non-edge
`H i j = 0` (`i ≠ j`), hence is block-diagonal across `GraphComp H hH`. -/
theorem compressedMatterEffect_zero_of_nonedge (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (O : Matter) (i j : Label B) (hij : i ≠ j) (he : H i j = 0) :
    compressedMatterEffect ctx O i j = 0 := by
  have hAnn := (ctx_strict_nonedge_unit_ann ctx H hH hk j i hij.symm
    (star_eq_zero.mp ((hH.apply i j).trans he))).2.2 ctx.T ctx.hT_mem |>.1
  have hPair := trace_compressedMatterEffect_mul ctx O (Matrix.single j i 1)
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hPair
  change compressedMatterEffect ctx O i j = (O * partialTraceRight
    (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i 1) * ctx.Tᴴ)).trace at hPair
  rw [hPair, hAnn, Matrix.mul_zero, Matrix.trace_zero]

/-- **Exact Pullback Identification of `mediatorMatrix ctx H y`:**
For every Strict B2 `QuantumContext B` and every matter vector `y : Path → ℂ`,
`mediatorMatrix ctx H y = compressedMatterEffect ctx (Classification.partialTranspose (Matrix.vecMulVec y (star y)))`. -/
theorem mediatorMatrix_eq_compressedMatterEffect_pt (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) :
    mediatorMatrix ctx H y =
      compressedMatterEffect ctx (Classification.partialTranspose (Matrix.vecMulVec y (star y))) := by
  let Py : Matter := Matrix.vecMulVec y (star y)
  ext i j
  have hPair := trace_compressedMatterEffect_mul ctx
    (Classification.partialTranspose Py) (Matrix.single j i 1)
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hPair
  rw [hPair, trace_mul_partialTranspose]
  change mediatorMatrix ctx H y i j = (Py * terminalPT ctx (Matrix.single j i 1)).trace
  have hQuadTr (A : Matter) : (Py * A).trace = star y ⬝ᵥ A.mulVec y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Py, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hQuadTr, ctx_strict_terminalPT_decomp ctx H hH hd hn hk (Matrix.single j i 1)]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  by_cases hij : i = j
  · subst hij
    have hSum : (∑ k : Label B, (Matrix.single i i (1 : ℂ) : BusMat B) k k •
        terminalPT ctx (Matrix.single k k 1)) = terminalPT ctx (Matrix.single i i 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    rw [hSum, hd i, zero_mul, add_zero]
    simp [mediatorMatrix, hd i]
  · have hSum0 : (∑ k : Label B, (Matrix.single j i (1 : ℂ) : BusMat B) k k •
        terminalPT ctx (Matrix.single k k 1)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hNot : ¬ (j = k ∧ i = k) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
        simp [hNot]
    rw [hSum0, Matrix.zero_mulVec, dotProduct_zero, zero_add]
    simp [mediatorMatrix, Matrix.diagonal_apply_ne _ hij, mul_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rankOne_pt_isHermitian (y : Path → ℂ) :
    (Classification.partialTranspose (Matrix.vecMulVec y (star y))).IsHermitian := by
  have hH : (Matrix.vecMulVec y (star y)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star y).isHermitian
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have h := congrFun (congrFun hH.eq (a1, b2)) (a2, b1)
  simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h

/-- Spectral positive part `P_+(y) ⪰ 0` of `(|y⟩⟨y|)^Γ`. -/
def ptPosPart (y : Path → ℂ) : Matter :=
  let hH := rankOne_pt_isHermitian y
  (hH.eigenvectorUnitary : Matter) *
    Matrix.diagonal (fun k : Path => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matter)ᴴ

/-- Spectral negative part `P_-(y) ⪰ 0` of `(|y⟩⟨y|)^Γ` (rank `≤ 1` by Sanpera–Tarrach–Vidal!). -/
def ptNegPart (y : Path → ℂ) : Matter :=
  let hH := rankOne_pt_isHermitian y
  (hH.eigenvectorUnitary : Matter) *
    Matrix.diagonal (fun k : Path => ((max (-(hH.eigenvalues k)) 0 : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matter)ᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem ptPosPart_posSemidef (y : Path → ℂ) : (ptPosPart y).PosSemidef := by
  let hH := rankOne_pt_isHermitian y
  have hD : (Matrix.diagonal (fun k : Path => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast le_max_right (hH.eigenvalues k) 0
  simpa only [ptPosPart, Matrix.conjTranspose_conjTranspose] using
    hD.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matter)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem ptNegPart_posSemidef (y : Path → ℂ) : (ptNegPart y).PosSemidef := by
  let hH := rankOne_pt_isHermitian y
  have hD : (Matrix.diagonal (fun k : Path => ((max (-(hH.eigenvalues k)) 0 : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast le_max_right (-(hH.eigenvalues k)) 0
  simpa only [ptNegPart, Matrix.conjTranspose_conjTranspose] using
    hD.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matter)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem ptPosPart_sub_ptNegPart (y : Path → ℂ) :
    ptPosPart y - ptNegPart y = Classification.partialTranspose (Matrix.vecMulVec y (star y)) := by
  let hH := rankOne_pt_isHermitian y
  let U : Matter := hH.eigenvectorUnitary
  have hSpec : Classification.partialTranspose (Matrix.vecMulVec y (star y)) =
      U * Matrix.diagonal (fun k : Path => (hH.eigenvalues k : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  rw [hSpec]
  dsimp only [ptPosPart, ptNegPart]
  change U * Matrix.diagonal (fun k : Path => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ -
      U * Matrix.diagonal (fun k : Path => ((max (-(hH.eigenvalues k)) 0 : ℝ) : ℂ)) * Uᴴ = _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    have hR : max (hH.eigenvalues a) 0 - max (-(hH.eigenvalues a)) 0 = hH.eigenvalues a := by
      rcases le_total (hH.eigenvalues a) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    exact_mod_cast hR
  · simp [hab]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Rank-`≤ 1` Certification of `ptNegPart y`:**
By Module #100's Sanpera–Tarrach–Vidal theorem (`two_qubit_partialTranspose_at_most_one_neg_eigenvalue`),
at most ONE eigenvalue of `(|y⟩⟨y|)^Γ` is strictly negative. -/
theorem ptNegPart_at_most_one_nonzero_eigenvalue (y : Path → ℂ) (p q : Path)
    (hp : max (-((rankOne_pt_isHermitian y).eigenvalues p)) 0 ≠ 0)
    (hq : max (-((rankOne_pt_isHermitian y).eigenvalues q)) 0 ≠ 0) :
    p = q := by
  have hpNeg : (rankOne_pt_isHermitian y).eigenvalues p < 0 := by
    by_contra hge
    push_neg at hge
    exact hp (max_eq_right (by linarith))
  have hqNeg : (rankOne_pt_isHermitian y).eigenvalues q < 0 := by
    by_contra hge
    push_neg at hge
    exact hq (max_eq_right (by linarith))
  exact two_qubit_partialTranspose_at_most_one_neg_eigenvalue
    (Matrix.vecMulVec y (star y)) (Matrix.posSemidef_vecMulVec_self_star y)
    (rankOne_pt_isHermitian y) p q hpNeg hqNeg

/-- Positive Gram half `M_y^+ := compressedMatterEffect ctx (ptPosPart y) ⪰ 0`. -/
def mediatorMatrixPos (ctx : QuantumContext B) (y : Path → ℂ) : BusMat B :=
  compressedMatterEffect ctx (ptPosPart y)

/-- Negative Gram half `M_y^- := compressedMatterEffect ctx (ptNegPart y) ⪰ 0`. -/
def mediatorMatrixNeg (ctx : QuantumContext B) (y : Path → ℂ) : BusMat B :=
  compressedMatterEffect ctx (ptNegPart y)

/-- Component restriction `M_y^+|_c`. -/
def mediatorMatrixPosComp (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (y : Path → ℂ) (c : GraphComp H hH) :
    CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
  (mediatorMatrixPos ctx y).submatrix Subtype.val Subtype.val

/-- Component restriction `M_y^-|_c`. -/
def mediatorMatrixNegComp (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (y : Path → ℂ) (c : GraphComp H hH) :
    CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
  (mediatorMatrixNeg ctx y).submatrix Subtype.val Subtype.val

/-- `M_y^+ ⪰ 0`. -/
theorem mediatorMatrixPos_posSemidef (ctx : QuantumContext B) (y : Path → ℂ) :
    (mediatorMatrixPos ctx y).PosSemidef :=
  compressedMatterEffect_posSemidef ctx (ptPosPart_posSemidef y)

/-- `M_y^- ⪰ 0`. -/
theorem mediatorMatrixNeg_posSemidef (ctx : QuantumContext B) (y : Path → ℂ) :
    (mediatorMatrixNeg ctx y).PosSemidef :=
  compressedMatterEffect_posSemidef ctx (ptNegPart_posSemidef y)

/-- **Exact Positive/Negative Gram Splitting of `M_y` (`M_y = M_y^+ - M_y^-`):** -/
theorem mediatorMatrix_eq_pos_sub_neg (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) :
    mediatorMatrix ctx H y = mediatorMatrixPos ctx y - mediatorMatrixNeg ctx y := by
  rw [mediatorMatrix_eq_compressedMatterEffect_pt ctx H hH hd hn hk y,
    ← ptPosPart_sub_ptNegPart y, compressedMatterEffect_sub]
  rfl

/-- **Exact Componentwise Gram Domination Equivalence:**
`M_y|_c ⪰ 0` if and only if `M_y^+|_c - M_y^-|_c ⪰ 0`. -/
theorem mediatorMatrixComp_posSemidef_iff_gramDom (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) (c : GraphComp H hH) :
    (mediatorMatrixComp ctx H hH y c).PosSemidef ↔
      (mediatorMatrixPosComp ctx H hH y c - mediatorMatrixNegComp ctx H hH y c).PosSemidef := by
  have hEq : mediatorMatrixComp ctx H hH y c =
      mediatorMatrixPosComp ctx H hH y c - mediatorMatrixNegComp ctx H hH y c := by
    ext i j
    simp only [mediatorMatrixComp, mediatorMatrixPosComp, mediatorMatrixNegComp,
      Matrix.submatrix_apply, Matrix.sub_apply]
    rw [mediatorMatrix_eq_pos_sub_neg ctx H hH hd hn hk y, Matrix.sub_apply]
  rw [hEq]

/-- **Componentwise Block-Diagonal Decoupling of the `11/1000`-Shifted Margin Pencil:** -/
theorem shiftedMarginPencil_posSemidef_iff_components (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) :
    (shiftedMarginPencil ctx H y).PosSemidef ↔
      ∀ c : GraphComp H hH,
        ((11 / 1000 : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
            {i : Label B // compOf H hH i = c}) +
          mediatorMatrixPosComp ctx H hH y c -
          mediatorMatrixNegComp ctx H hH y c).PosSemidef := by
  let M := shiftedMarginPencil ctx H y
  have hMH : M.IsHermitian := shiftedMarginPencil_isHermitian ctx H hH y
  have hSubEq (c : GraphComp H hH) :
      M.submatrix (Subtype.val : {i : Label B // compOf H hH i = c} → Label B) Subtype.val =
        (11 / 1000 : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
            {i : Label B // compOf H hH i = c}) +
          mediatorMatrixPosComp ctx H hH y c -
          mediatorMatrixNegComp ctx H hH y c := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [M, shiftedMarginPencil, mediatorMatrixPosComp, mediatorMatrixNegComp,
      Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mediatorMatrix_eq_pos_sub_neg ctx H hH hd hn hk y, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij; simp [add_sub_assoc]
    · have hne : (⟨i, hi⟩ : {k : Label B // compOf H hH k = c}) ≠ ⟨j, hj⟩ :=
        fun h => hij (congrArg Subtype.val h)
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
  have hBlockZero (i j : Label B) (hne : compOf H hH i ≠ compOf H hH j) : M i j = 0 := by
    have hij : i ≠ j := fun h => hne (congrArg _ h)
    have hHij : H i j = 0 := by
      by_contra h0
      exact hne ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, h0⟩))
    simp [M, shiftedMarginPencil, mediatorMatrix, Matrix.one_apply_ne hij,
      Matrix.diagonal_apply_ne _ hij, hHij]
  constructor
  · intro hPos c
    rw [← hSubEq c]
    exact hPos.submatrix Subtype.val
  · intro hComp
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMH, fun x => ?_⟩
    have hSplit :
        star x ⬝ᵥ M.mulVec x =
          ∑ c : GraphComp H hH,
            star (fun i : {i : Label B // compOf H hH i = c} => x i.1) ⬝ᵥ
              (M.submatrix Subtype.val Subtype.val).mulVec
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
            (M.submatrix Subtype.val Subtype.val).mulVec
              (fun i : {i : Label B // compOf H hH i = c} => x i.1) =
            ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c),
              ∑ j : Label B,
                if compOf H hH i = compOf H hH j then star (x i) * M i j * x j else 0 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, Finset.mul_sum]
        have hSub (g : Label B → ℂ) :
            (∑ a : {i : Label B // compOf H hH i = c}, g a.1) =
              ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c), g i := by
          exact (Finset.sum_subtype (Finset.univ.filter (fun i : Label B => compOf H hH i = c))
            (fun _ => by simp) g).symm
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
    exact Finset.sum_nonneg fun c _ => by
      have hPc : (M.submatrix (Subtype.val : {i : Label B // compOf H hH i = c} → Label B) Subtype.val).PosSemidef := by
        rw [hSubEq c]; exact hComp c
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPc).2 _

/-- **Direct Non-Strict `11/1000` Componentwise Gram-Domination Return (`M_y^-|_c ⪯ (11/1000) I_c + M_y^+|_c → ¬ GIE+`):**
Generalizes `NoCrossUniformPPT.lean:437` to allow the full native `11/1000` slack on every
component Gram domination inequality, returning directly via Module #100's Sanpera–Tarrach–Vidal
negative-part lemma and `HeadlineShadowGDecision.not_gie_of_posSemidef_add_margin`. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_gramDom_margin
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
          (∀ (y : Path → ℂ), (∑ p : Path, star (y p) * y p = 1) →
            ∀ c : GraphComp H hH,
              ((11 / 1000 : ℂ) • (1 : CMatrix {i : Label (Fin rest) // compOf H hH i = c}
                  {i : Label (Fin rest) // compOf H hH i = c}) +
                mediatorMatrixPosComp ctx H hH y c -
                mediatorMatrixNegComp ctx H hH y c).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hOrder, hω, hWord, hCirc, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hDom⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
  have hOutEq : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix := hOut.symm
  have hRoutPos : (terminalMatter ctx ρ.matrix).PosSemidef := by
    have h1 := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.positive
    rwa [hOutEq] at h1
  have hQuadBound : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      -(11 / 1000 : ℝ) ≤
        (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re := by
    intro v hvUnit
    have hMPos : (shiftedMarginPencil ctx H v).PosSemidef :=
      (shiftedMarginPencil_posSemidef_iff_components ctx H hH hd hn hk v).mpr (hDom v hvUnit)
    have hTrNonneg : 0 ≤ (shiftedMarginPencil ctx H v * ρ.matrix).trace.re := by
      have hρNonneg : (0 : BusMat (Fin rest)) ≤ ρ.matrix := Matrix.nonneg_iff_posSemidef.mpr ρ.positive
      have hSq : CFC.sqrt ρ.matrix * CFC.sqrt ρ.matrix = ρ.matrix :=
        CFC.sqrt_mul_sqrt_self ρ.matrix hρNonneg
      have hSqrtPos : (CFC.sqrt ρ.matrix).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)
      have hConj : (CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix).PosSemidef := by
        have hEq : CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix =
            CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * (CFC.sqrt ρ.matrix)ᴴ := by
          rw [hSqrtPos.isHermitian.eq]
        rw [hEq]
        exact hMPos.mul_mul_conjTranspose_same (CFC.sqrt ρ.matrix)
      have hTrEq : (shiftedMarginPencil ctx H v * ρ.matrix).trace =
          (CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix).trace := by
        conv_lhs => rw [← hSq, ← Matrix.mul_assoc]
        rw [Matrix.trace_mul_cycle]
      rw [hTrEq]
      exact (Complex.nonneg_iff.mp hConj.trace_nonneg).1
    have hPair := congrArg Complex.re (ctx_shifted_quadForm_eq_trace_pencil ctx H hH hd hn hk ρ v)
    rw [Complex.add_re] at hPair
    have hRe11 : ((11 / 1000 : ℂ)).re = (11 / 1000 : ℝ) := by norm_num
    rw [hRe11] at hPair
    change (11 / 1000 : ℝ) +
      (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re =
      (shiftedMarginPencil ctx H v * ρ.matrix).trace.re at hPair
    linarith
  obtain ⟨E, hEPos, hAEPos, hTrE⟩ :=
    two_qubit_partialTranspose_neg_part_le_of_quadForm_bound
      (terminalMatter ctx ρ.matrix) hRoutPos (11 / 1000 : ℝ) (by norm_num) hQuadBound
  apply not_gie_of_posSemidef_add_margin m E hEPos
  · rwa [hOutEq]
  · exact hTrE

/-! ## Section 2: Unconditional `ctx.Tᴴ` Rank-1 Clique Rigidity Impossibility
for ALL Output-Uniform Factored Terminals (`T_{r,k} = V_{r,k} • (W_out * U_k)`) -/

/-- Exact adjoint compressed effect for an output-uniform factored terminal:
`compressedEffect ctx.ω.matrix ctx.Tᴴ k i j = V i k * star (V j k)` (rank-1 outer product of
column `k` of `V` — BOTH arbitrary entangling `Wout` AND `U k` cancel identically!). -/
theorem compressedEffect_Tadj_of_output_uniform_factored (ctx : QuantumContext B)
    (Wout : Matter) (hWout : Woutᴴ * Wout = 1)
    (V : BusMat B) (U : Label B → Matter) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hFact : ∀ r k, matterBlock ctx.T r k = V r k • (Wout * U k))
    (k i j : Label B) :
    compressedEffect ctx.ω.matrix ctx.Tᴴ k i j = V i k * star (V j k) := by
  rw [population_block_trace]
  have hBlk (r : Label B) : matterBlock ctx.Tᴴ k r = star (V r k) • (Wout * U k)ᴴ := by
    have hAdjBlk : matterBlock ctx.Tᴴ k r = (matterBlock ctx.T r k)ᴴ := by
      ext p q; rfl
    rw [hAdjBlk, hFact r k, Matrix.conjTranspose_smul]
  rw [hBlk i, hBlk j, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star]
  have hUnit : (Wout * U k) * (Wout * U k)ᴴ = 1 := by
    have hWout' : Wout * Woutᴴ = 1 := mul_eq_one_comm.mp hWout
    have hUk' : U k * (U k)ᴴ = 1 := mul_eq_one_comm.mp (hU k)
    calc
      (Wout * U k) * (Wout * U k)ᴴ = Wout * (U k * (U k)ᴴ) * Woutᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Wout * Woutᴴ := by rw [hUk', Matrix.mul_one]
      _ = 1 := hWout'
  have hMul : (V i k • (Wout * U k)) * (star (V j k) • (Wout * U k)ᴴ) =
      (V i k * star (V j k)) • (1 : Matter) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUnit]
  calc
    (star (V j k) • (Wout * U k)ᴴ * ctx.ω.matrix * (V i k • (Wout * U k))).trace
        = (ctx.ω.matrix * ((V i k • (Wout * U k)) * (star (V j k) • (Wout * U k)ᴴ))).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (ctx.ω.matrix * ((V i k * star (V j k)) • (1 : Matter))).trace := by rw [hMul]
    _ = V i k * star (V j k) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one]

/-- **Unconditional `ctx.Tᴴ` Rank-1 Clique Rigidity Impossibility (All Finite Nonempty Buses `B`):**
In ANY Strict B2 `QuantumContext B` with no-cross phase `H` (`hCross`), NO output-uniform
factored terminal `matterBlock ctx.T r k = V r k • (Wout * U k)` can exist — even with
completely arbitrary entangling `Wout : Matter` (e.g. Codex's `CZ_{AB} * R_A(3/5, 4/5)`),
arbitrary non-permutation `V`, arbitrary `U k`, ZERO clock-rank hypotheses, ZERO `hCompare`,
and ZERO individual-letter hypotheses (completely invariant under letter refactorization!). -/
theorem ctx_no_strict_nocross_of_output_uniform_factored_T (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (Wout : Matter) (hWout : Woutᴴ * Wout = 1)
    (V : BusMat B) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (U : Label B → Matter) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hFact : ∀ r k, matterBlock ctx.T r k = V r k • (Wout * U k)) :
    False := by
  have hTadj : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
  have hCol (k : Label B) := ctx_strict_effects_collinear_H ctx H hH hd hn hk ctx.Tᴴ hTadj k
  let c : Label B → ℝ := fun k => (hCol k).choose_spec.choose
  have hOff (k i j : Label B) (hij : i ≠ j) :
      V i k * star (V j k) = (c k : ℂ) * H i j := by
    have hE := (hCol k).choose_spec.choose_spec
    have hEntry := congrFun (congrFun hE i) j
    rw [compressedEffect_Tadj_of_output_uniform_factored ctx Wout hWout V U hU hFact k i j,
      Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
      Matrix.smul_apply, smul_eq_mul] at hEntry
    exact hEntry
  -- Case 1: `c k = 0` for all `k` ⇒ every column of `V` has support size 1 ⇒ `V` is monomial ⇒ `IsDiagonalB1`!
  by_cases hAllZero : ∀ k : Label B, c k = 0
  · apply strict_phase_not_diagonal ctx H hd hn hk
    apply ctx_strict_isDiagonalB1_of_monomial_T ctx
    intro r i j hij
    by_cases hri : V r i = 0
    · left; intro p q
      have h := congrFun (congrFun (hFact r i) p) q
      simpa [matterBlock, hri] using h
    · right
      have hrj : V r j = 0 := by
        by_contra hne
        have hOrth : (Vᴴ * V) i j = 0 := by
          simpa [Matrix.one_apply_ne hij] using congrFun (congrFun hVl i) j
        have hSingle : (Vᴴ * V) i j = star (V r i) * V r j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · simp [Matrix.conjTranspose_apply]
          · intro s _ hsr
            have h0 := hOff i s r hsr
            rw [hAllZero i, Complex.ofReal_zero, zero_mul] at h0
            have hsi : V s i = 0 := (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hri)
            simp [Matrix.conjTranspose_apply, hsi]
          · simp
        rw [hSingle] at hOrth
        exact (mul_eq_zero.mp hOrth).elim (star_ne_zero.mpr hri) hne
      intro p q
      have h := congrFun (congrFun (hFact r j) p) q
      simpa [matterBlock, hrj] using h
  · -- Case 2: there exists `k₀` with `c k₀ ≠ 0`.
    push_neg at hAllZero
    obtain ⟨k₀, hk₀⟩ := hAllZero
    let S_H : Finset (Label B) := Finset.univ.filter fun r => ∃ s : Label B, s ≠ r ∧ H r s ≠ 0
    let K_H : Finset (Label B) := Finset.univ.filter fun k => c k ≠ 0
    have hActiveMem (k : Label B) (hkc : c k ≠ 0) (r : Label B) :
        V r k ≠ 0 ↔ r ∈ S_H := by
      constructor
      · intro hVrk
        simp only [S_H, Finset.mem_filter, Finset.mem_univ, true_and]
        -- Pick any edge `a ≠ b` of `H`; since `c k ≠ 0`, `V a k * star (V b k) ≠ 0`, hence `a, b` have `V ≠ 0`
        have hExEdge : ∃ a b : Label B, a ≠ b ∧ H a b ≠ 0 := by
          by_contra hNo
          push_neg at hNo
          apply hn; ext a b
          by_cases hab : a = b
          · subst hab; exact hd a
          · exact hNo a b hab
        obtain ⟨a, b, hab, hHab⟩ := hExEdge
        have hNz : V a k * star (V b k) ≠ 0 := by
          rw [hOff k a b hab]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hkc) hHab
        have hVak : V a k ≠ 0 := (mul_ne_zero_iff.mp hNz).1
        have hVbk : V b k ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp hNz).2
        by_cases hra : r = a
        · subst hra; exact ⟨b, hab.symm, hHab⟩
        · refine ⟨a, Ne.symm hra, ?_⟩
          intro h0
          have hProd := hOff k r a hra
          rw [h0, mul_zero] at hProd
          exact mul_ne_zero hVrk (star_ne_zero.mpr hVak) hProd
      · intro hr
        obtain ⟨s, hsr, hHrs⟩ := (Finset.mem_filter.mp hr).2
        have hNz : V r k * star (V s k) ≠ 0 := by
          rw [hOff k r s hsr.symm]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hkc) hHrs
        exact (mul_ne_zero_iff.mp hNz).1
    have hClique (a b : Label B) (ha : a ∈ S_H) (hb : b ∈ S_H) (hab : a ≠ b) :
        H a b ≠ 0 := by
      have hVa : V a k₀ ≠ 0 := (hActiveMem k₀ hk₀ a).mpr ha
      have hVb : V b k₀ ≠ 0 := (hActiveMem k₀ hk₀ b).mpr hb
      have hProd := hOff k₀ a b hab
      intro h0
      rw [h0, mul_zero] at hProd
      exact mul_ne_zero hVa (star_ne_zero.mpr hVb) hProd
    have hInactiveZero (k : Label B) (hkz : c k = 0) (r : Label B) (hr : r ∈ S_H) :
        V r k = 0 := by
      by_contra hVrk
      have hkk0 : k ≠ k₀ := fun h => hk₀ (h ▸ hkz)
      have hOrth : (Vᴴ * V) k k₀ = 0 := by
        simpa [Matrix.one_apply_ne hkk0] using congrFun (congrFun hVl k) k₀
      have hSingle : (Vᴴ * V) k k₀ = star (V r k) * V r k₀ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Matrix.conjTranspose_apply]
        · intro s _ hsr
          have h0 := hOff k s r hsr
          rw [hkz, Complex.ofReal_zero, zero_mul] at h0
          have hsk : V s k = 0 := (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hVrk)
          simp [Matrix.conjTranspose_apply, hsk]
        · simp
      rw [hSingle] at hOrth
      exact (mul_eq_zero.mp hOrth).elim (star_ne_zero.mpr hVrk) ((hActiveMem k₀ hk₀ r).mpr hr)
    -- Double-counting `∑ r ∈ S_H, ∑ k ∈ K_H, normSq (V r k)` gives `S_H.card = K_H.card`!
    have hCardEq : S_H.card = K_H.card := by
      have hRowSum (r : Label B) (hr : r ∈ S_H) :
          (∑ k ∈ K_H, (Complex.normSq (V r k) : ℂ)) = 1 := by
        have h1 : (V * Vᴴ) r r = 1 := by simpa using congrFun (congrFun hVr r) r
        rw [Matrix.mul_apply] at h1
        rw [← h1, Finset.sum_subset (Finset.subset_univ K_H)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simpa [Matrix.conjTranspose_apply] using (Complex.mul_conj (V r k)).symm
        · intro k _ hkNot
          have hkz : c k = 0 := by
            by_contra hne
            exact hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          simp [hInactiveZero k hkz r hr]
      have hColSum (k : Label B) (hkMem : k ∈ K_H) :
          (∑ r ∈ S_H, (Complex.normSq (V r k) : ℂ)) = 1 := by
        have hkc : c k ≠ 0 := (Finset.mem_filter.mp hkMem).2
        have h1 : (Vᴴ * V) k k = 1 := by simpa using congrFun (congrFun hVl k) k
        rw [Matrix.mul_apply] at h1
        rw [← h1, Finset.sum_subset (Finset.subset_univ S_H)]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.conjTranspose_apply, mul_comm]
          exact (Complex.mul_conj (V r k)).symm
        · intro r _ hrNot
          have hrz : V r k = 0 := by
            by_contra hne
            exact hrNot ((hActiveMem k hkc r).mp hne)
          simp [hrz]
      have hEqC : (S_H.card : ℂ) = (K_H.card : ℂ) := by
        calc
          (S_H.card : ℂ) = ∑ r ∈ S_H, (1 : ℂ) := by simp
          _ = ∑ r ∈ S_H, ∑ k ∈ K_H, (Complex.normSq (V r k) : ℂ) :=
                Finset.sum_congr rfl fun r hr => (hRowSum r hr).symm
          _ = ∑ k ∈ K_H, ∑ r ∈ S_H, (Complex.normSq (V r k) : ℂ) := Finset.sum_comm
          _ = ∑ k ∈ K_H, (1 : ℂ) := Finset.sum_congr rfl fun k hkMem => hColSum k hkMem
          _ = (K_H.card : ℂ) := by simp
      exact_mod_cast hEqC
    -- Prove `S_H.card ≤ 2` by ruling out 3 distinct vertices `r₁, r₂, r₃ ∈ S_H`:
    have hCardLe2 : S_H.card ≤ 2 := by
      by_contra hGt2
      have hGe3 : 3 ≤ S_H.card := by omega
      have hKGe2 : 2 ≤ K_H.card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < K_H.card)
      have hc₁ : c k₁ ≠ 0 := (Finset.mem_filter.mp hk₁).2
      have hc₂ : c k₂ ≠ 0 := (Finset.mem_filter.mp hk₂).2
      obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < S_H.card)
      have hProp (r : Label B) (hr : r ∈ S_H) :
          V r k₁ * V r₁ k₂ = V r₁ k₁ * V r k₂ := by
        by_cases hrr1 : r = r₁
        · subst hrr1; ring
        · have hCardRem : 1 ≤ (S_H.erase r |>.erase r₁).card := by
            have h1 : (S_H.erase r).card = S_H.card - 1 := Finset.card_erase_of_mem hr
            have hMem1 : r₁ ∈ S_H.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrr1, hr₁⟩
            have h2 : ((S_H.erase r).erase r₁).card = (S_H.erase r).card - 1 :=
              Finset.card_erase_of_mem hMem1
            omega
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < ((S_H.erase r).erase r₁).card)
          have hsr1 : s ≠ r₁ := (Finset.mem_erase.mp hs).1
          have hsEr : s ∈ S_H.erase r := (Finset.mem_erase.mp hs).2
          have hsr : s ≠ r := (Finset.mem_erase.mp hsEr).1
          have hsMem : s ∈ S_H := (Finset.mem_erase.mp hsEr).2
          have h1 := hOff k₁ r s (Ne.symm hsr)
          have h2 := hOff k₂ r₁ s (Ne.symm hsr1)
          have h3 := hOff k₁ r₁ s (Ne.symm hsr1)
          have h4 := hOff k₂ r s (Ne.symm hsr)
          have hEqMul : (V r k₁ * V r₁ k₂) * (star (V s k₁) * star (V s k₂)) =
              (V r₁ k₁ * V r k₂) * (star (V s k₁) * star (V s k₂)) := by
            calc
              (V r k₁ * V r₁ k₂) * (star (V s k₁) * star (V s k₂))
                  = (V r k₁ * star (V s k₁)) * (V r₁ k₂ * star (V s k₂)) := by ring
              _ = ((c k₁ : ℂ) * H r s) * ((c k₂ : ℂ) * H r₁ s) := by rw [h1, h2]
              _ = ((c k₁ : ℂ) * H r₁ s) * ((c k₂ : ℂ) * H r s) := by ring
              _ = (V r₁ k₁ * star (V s k₁)) * (V r k₂ * star (V s k₂)) := by rw [h3, h4]
              _ = (V r₁ k₁ * V r k₂) * (star (V s k₁) * star (V s k₂)) := by ring
          have hS1 : star (V s k₁) ≠ 0 := star_ne_zero.mpr ((hActiveMem k₁ hc₁ s).mpr hsMem)
          have hS2 : star (V s k₂) ≠ 0 := star_ne_zero.mpr ((hActiveMem k₂ hc₂ s).mpr hsMem)
          exact mul_right_cancel₀ (mul_ne_zero hS1 hS2) hEqMul
      -- Orthogonal columns `k₁ ≠ k₂` contradict `V r₁ k₂ ≠ 0`!
      have hOrth : (Vᴴ * V) k₁ k₂ = 0 := by
        simpa [Matrix.one_apply_ne hk₁₂] using congrFun (congrFun hVl k₁) k₂
      have hNorm1 : (Vᴴ * V) k₁ k₁ = 1 := by
        simpa using congrFun (congrFun hVl k₁) k₁
      have hZero : V r₁ k₁ * (Vᴴ * V) k₁ k₂ = 0 := by rw [hOrth, mul_zero]
      have hCalc : V r₁ k₁ * (Vᴴ * V) k₁ k₂ = V r₁ k₂ * (Vᴴ * V) k₁ k₁ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r ∈ S_H
        · have hp := hProp r hr
          calc
            V r₁ k₁ * (star (V r k₁) * V r k₂) = star (V r k₁) * (V r₁ k₁ * V r k₂) := by ring
            _ = star (V r k₁) * (V r k₁ * V r₁ k₂) := by rw [← hp]
            _ = V r₁ k₂ * (star (V r k₁) * V r k₁) := by ring
        · have hz1 : V r k₁ = 0 := by
            by_contra hne; exact hr ((hActiveMem k₁ hc₁ r).mp hne)
          simp [hz1]
      rw [hCalc, hNorm1, mul_one] at hZero
      exact (hActiveMem k₂ hc₂ r₁).mpr hr₁ hZero
    -- Now combine `K_H.card = S_H.card ≤ 2` with `ctx_strict_exists_cross_order_coarrival`!
    obtain ⟨r₀, i₀, i₁, hi₀, hi₁, hEff₀, hEff₁⟩ :=
      ctx_strict_exists_cross_order_coarrival ctx H hH hd hn hk
    have hi01 : i₀ ≠ i₁ := fun h => by
      have : (0 : Qubit) = 1 := by rw [← hi₀, h, hi₁]
      exact (by decide : (0 : Qubit) ≠ 1) this
    have hVri0 : V r₀ i₀ ≠ 0 := by
      intro hz
      apply hEff₀
      rw [population_block_trace, hFact r₀ i₀, hz, zero_smul]
      simp
    have hVri1 : V r₀ i₁ ≠ 0 := by
      intro hz
      apply hEff₁
      rw [population_block_trace, hFact r₀ i₁, hz, zero_smul]
      simp
    have hi0Mem : i₀ ∈ K_H := by
      by_contra hNot
      have hcz : c i₀ = 0 := by
        by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩)
      have hrNot : r₀ ∉ S_H := fun hr => hVri0 (hInactiveZero i₀ hcz r₀ hr)
      have hi1Not : i₁ ∉ K_H := fun hi1M =>
        hrNot ((hActiveMem i₁ (Finset.mem_filter.mp hi1M).2 r₀).mp hVri1)
      have hcz1 : c i₁ = 0 := by
        by_contra hne; exact hi1Not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hne⟩)
      have hOrth : (Vᴴ * V) i₀ i₁ = 0 := by
        simpa [Matrix.one_apply_ne hi01] using congrFun (congrFun hVl i₀) i₁
      have hSingle : (Vᴴ * V) i₀ i₁ = star (V r₀ i₀) * V r₀ i₁ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
        · simp [Matrix.conjTranspose_apply]
        · intro s _ hsr
          have h0 := hOff i₀ s r₀ hsr
          rw [hcz, Complex.ofReal_zero, zero_mul] at h0
          have hsi : V s i₀ = 0 := (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hVri0)
          simp [Matrix.conjTranspose_apply, hsi]
        · simp
      rw [hSingle] at hOrth
      exact (mul_eq_zero.mp hOrth).elim (star_ne_zero.mpr hVri0) hVri1
    have hi1Mem : i₁ ∈ K_H := by
      have hrMem : r₀ ∈ S_H := (hActiveMem i₀ (Finset.mem_filter.mp hi0Mem).2 r₀).mp hVri0
      by_contra hNot
      have hcz : c i₁ = 0 := by
        by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hne⟩)
      exact hVri1 (hInactiveZero i₁ hcz r₀ hrMem)
    have hKeq : K_H = {i₀, i₁} := by
      have hSub : ({i₀, i₁} : Finset (Label B)) ⊆ K_H := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hCard2 : ({i₀, i₁} : Finset (Label B)).card = 2 := Finset.card_pair hi01
      have hCardK : K_H.card = 2 := by
        have hGe : 2 ≤ K_H.card := hCard2 ▸ Finset.card_le_card hSub
        omega
      exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
    -- Pick any nonzero edge `u ≠ v` of `H`; by `hCross`, `u.1 = v.1`, so `{u, v} ⊄ K_H = {i₀, i₁}`!
    have hExEdge : ∃ u v : Label B, u ≠ v ∧ H u v ≠ 0 := by
      by_contra hNo
      push_neg at hNo
      apply hn; ext u v
      by_cases huv : u = v
      · subst huv; exact hd u
      · exact hNo u v huv
    obtain ⟨u, v, huv, hHuv⟩ := hExEdge
    have huvOrd : u.1 = v.1 := by
      by_contra hne; exact hHuv (hCross u v hne)
    have hNotBothK : ¬ (u ∈ K_H ∧ v ∈ K_H) := by
      rintro ⟨huK, hvK⟩
      rw [hKeq] at huK hvK
      simp only [Finset.mem_insert, Finset.mem_singleton] at huK hvK
      rcases huK with rfl | rfl <;> rcases hvK with rfl | rfl
      · exact huv rfl
      · rw [hi₀, hi₁] at huvOrd; exact (by decide : (0 : Qubit) ≠ 1) huvOrd
      · rw [hi₀, hi₁] at huvOrd; exact (by decide : (1 : Qubit) ≠ 0) huvOrd
      · exact huv rfl
    -- Hence for EVERY `r`, `V r u = 0 ∨ V r v = 0` ⇒ `compressedEffect ctx.ω.matrix ctx.T r u v = 0`!
    apply strict_phase_not_diagonal ctx H hd hn hk
    apply ctx_strict_isDiagonalB1_of_edge_coeff_zero ctx H hH hd hk u v hHuv
    intro r
    have hDisj : V r u = 0 ∨ V r v = 0 := by
      by_cases huK : u ∈ K_H
      · have hvNot : v ∉ K_H := fun hv => hNotBothK ⟨huK, hv⟩
        have hcv : c v = 0 := by
          by_contra hne; exact hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
        by_cases hrS : r ∈ S_H
        · exact Or.inr (hInactiveZero v hcv r hrS)
        · left
          by_contra hne
          exact hrS ((hActiveMem u (Finset.mem_filter.mp huK).2 r).mp hne)
      · have hcu : c u = 0 := by
          by_contra hne; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
        by_cases hvK : v ∈ K_H
        · by_cases hrS : r ∈ S_H
          · exact Or.inl (hInactiveZero u hcu r hrS)
          · right
            by_contra hne
            exact hrS ((hActiveMem v (Finset.mem_filter.mp hvK).2 r).mp hne)
        · have hcv : c v = 0 := by
            by_contra hne; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
          by_cases hru : V r u = 0
          · exact Or.inl hru
          · right
            by_contra hrv
            have hOrth : (Vᴴ * V) u v = 0 := by
              simpa [Matrix.one_apply_ne huv] using congrFun (congrFun hVl u) v
            have hSingle : (Vᴴ * V) u v = star (V r u) * V r v := by
              rw [Matrix.mul_apply, Finset.sum_eq_single r]
              · simp [Matrix.conjTranspose_apply]
              · intro s _ hsr
                have h0 := hOff u s r hsr
                rw [hcu, Complex.ofReal_zero, zero_mul] at h0
                have hsu : V s u = 0 := (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hru)
                simp [Matrix.conjTranspose_apply, hsu]
              · simp
            rw [hSingle] at hOrth
            exact (mul_eq_zero.mp hOrth).elim (star_ne_zero.mpr hru) hrv
    rw [population_block_trace, hFact r u, hFact r v]
    rcases hDisj with hru | hrv
    · simp [hru]
    · simp [hrv]

/-! ## Section 3: Unconditional `ctx.Tᴴ * (sharedTemporalOp ctx.LA ctx.LB) ^ s` Non-Edge Pullback
Annihilation (Arbitrary Non-Factored `ctx.T`) -/

/-- Every forward clock power `(sharedTemporalOp ctx.LA ctx.LB) ^ s` lies in `ctx.G`. -/
theorem ctx_clock_pow_mem (ctx : QuantumContext B) (s : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s ∈ ctx.G := by
  induction s with
  | zero => simpa using ctx.hG_one
  | succ n ih =>
    rw [pow_succ]
    exact ctx.hG_mul _ ih _ ctx.hD_mem

/-- Every `ctx.Tᴴ * (sharedTemporalOp ctx.LA ctx.LB) ^ s` lies in `ctx.G`. -/
theorem ctx_Tadj_mul_clock_pow_mem (ctx : QuantumContext B) (s : ℕ) :
    ctx.Tᴴ * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s ∈ ctx.G :=
  ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ (ctx_clock_pow_mem ctx s)

/-- **Unconditional `ctx.Tᴴ * D ^ s` Non-Edge Pullback Annihilation (All Finite Nonempty `B`):**
For ANY (completely arbitrary, non-factored) Strict B2 `QuantumContext B`, ANY `s : ℕ`,
and ANY non-edge `r_a ≠ r_b` with `H r_a r_b = 0` (covering ALL cross-order pairs via `hCross`
AND ALL cross-sign pairs via Module #100's `ctx_strict_H_zero_across_sign_sectors`),
BOTH the matter pullback AND every population pullback of `ctx.Tᴴ * D ^ s` annihilate `E_{r_a, r_b}`. -/
theorem ctx_Tadj_clockPow_nonedge_ann (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : ℕ) (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    partialTraceRight
        ((ctx.Tᴴ * D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single r_a r_b 1) * (ctx.Tᴴ * D ^ s)ᴴ) = 0 ∧
      ∀ k : Label B, compressedEffect ctx.ω.matrix (ctx.Tᴴ * D ^ s) k r_a r_b = 0 :=
  (ctx_strict_nonedge_unit_ann ctx H hH hk r_a r_b hne he).2.2
    (ctx.Tᴴ * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s) (ctx_Tadj_mul_clock_pow_mem ctx s)

/-- Specialization of `ctx_Tadj_clockPow_nonedge_ann` to cross-sign pairs `f r_a ≠ f r_b`
using Module #100's unconditional `ctx_strict_H_zero_across_sign_sectors`. -/
theorem ctx_Tadj_clockPow_cross_sign_ann (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℕ) (r_a r_b : Label B) (hneq : f r_a ≠ f r_b) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    partialTraceRight
        ((ctx.Tᴴ * D ^ s) * (ctx.ω.matrix ⊗ₖ Matrix.single r_a r_b 1) * (ctx.Tᴴ * D ^ s)ᴴ) = 0 ∧
      ∀ k : Label B, compressedEffect ctx.ω.matrix (ctx.Tᴴ * D ^ s) k r_a r_b = 0 := by
  have hne : r_a ≠ r_b := fun h => hneq (congrArg f h)
  have he : H r_a r_b = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare r_a r_b hneq
  exact ctx_Tadj_clockPow_nonedge_ann ctx H hH hk s r_a r_b hne he

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMyDom
