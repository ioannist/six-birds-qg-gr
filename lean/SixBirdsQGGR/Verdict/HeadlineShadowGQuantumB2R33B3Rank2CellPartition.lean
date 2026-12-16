import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

/-!
# Frozen 2-Cell Spectral-Rank Exhaustive Partition for `V2.V.ROWS.Q.3.3B3`
(`B2R3_3B3_RANK_2CELL_V2`)

Imports ONLY frozen verified module
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close`
(transitively importing `#209` `Cell1Laws` and `FinitePartition`) with ZERO edits to any frozen
Lean file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **Unconditional Absorption of `#209` (`|B| ≤ 2`) and `#219` (`Tr(H * ρ) = 0` on `HasAllOccupiedBasisPPT3B3`):**
   - `Fintype.card B = 1` is ruled out unconditionally in 3 lines from `3 ≤ (compSet H hH c₀).card ≤ 2 * Fintype.card B`.
   - `Fintype.card B = 2` is discharged unconditionally via `#209` `b2r3_3b3_cardB_two_not_gie`.
   - Every `HasAllOccupiedBasisPPT3B3 ctx ρ` instance with either `HasTerminalZeroPhaseEdge3B3 ctx H`
     (Quadrant 4) or `(H * ρ).trace = 0` (`#219` `b2r3_3b3_cell2_trace_zero_close`) is discharged
     unconditionally before either open cell callback is invoked.
2. **Universal Strict Marginal Positivity Laws on `3B3_C1_RANK_GE3_V2`:**
   - `b2r3_3b3_diagA_det_ne_zero_of_ker_le_one` and `b2r3_3b3_diagB_det_ne_zero_of_ker_le_one` prove
     that under `hEqA` (resp. `hEqB`), `ctx.ω.positive`, and `finrank (ker (toLin' ctx.ω.matrix)) ≤ 1`,
     both `2 × 2` equatorial marginal blocks `L_0` and `R_0` are nonsingular (`det ≠ 0`).
3. **Strictly 2-Cell, Preparation-Only Exhaustive Partition (`B2R3_3B3_RANK_2CELL_V2`):**
   Replaces the 3-cell `HasTerminalZeroPhaseEdge × HasAllOccupiedBasisPPT` split of
   `B2R3_3B3_CASEII_EXHAUSTIVE_3CELL_V1` with a strictly 2-cell, preparation-only spectral partition
   completely independent of `ctx.T`, `w`, `H`, and `ρ`:
   - **`3B3_C1_RANK_GE3_V2` (`Cell3B3_RankGe3_V2 ctx`):**
     `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1` (`rank(ω) ∈ {3, 4}`,
     unconditionally receiving `det(L_0) ≠ 0`, `det(R_0) ≠ 0`, and `3 ≤ Fintype.card B`).
   - **`3B3_C2_RANK_LE2_V2` (`Cell3B3_RankLe2_V2 ctx`):**
     `2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix))` (`rank(ω) ≤ 2`,
     unconditionally receiving `3 ≤ Fintype.card B`).

Matches the exact registered consumer signature of `r3_3B3_saturatedOrbit_terminal_coverage_not_gie`
and `b2r3_3b3_3cell_partition` argument-for-argument with ZERO extra branch callbacks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

section B2R33B3Rank2CellPartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Section 1: Universal Strict Marginal Positivity under `dim ker(ω) ≤ 1` -/

/-- The `2 × 2` Bob block `L_0(b₁, b₂) = ω (0, b₁) (0, b₂)`. -/
def diagBlockA0 (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun b1 b2 => ω (0, b1) (0, b2)

/-- The `2 × 2` Alice block `R_0(a₁, a₂) = ω (a₁, 0) (a₂, 0)`. -/
def diagBlockB0 (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun a1 a2 => ω (a1, 0) (a2, 0)

private lemma posSemidef_mulVec_eq_zero_of_quad_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {x : ι → ℂ} (hx : star x ⬝ᵥ M.mulVec x = 0) :
    M.mulVec x = 0 := by
  have hH : M.IsHermitian := hM.isHermitian
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hSpec : M = (hH.eigenvectorUnitary : CMatrix ι ι) *
      Matrix.diagonal (RCLike.ofReal ∘ lam) * (hH.eigenvectorUnitary : CMatrix ι ι)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let y : ι → ℂ := (hH.eigenvectorUnitary : CMatrix ι ι)ᴴ.mulVec x
  have hQuadY : star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec y = 0 := by
    have hEq : star x ⬝ᵥ M.mulVec x =
        star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec y := by
      rw [hSpec]
      have h1 : star x ⬝ᵥ ((hH.eigenvectorUnitary : CMatrix ι ι) *
          Matrix.diagonal (RCLike.ofReal ∘ lam) * (hH.eigenvectorUnitary : CMatrix ι ι)ᴴ).mulVec x =
          (star x ᵥ* (hH.eigenvectorUnitary : CMatrix ι ι)) ⬝ᵥ
            ((Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec y) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [h1]
      congr 1
      ext i
      simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rwa [← hEq]
  have hSumZero : ∑ i : ι, lam i * ‖y i‖ ^ 2 = 0 := by
    have hRe := congrArg Complex.re hQuadY
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.zero_re] at hRe
    rw [← hRe]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMul : star (y i) * ((lam i : ℂ) * y i) = (lam i : ℂ) * (y i * star (y i)) := by ring
    rw [hMul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hDiagY : (Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec y = 0 := by
    ext i
    have hTerm : lam i * ‖y i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hSumZero i (Finset.mem_univ i)
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    rcases mul_eq_zero.mp hTerm with hL | hY
    · simp [hL]
    · have hy0 : y i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hY)
      simp [hy0]
  rw [hSpec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (hH.eigenvectorUnitary : CMatrix ι ι).mulVec
    ((Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec y) = 0
  rw [hDiagY, Matrix.mulVec_zero]

/-- **Universal Strict Marginal Positivity (`siteB` block `L_0`):**
Under `EquatorA` (`ω(0,b₁)(0,b₂) = ω(1,b₁)(1,b₂)`), `ω.PosSemidef`, and `dim ker(ω) ≤ 1`,
`diagBlockA0 ω` is nonsingular (`det ≠ 0`). -/
theorem b2r3_3b3_diagA_det_ne_zero_of_ker_le_one {ω : CMatrix Path Path}
    (hPos : ω.PosSemidef)
    (hEqA : ∀ b d : Qubit, ω (0, b) (0, d) = ω (1, b) (1, d))
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1) :
    (diagBlockA0 ω).det ≠ 0 := by
  intro hDet0
  obtain ⟨v, hvNe, hvKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
  let x0 : Path → ℂ := fun p => if p.1 = 0 then v p.2 else 0
  let x1 : Path → ℂ := fun p => if p.1 = 1 then v p.2 else 0
  have hx0_quad : star x0 ⬝ᵥ ω.mulVec x0 = 0 := by
    have hEq : star x0 ⬝ᵥ ω.mulVec x0 = star v ⬝ᵥ (diagBlockA0 ω).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        x0, diagBlockA0, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
        star_zero, zero_mul, mul_zero, add_zero]
    rw [hEq, hvKer, dotProduct_zero]
  have hx1_quad : star x1 ⬝ᵥ ω.mulVec x1 = 0 := by
    have hEq : star x1 ⬝ᵥ ω.mulVec x1 = star v ⬝ᵥ (diagBlockA0 ω).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        x1, diagBlockA0, ite_true, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ite_false,
        star_zero, zero_mul, mul_zero, zero_add]
      simp_rw [hEqA]
    rw [hEq, hvKer, dotProduct_zero]
  have hx0_ker : x0 ∈ LinearMap.ker (Matrix.toLin' ω) :=
    posSemidef_mulVec_eq_zero_of_quad_zero hPos hx0_quad
  have hx1_ker : x1 ∈ LinearMap.ker (Matrix.toLin' ω) :=
    posSemidef_mulVec_eq_zero_of_quad_zero hPos hx1_quad
  have hEx : ∃ b : Qubit, v b ≠ 0 := by
    by_contra h; push_neg at h; exact hvNe (funext h)
  rcases hEx with ⟨b0, hb0⟩
  have hLI : LinearIndependent ℂ ![x0, x1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg (0, b0)
    have h1 := congrFun hg (1, b0)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      x0, x1, ite_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      mul_zero, add_zero, zero_add] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right hb0
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hb0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hSub : Submodule.span ℂ (Set.range ![x0, x1]) ≤ LinearMap.ker (Matrix.toLin' ω) := by
    rw [Submodule.span_le]
    rintro u ⟨i, rfl⟩
    fin_cases i
    · exact hx0_ker
    · exact hx1_ker
  have hRank2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![x0, x1])) = 2 := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  have hMono := Submodule.finrank_mono hSub
  omega

/-- **Universal Strict Marginal Positivity (`siteA` block `R_0`):**
Under `EquatorB` (`ω(a₁,0)(a₂,0) = ω(a₁,1)(a₂,1)`), `ω.PosSemidef`, and `dim ker(ω) ≤ 1`,
`diagBlockB0 ω` is nonsingular (`det ≠ 0`). -/
theorem b2r3_3b3_diagB_det_ne_zero_of_ker_le_one {ω : CMatrix Path Path}
    (hPos : ω.PosSemidef)
    (hEqB : ∀ a c : Qubit, ω (a, 0) (c, 0) = ω (a, 1) (c, 1))
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1) :
    (diagBlockB0 ω).det ≠ 0 := by
  intro hDet0
  obtain ⟨v, hvNe, hvKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
  let x0 : Path → ℂ := fun p => if p.2 = 0 then v p.1 else 0
  let x1 : Path → ℂ := fun p => if p.2 = 1 then v p.1 else 0
  have hx0_quad : star x0 ⬝ᵥ ω.mulVec x0 = 0 := by
    have hEq : star x0 ⬝ᵥ ω.mulVec x0 = star v ⬝ᵥ (diagBlockB0 ω).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        x0, diagBlockB0, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
        star_zero, zero_mul, mul_zero, add_zero]
    rw [hEq, hvKer, dotProduct_zero]
  have hx1_quad : star x1 ⬝ᵥ ω.mulVec x1 = 0 := by
    have hEq : star x1 ⬝ᵥ ω.mulVec x1 = star v ⬝ᵥ (diagBlockB0 ω).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        x1, diagBlockB0, ite_true, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ite_false,
        star_zero, zero_mul, mul_zero, zero_add]
      simp_rw [hEqB]
    rw [hEq, hvKer, dotProduct_zero]
  have hx0_ker : x0 ∈ LinearMap.ker (Matrix.toLin' ω) :=
    posSemidef_mulVec_eq_zero_of_quad_zero hPos hx0_quad
  have hx1_ker : x1 ∈ LinearMap.ker (Matrix.toLin' ω) :=
    posSemidef_mulVec_eq_zero_of_quad_zero hPos hx1_quad
  have hEx : ∃ a : Qubit, v a ≠ 0 := by
    by_contra h; push_neg at h; exact hvNe (funext h)
  rcases hEx with ⟨a0, ha0⟩
  have hLI : LinearIndependent ℂ ![x0, x1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg (a0, 0)
    have h1 := congrFun hg (a0, 1)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      x0, x1, ite_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      mul_zero, add_zero, zero_add] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right ha0
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right ha0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hSub : Submodule.span ℂ (Set.range ![x0, x1]) ≤ LinearMap.ker (Matrix.toLin' ω) := by
    rw [Submodule.span_le]
    rintro u ⟨i, rfl⟩
    fin_cases i
    · exact hx0_ker
    · exact hx1_ker
  have hRank2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![x0, x1])) = 2 := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  have hMono := Submodule.finrank_mono hSub
  omega

/-! ### Section 2: Frozen 2-Cell Spectral-Rank Partition (`B2R3_3B3_RANK_2CELL_V2`) -/

/-- Cell 1 (`3B3_C1_RANK_GE3_V2`): preparation `ω` has nullity `≤ 1` (`rank(ω) ∈ {3, 4}`),
automatically ensuring `det(diagBlockA0 ω) ≠ 0` and `det(diagBlockB0 ω) ≠ 0`. -/
def Cell3B3_RankGe3_V2 (ctx : QuantumContext B) : Prop :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1

/-- Cell 2 (`3B3_C2_RANK_LE2_V2`): preparation `ω` has nullity `≥ 2` (`rank(ω) ≤ 2`). -/
def Cell3B3_RankLe2_V2 (ctx : QuantumContext B) : Prop :=
  2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix))

/-- Pairwise disjointness of the 2 preparation-only cells of `B2R3_3B3_RANK_2CELL_V2`. -/
theorem b2r3_3b3_rank_2cells_disjoint (ctx : QuantumContext B) :
    Cell3B3_RankGe3_V2 ctx → ¬ Cell3B3_RankLe2_V2 ctx := by
  intro h1 h2
  dsimp only [Cell3B3_RankGe3_V2, Cell3B3_RankLe2_V2] at h1 h2
  omega

/-- Exhaustiveness of `B2R3_3B3_RANK_2CELL_V2` on every `QuantumContext B`. -/
theorem b2r3_3b3_rank_2cell_exhaustive (ctx : QuantumContext B) :
    Cell3B3_RankGe3_V2 ctx ∨ Cell3B3_RankLe2_V2 ctx := by
  dsimp only [Cell3B3_RankGe3_V2, Cell3B3_RankLe2_V2]
  omega

/-- **FROZEN 2-CELL SPECTRAL-RANK EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.3.3B3`
(`B2R3_3B3_RANK_2CELL_V2`, NATIVE `11/1000` NO-GIE RETURN):**
Matches the exact registered consumer `r3_3B3_saturatedOrbit_terminal_coverage_not_gie`
(and `b2r3_3b3_3cell_partition`) argument-for-argument with ZERO extra branch callbacks,
unconditionally absorbing:
1. Case I (`∀ c k, rkA ≤ 1 ∨ rkB ≤ 1`),
2. `Is3B3PairWord ctx w`,
3. `Fintype.card B ≤ 2` (`|B| = 1` via `3 ≤ |c₀| ≤ 2|B|` and `|B| = 2` via `#209`),
4. Quadrant 4 (`HasTerminalZeroPhaseEdge3B3 ctx H ∧ HasAllOccupiedBasisPPT3B3 ctx ρ`), and
5. Coherent-trace-zero PPT-diagonal (`(H * ρ).trace = 0` on `HasAllOccupiedBasisPPT3B3`, via `#219`),
while supplying `3 ≤ Fintype.card B`, `det(diagBlockA0) ≠ 0`, and `det(diagBlockB0) ≠ 0` to `hC1`! -/
theorem b2r3_3b3_rank_2cell_partition
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC1 : 3 ≤ Fintype.card B →
      (diagBlockA0 ctx.ω.matrix).det ≠ 0 →
      (diagBlockB0 ctx.ω.matrix).det ≠ 0 →
      ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
        (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) →
      ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
        ∀ (c : GraphComp H hH) (k : Qubit × B),
          HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
          HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
          Cell3B3_RankGe3_V2 ctx →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : 3 ≤ Fintype.card B →
      ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
        (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) →
      ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
        ∀ (c : GraphComp H hH) (k : Qubit × B),
          HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
          HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
          Cell3B3_RankLe2_V2 ctx →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hCardLe : (compSet H hH c₀).card ≤ 2 * Fintype.card B := by
    calc (compSet H hH c₀).card ≤ Fintype.card (Qubit × B) := Finset.card_le_univ _
      _ = 2 * Fintype.card B := by simp [Fintype.card_prod, Qubit]
  have hGe2 : 2 ≤ Fintype.card B := by omega
  by_cases hEq2 : Fintype.card B = 2
  · exact b2r3_3b3_cardB_two_not_gie hEq2 m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB
      w hLeg hTerm ρ hρ hNative
  · have hGe3 : 3 ≤ Fintype.card B := by omega
    refine b2r3_3b3_3cell_partition m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB
      w hLeg hTerm ρ hρ hNative ?_ ?_ ?_
    · intro p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell1
      have hNotAbs : ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
          (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) :=
        fun h => hCell1.2 h.1
      rcases b2r3_3b3_rank_2cell_exhaustive ctx with hR1 | hR2
      · exact hC1 hGe3
          (b2r3_3b3_diagA_det_ne_zero_of_ker_le_one ctx.ω.positive hEqA hR1)
          (b2r3_3b3_diagB_det_ne_zero_of_ker_le_one ctx.ω.positive hEqB hR1)
          hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR1
      · exact hC2 hGe3 hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR2
    · intro p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell2
      by_cases hTr0 : (H * ρ).trace = 0
      · exact b2r3_3b3_cell2_trace_zero_close m ctx H hH hDiag hNe hKern ρ hρ hNative hCell2 hTr0
      · have hNotAbs : ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
            (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) := by
          rintro ⟨_, hZ | hT0⟩
          · exact hCell2.1 hZ
          · exact hTr0 hT0
        rcases b2r3_3b3_rank_2cell_exhaustive ctx with hR1 | hR2
        · exact hC1 hGe3
            (b2r3_3b3_diagA_det_ne_zero_of_ker_le_one ctx.ω.positive hEqA hR1)
            (b2r3_3b3_diagB_det_ne_zero_of_ker_le_one ctx.ω.positive hEqB hR1)
            hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR1
        · exact hC2 hGe3 hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR2
    · intro p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell3
      have hNotAbs : ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
          (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) :=
        fun h => hCell3.2 h.1
      rcases b2r3_3b3_rank_2cell_exhaustive ctx with hR1 | hR2
      · exact hC1 hGe3
          (b2r3_3b3_diagA_det_ne_zero_of_ker_le_one ctx.ω.positive hEqA hR1)
          (b2r3_3b3_diagB_det_ne_zero_of_ker_le_one ctx.ω.positive hEqB hR1)
          hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR1
      · exact hC2 hGe3 hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hR2

end B2R33B3Rank2CellPartition

end SixBirdsQGGR.Verdict
