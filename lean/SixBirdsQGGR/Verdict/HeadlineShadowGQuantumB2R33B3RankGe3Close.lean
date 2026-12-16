import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R33B3Rank2CellPartition

/-!
# Structural Laws, Monomial-Gauge Closure & Cell-1 Reduction for `V2.V.ROWS.Q.3.3B3`
(`3B3_C1_RANK_GE3_V2`, strictly additive on frozen `B2R3_3B3_RANK_2CELL_V2`)

Imports ONLY frozen verified module
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R33B3Rank2CellPartition`
with ZERO edits to any frozen file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Unconditional Results Proved Here
1. **5-Line Nilpotency Kill Law (`b2r3_3b3_nilpotent_fullMatterBlock_zero`):**
   From `fullMatterBlock_eq_phase_smul` and `fullMatterBlock_factor_isHermitian`, every
   nilpotent off-diagonal full-sum matter readout (`M * M = 0`) vanishes identically (`M = 0`).
2. **Unconditional Non-Vanishing Off-Diagonal Blocks (`b2r3_3b3_offDiagBlockA_ne_zero` & `B`):**
   Under `hEqA` + `ctx.hTO_not_same_ray_A` (and `ctx.swap` mirror `hEqB` + `hTO_not_same_ray_B`),
   `K_A ≠ 0` and `K_B ≠ 0` unconditionally across ALL of `3B3` (eliminating `I / 4` and all
   `(I / 2) ⊗ L_0` / `R_0 ⊗ (I / 2)` states with zero rank or `hSliceA` assumptions!).
3. **Universal `DiagZero` & Consistent Monomial-Gauge `False` Theorems
   (`b2r3_3b3_diagZero_false`, `b2r3_3b3_monomial_gauge_false`, `b2r3_3b3_monomial_word_false`):**
   Every `Is3B3LegalWord ctx w` (of arbitrary depth, arbitrary bus `B`, arbitrary `4k`-cycles,
   `RayAB4`, and `X10c`-type compositions!) whose local blocks admit a consistent per-wire
   monomial gauge `(UA, VB)` forces every `compressedEffect ctx.ω.matrix ctx.T k` to be strictly
   diagonal, immediately contradicting `hKern` + `H ≠ 0` (`False`, zero `rank(ω)`/`hSliceA`/`D`
   needed!).
4. **Exact Controlled-Unitary PPT Congruence (`b2r3_3b3_ctrlB_preserves_ppt`):**
   Whenever `V0 * L_0 * V0ᴴ = V1 * L_0 * V1ᴴ` under `hEqA`, the entangling controlled gate
   `C-V = |0⟩⟨0| ⊗ V0 + |1⟩⟨1| ⊗ V1` preserves PPT via the exact congruence
   `PT((C-V) ω (C-V)ᴴ) = (|0⟩⟨0| ⊗ star V1 + |1⟩⟨1| ⊗ star V0) * PT(ω) * (...)ᴴ`.
5. **Magic Identity (`b2r3_3b3_splitB_conj_busDiagAOp`):**
   Upgrades `localB_conj_busDiagAOp` from `S = ∅` to arbitrary `siteB` `IsR3SplitOrLocal h S`
   gates preserving a sector map `f`.
6. **Honest Cell-1 Reduction (`b2r3_3b3_cell1_rank_ge3_reduced`):**
   Discharges every consistent-monomial-gauge word inside `3B3_C1_RANK_GE3_V2` directly into
   `b2r3_3b3_rank_2cell_partition`'s `hC1` signature, exposing ONLY the single sharp remaining
   uniform obstruction (`¬ IsConsistentMonomialGauge w`) alongside unconditional `K_A ≠ 0` and
   `K_B ≠ 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3PrefixSplit3B3 HeadlineShadowGQuantumB2R3PairAppend3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

section B2R33B3RankGe3Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ### Section 1: 5-Line Nilpotency Kill Law -/

private lemma matrix_eq_zero_of_conjTranspose_mul_self_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (h0 : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hdiag : (Aᴴ * A) j j = 0 := by rw [h0]; rfl
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
  have hre : (∑ k : ι, (star (A k j) * A k j).re) = 0 := by
    have := congrArg Complex.re hdiag
    simpa using this
  have hnn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ (star (A k j) * A k j).re := fun k _ => by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    nlinarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre i (Finset.mem_univ i)
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add] at hi
  exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)

/-- **5-Line Nilpotency Kill Law:**
For every `W ∈ ctx.G` and `i ≠ j`, if `M := fullMatterBlock ctx.ω.matrix W i j` satisfies
`M * M = 0`, then `M = 0`! -/
theorem b2r3_3b3_nilpotent_fullMatterBlock_zero [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (i j : Bus B) (hij : i ≠ j)
    (hNilp : fullMatterBlock ctx.ω.matrix W i j * fullMatterBlock ctx.ω.matrix W i j = 0) :
    fullMatterBlock ctx.ω.matrix W i j = 0 := by
  have hExPivot : ∃ r₀ s₀ : Bus B, H r₀ s₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hNe (Matrix.ext fun r s => hAll r s)
  obtain ⟨r₀, s₀, hPivot⟩ := hExPivot
  let A : PMat := (H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀
  have hAHerm : A.IsHermitian :=
    fullMatterBlock_factor_isHermitian ctx H hH hDiag hKern W hW r₀ s₀ hPivot
  have hEq : fullMatterBlock ctx.ω.matrix W i j = H j i • A :=
    fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hW r₀ s₀ hPivot i j hij
  rw [hEq] at hNilp ⊢
  by_cases hHji : H j i = 0
  · simp [hHji]
  · have hAA : A * A = 0 := by
      have h1 : (H j i * H j i) • (A * A) = 0 := by
        simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using hNilp
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hHji hHji)
    have hAhA : Aᴴ * A = 0 := by rwa [hAHerm.eq]
    rw [matrix_eq_zero_of_conjTranspose_mul_self_eq_zero A hAhA, smul_zero]

/-! ### Section 2: Unconditional Non-Vanishing Off-Diagonal Blocks `K_A ≠ 0` and `K_B ≠ 0` -/

private lemma exists_complex_sqrt (z : ℂ) : ∃ w : ℂ, w * w = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Every `2 × 2` unitary matrix over `ℂ` admits an orthonormal eigenbasis! -/
private lemma exists_orthonormal_eigenbasis_two (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    ∃ (u : Qubit → Qubit → ℂ) (μ : Qubit → ℂ),
      (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = 1) ∧
      (∀ i : Qubit, U.mulVec (u i) = μ i • u i) := by
  -- Find an eigenvalue λ of U via the quadratic characteristic polynomial
  -- (U 0 0 - λ)(U 1 1 - λ) - U 0 1 * U 1 0 = 0
  let trU : ℂ := U 0 0 + U 1 1
  let disc : ℂ := (U 0 0 - U 1 1) * (U 0 0 - U 1 1) + 4 * U 0 1 * U 1 0
  obtain ⟨s, hs⟩ := exists_complex_sqrt disc
  let lam0 : ℂ := (trU + s) / 2
  have hDet0 : (U 0 0 - lam0) * (U 1 1 - lam0) - U 0 1 * U 1 0 = 0 := by
    have h4 : (2 * (U 0 0 - lam0)) * (2 * (U 1 1 - lam0)) - 4 * U 0 1 * U 1 0 = 0 := by
      have h1 : 2 * (U 0 0 - lam0) = (U 0 0 - U 1 1) - s := by dsimp only [lam0, trU]; ring
      have h2 : 2 * (U 1 1 - lam0) = -(U 0 0 - U 1 1) - s := by dsimp only [lam0, trU]; ring
      rw [h1, h2]
      calc ((U 0 0 - U 1 1) - s) * (-(U 0 0 - U 1 1) - s) - 4 * U 0 1 * U 1 0
          = s * s - ((U 0 0 - U 1 1) * (U 0 0 - U 1 1) + 4 * U 0 1 * U 1 0) := by ring
        _ = 0 := by rw [hs]; dsimp only [disc]; ring
    linear_combination h4 / 4
  -- Construct a nonzero eigenvector v0 for lam0
  have hExV : ∃ v : Qubit → ℂ, v ≠ 0 ∧ U.mulVec v = lam0 • v := by
    by_cases h01 : U 0 1 ≠ 0
    · refine ⟨![U 0 1, lam0 - U 0 0], ?_, ?_⟩
      · intro hz; exact h01 (by simpa using congrFun hz 0)
      · ext a; fin_cases a
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hDet0
    · push_neg at h01
      by_cases h00 : U 0 0 = lam0
      · refine ⟨![1, 0], ?_, ?_⟩
        · intro hz; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hz 0)
        · have h10 : U 1 0 = 0 := by
            -- From U * Uᴴ = 1, |U 0 0|^2 + |U 0 1|^2 = 1 => |U 0 0|^2 = 1;
            -- from Uᴴ * U = 1, |U 0 0|^2 + |U 1 0|^2 = 1 => |U 1 0|^2 = 0!
            have hr0 := congrFun (congrFun hUr 0) 0
            have hc0 := congrFun (congrFun hUl 0) 0
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
              Matrix.one_apply_eq, h01, star_zero, mul_zero, add_zero] at hr0 hc0
            have h10sq : star (U 1 0) * U 1 0 = 0 := by linear_combination hc0 - hr0
            have hre := congrArg Complex.re h10sq
            simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
              neg_mul, sub_neg_eq_add, Complex.zero_re] at hre
            exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
          ext a; fin_cases a <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10]
      · have h11 : U 1 1 = lam0 := by
          rw [h01, zero_mul, sub_zero] at hDet0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hDet0).resolve_left (sub_ne_zero.mpr h00))
        refine ⟨![0, 1], ?_, ?_⟩
        · intro hz; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hz 1)
        · ext a; fin_cases a <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11]
  obtain ⟨v, hvNe, hvEig⟩ := hExV
  -- Normalize v to unit vector u0, and take orthogonal complement u1 = ![-star (u0 1), star (u0 0)]
  let n2 : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
  have hn2Pos : 0 < n2 := by
    have hEx : ∃ a : Qubit, v a ≠ 0 := by
      by_contra h; push_neg at h; exact hvNe (funext h)
    rcases hEx with ⟨a, ha⟩
    fin_cases a
    · have : 0 < ‖v 0‖ ^ 2 := by positivity
      dsimp only [n2]; linarith [sq_nonneg ‖v 1‖]
    · have : 0 < ‖v 1‖ ^ 2 := by positivity
      dsimp only [n2]; linarith [sq_nonneg ‖v 0‖]
  let r : ℂ := (Real.sqrt n2 : ℂ)
  have hrNe : r ≠ 0 := by
    dsimp only [r]
    exact_mod_cast (Real.sqrt_ne_zero'.mpr hn2Pos)
  have hrStar : star r = r := by simp [r]
  let u0 : Qubit → ℂ := fun a => v a / r
  let u1 : Qubit → ℂ := ![-star (u0 1), star (u0 0)]
  have hu0Norm : star (u0 0) * u0 0 + star (u0 1) * u0 1 = 1 := by
    have hmul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq : r * r = (n2 : ℂ) := by
      dsimp only [r]; exact_mod_cast Real.mul_self_sqrt (le_of_lt hn2Pos)
    have hstep : star (u0 0) * u0 0 + star (u0 1) * u0 1 =
        (star (v 0) * v 0 + star (v 1) * v 1) / (r * r) := by
      dsimp only [u0]
      simp only [star_div₀, hrStar]
      field_simp [hrNe]
    rw [hstep, hmul (v 0), hmul (v 1), hsq]
    have hcast : ((‖v 0‖ ^ 2 : ℝ) : ℂ) + ((‖v 1‖ ^ 2 : ℝ) : ℂ) = (n2 : ℂ) := by
      dsimp only [n2]; push_cast; rfl
    rw [hcast, div_self (by exact_mod_cast ne_of_gt hn2Pos)]
  have hu0Eig : U.mulVec u0 = lam0 • u0 := by
    ext a
    have h1 := congrFun hvEig a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    dsimp only [u0]
    field_simp [hrNe]
    linear_combination h1
  -- Since U is unitary, U u1 is orthogonal to U u0 = lam0 u0, hence proportional to u1!
  have hu1Orth : star (u0 0) * u1 0 + star (u0 1) * u1 1 = 0 := by
    simp only [u1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hUnitInner (x y : Qubit → ℂ) : star (U.mulVec x) ⬝ᵥ U.mulVec y = star x ⬝ᵥ y := by
    have h1 : star (U.mulVec x) = star x ᵥ* Uᴴ := by
      ext j
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_mul',
        mul_comm]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUl, Matrix.vecMul_one]
  have hLam0Unit : star lam0 * lam0 = 1 := by
    have hNormEq : star (U.mulVec u0) ⬝ᵥ U.mulVec u0 = star u0 ⬝ᵥ u0 := hUnitInner u0 u0
    rw [hu0Eig] at hNormEq
    have hL : star (lam0 • u0) ⬝ᵥ (lam0 • u0) = (star lam0 * lam0) * (star u0 ⬝ᵥ u0) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul']
      ring
    have hN1 : star u0 ⬝ᵥ u0 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hu0Norm
    rw [hL, hN1, mul_one] at hNormEq
    exact hNormEq
  have hLam0Ne : lam0 ≠ 0 := fun h => by rw [h, mul_zero] at hLam0Unit; exact zero_ne_one hLam0Unit
  have hUu1Orth : star u0 ⬝ᵥ U.mulVec u1 = 0 := by
    have h0 : star (U.mulVec u0) ⬝ᵥ U.mulVec u1 = star u0 ⬝ᵥ u1 := hUnitInner u0 u1
    have hR0 : star u0 ⬝ᵥ u1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hu1Orth
    rw [hu0Eig, hR0] at h0
    have hL : star (lam0 • u0) ⬝ᵥ U.mulVec u1 = star lam0 * (star u0 ⬝ᵥ U.mulVec u1) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul']
      ring
    rw [hL] at h0
    exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hLam0Ne)
  let lam1 : ℂ := star u1 ⬝ᵥ U.mulVec u1
  have huSum : Matrix.vecMulVec u0 (star u0) + Matrix.vecMulVec u1 (star u1) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b
    · change u0 0 * star (u0 0) + (-star (u0 1)) * star (-star (u0 1)) = 1
      simp only [star_neg, star_star]; linear_combination hu0Norm
    · change u0 0 * star (u0 1) + (-star (u0 1)) * star (star (u0 0)) = 0
      simp only [star_star]; ring
    · change u0 1 * star (u0 0) + star (u0 0) * star (-star (u0 1)) = 0
      simp only [star_neg, star_star]; ring
    · change u0 1 * star (u0 1) + star (u0 0) * star (star (u0 0)) = 1
      simp only [star_star]; linear_combination hu0Norm
  have hu1Eig : U.mulVec u1 = lam1 • u1 := by
    have hId : (Matrix.vecMulVec u0 (star u0) + Matrix.vecMulVec u1 (star u1)).mulVec (U.mulVec u1) =
        U.mulVec u1 := by rw [huSum, Matrix.one_mulVec]
    rw [Matrix.add_mulVec] at hId
    have hP0 : (Matrix.vecMulVec u0 (star u0)).mulVec (U.mulVec u1) = 0 := by
      ext a
      have h1 : (Matrix.vecMulVec u0 (star u0)).mulVec (U.mulVec u1) a =
          u0 a * (star u0 ⬝ᵥ U.mulVec u1) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply,
          Pi.star_apply]
        ring
      rw [h1, hUu1Orth, mul_zero]; rfl
    have hP1 : (Matrix.vecMulVec u1 (star u1)).mulVec (U.mulVec u1) = lam1 • u1 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecMulVec_apply,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul, lam1]
      ring
    rw [hP0, zero_add, hP1] at hId
    exact hId.symm
  refine ⟨![u0, u1], ![lam0, lam1], ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using huSum
  · intro i; fin_cases i
    · simpa using hu0Eig
    · simpa using hu1Eig

/-- **Unconditional Non-Vanishing Off-Diagonal Alice Block (`K_A ≠ 0`):**
Under `hEqA` and `ctx.hTO_not_same_ray_A`, the off-diagonal block `ω (0, b) (1, d)` cannot vanish
identically (unconditionally eliminating `I / 4` and all `(I / 2) ⊗ L_0` states!). -/
theorem b2r3_3b3_offDiagBlockA_ne_zero [Nonempty B] (ctx : QuantumContext B)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d)) :
    ∃ b d : Qubit, ctx.ω.matrix (0, b) (1, d) ≠ 0 := by
  by_contra hAll; push_neg at hAll
  have h10 : ∀ b d : Qubit, ctx.ω.matrix (1, b) (0, d) = 0 := by
    intro b d
    have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, b)) (0, d)
    simp only [Matrix.conjTranspose_apply] at hH
    rw [← hH, hAll d b, star_zero]
  let L0 : QMat := diagBlockA0 ctx.ω.matrix
  have hL0Pos : L0.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext b d
      have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (0, b)) (0, d)
      simpa [L0, diagBlockA0, Matrix.conjTranspose_apply] using hH
    · let y : Path → ℂ := fun p => if p.1 = 0 then x p.2 else 0
      have hEq : star x ⬝ᵥ L0.mulVec x = star y ⬝ᵥ ctx.ω.matrix.mulVec y := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          y, L0, diagBlockA0, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
          star_zero, zero_mul, mul_zero, add_zero]
      rw [hEq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 y
  let U : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  have hUl : Uᴴ * U = 1 := by
    calc Uᴴ * U = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (ctx.LA 0)ᴴ * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one]
      _ = 1 := (ctx.hLA_unit 0).1
  have hUr : U * Uᴴ = 1 := by
    calc U * Uᴴ = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (ctx.LA 1)ᴴ * ctx.LA 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one]
      _ = 1 := (ctx.hLA_unit 1).1
  obtain ⟨u, μ, huSum, huEig⟩ := exists_orthonormal_eigenbasis_two U hUl hUr
  refine ctx.hTO_not_same_ray_A u (fun _ => L0) (fun _ => hL0Pos) ?_ ?_
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hKron : (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ L0) (a1, b1) (a2, b2) =
        (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i))) a1 a2 * L0 b1 b2 := by
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [hKron, huSum, Matrix.one_apply]
    fin_cases a1 <;> fin_cases a2
    · simp [L0, diagBlockA0]
    · simp [hAll b1 b2]
    · simp [h10 b1 b2]
    · simp [L0, diagBlockA0, hEqA b1 b2]
  · intro i
    refine ⟨μ i, ?_⟩
    have h1 := congrArg (ctx.LA 1).mulVec (huEig i)
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul,
      Matrix.mulVec_smul] at h1
    exact h1

/-- **Unconditional Non-Vanishing Off-Diagonal Bob Block (`K_B ≠ 0`):**
Exact `ctx.swap` mirror of `b2r3_3b3_offDiagBlockA_ne_zero`. -/
theorem b2r3_3b3_offDiagBlockB_ne_zero [Nonempty B] (ctx : QuantumContext B)
    (hEqB : ∀ a c : Qubit, ctx.ω.matrix (a, 0) (c, 0) = ctx.ω.matrix (a, 1) (c, 1)) :
    ∃ a c : Qubit, ctx.ω.matrix (a, 0) (c, 1) ≠ 0 := by
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  obtain ⟨a, c, hne⟩ := b2r3_3b3_offDiagBlockA_ne_zero ctx.swap hEqASwap
  exact ⟨a, c, by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hne⟩

/-! ### Section 3: Universal `DiagZero` & Consistent Monomial-Gauge `False` Theorems -/

/-- Exact trace bridge: `compressedEffect ω T k a b = (matterBlock ω T k b a).trace`. -/
private lemma compressedEffect_eq_trace_matterBlock (ω : PMat) (T : Gate B) (k a b : Bus B) :
    compressedEffect ω T k a b = (matterBlock ω T k b a).trace := by
  simp only [compressedEffect, matterBlock, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
  have hInner (p q : Path) :
      (∑ x : Whole (Bus B),
        (∑ y : Whole (Bus B), star (T y (q, a)) *
          ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) y x) * T x (p, b)) =
      ∑ r : Path, star (T (r, k) (q, a)) * T (r, k) (p, b) := by
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single r]
        · simp [Matrix.kroneckerMap_apply]
        · intro s _ hs; simp [Matrix.kroneckerMap_apply, hs]
        · simp
      · intro l _ hl
        refine Finset.sum_eq_zero fun s _ => by simp [Matrix.kroneckerMap_apply, hl.symm]
      · simp
    · intro l _ hl
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : ∑ z : Whole (Bus B), star (T z (q, a)) *
          ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) z (r, l) = 0 :=
        Finset.sum_eq_zero fun z _ => by simp [Matrix.kroneckerMap_apply, hl.symm]
      rw [h0, zero_mul]
    · simp
  simp_rw [hInner, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext q
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- **Universal `DiagZero` → `False` Theorem:**
If every off-diagonal `matterBlock ctx.ω.matrix ctx.T k b a` (`a ≠ b`) is traceless, then every
`compressedEffect ctx.ω.matrix ctx.T k` is strictly diagonal, contradicting `hKern` + `H ≠ 0`! -/
theorem b2r3_3b3_diagZero_false [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hTr0 : ∀ k a b : Bus B, a ≠ b → (matterBlock ctx.ω.matrix ctx.T k b a).trace = 0) :
    False := by
  have hEx : ∃ r₀ s₀ : Bus B, H r₀ s₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hNe (Matrix.ext fun r s => hAll r s)
  obtain ⟨r₀, s₀, hPivot⟩ := hEx
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single s₀ r₀ (1 : ℂ)
  have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun j => ?_, fun c => ?_⟩
    · simp only [X, Matrix.trace_mul_single, op_smul_eq_smul, one_smul]
      rw [compressedEffect_eq_trace_matterBlock, hTr0 j r₀ s₀ hrs]
    · simp only [X, Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply, if_neg hrs,
        op_smul_eq_smul, one_smul]
  have hHX0 : (H * X).trace = 0 := ((hKern X).mp hInK).2
  simp only [X, Matrix.trace_mul_single, op_smul_eq_smul, one_smul] at hHX0
  exact hPivot hHX0

/-- Consistent per-wire monomial frame gauge `(UA, VB)` for a legal word `w`:
every `siteA` split wire has monomial `UA` and matching `VB`, every `siteA` local wire
transports `UA` monomially and preserves `VB`, and symmetrically for `siteB`! -/
def IsConsistentMonomialGauge (w : List (LocalLetter B)) : Prop :=
  ∃ (UA VB : Bus B → QMat),
    (∀ k, (UA k)ᴴ * UA k = 1 ∧ UA k * (UA k)ᴴ = 1 ∧ (VB k)ᴴ * VB k = 1 ∧ VB k * (VB k)ᴴ = 1) ∧
    (∀ g, LocalLetter.siteA g ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal g S ∧
      (∀ x, x ∉ S → ∀ m U, (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) →
        IsZNorm2 ((UA m)ᴴ * U * UA x) ∧ VB m = VB x) ∧
      (∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
        (∀ b k, g (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
        (∀ b k, g (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
        (∀ b k, g (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
        (∀ b k, g (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
        IsZNorm2 (UA u) ∧ IsZNorm2 (UA j) ∧ IsZNorm2 (UA m0) ∧ IsZNorm2 (UA m1) ∧
        VB m0 = VB u ∧ VB m1 = VB u ∧ VB u = VB j)) ∧
    (∀ h, LocalLetter.siteB h ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal h S ∧
      (∀ x, x ∉ S → ∀ m V, (∀ c k a, h (c, k) (a, x) = if k = m then V c a else 0) →
        IsZNorm2 ((VB m)ᴴ * V * VB x) ∧ UA m = UA x) ∧
      (∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
        (∀ b k, h (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
        (∀ b k, h (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
        (∀ b k, h (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
        (∀ b k, h (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
        IsZNorm2 (VB u) ∧ IsZNorm2 (VB j) ∧ IsZNorm2 (VB m0) ∧ IsZNorm2 (VB m1) ∧
        UA m0 = UA u ∧ UA m1 = UA u ∧ UA u = UA j))

/-- A word whose local wire blocks are all monomial (`IsZNorm2`) trivially satisfies
`IsConsistentMonomialGauge` with the constant identity gauge `UA = VB = fun _ => 1`! -/
def IsMonomialLocalWord (w : List (LocalLetter B)) : Prop :=
  (∀ g, LocalLetter.siteA g ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal g S ∧
    ∀ x, x ∉ S → ∀ m U, (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) → IsZNorm2 U) ∧
  (∀ h, LocalLetter.siteB h ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal h S ∧
    ∀ x, x ∉ S → ∀ m V, (∀ c k a, h (c, k) (a, x) = if k = m then V c a else 0) → IsZNorm2 V)

theorem isConsistentMonomialGauge_of_monomialLocalWord {w : List (LocalLetter B)}
    (hMon : IsMonomialLocalWord w) : IsConsistentMonomialGauge w := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => by simp, ?_, ?_⟩
  · intro g hg
    obtain ⟨S, hS, hLoc⟩ := hMon.1 g hg
    refine ⟨S, hS, fun x hx m U hCol => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    · simpa using hLoc x hx m U hCol
    · exact ⟨isZNorm2_one, isZNorm2_one, isZNorm2_one, isZNorm2_one, rfl, rfl, rfl⟩
  · intro h hh
    obtain ⟨S, hS, hLoc⟩ := hMon.2 h hh
    refine ⟨S, hS, fun x hx m V hCol => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    · simpa using hLoc x hx m V hCol
    · exact ⟨isZNorm2_one, isZNorm2_one, isZNorm2_one, isZNorm2_one, rfl, rfl, rfl⟩

private lemma znorm_conj_diag_zero_left (U : QMat) (hU : IsZNorm2 U)
    (M : PMat) (hDiag0 : ∀ p : Path, M p p = 0) (a b : Qubit) :
    ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) (a, b) (a, b) = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have h1 : ∀ x : Qubit,
      (∑ y : Qubit, (∑ p1 : Qubit, ∑ p2 : Qubit, (U a p1 * if b = p2 then 1 else 0) * M (p1, p2) (x, y)) *
        star (U a x * if b = y then 1 else 0)) =
      (∑ p1 : Qubit, U a p1 * M (p1, b) (x, b)) * star (U a x) := by
    intro x
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro p2 _ hp2; simp [Ne.symm hp2]
      · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp_rw [h1]
  rcases hU with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · fin_cases a <;> simp [Fin.sum_univ_two, h00, h11, hDiag0]
  · fin_cases a <;> simp [Fin.sum_univ_two, h01, h10, hDiag0]

private lemma znorm_conj_diag_zero_right (V : QMat) (hV : IsZNorm2 V)
    (M : PMat) (hDiag0 : ∀ p : Path, M p p = 0) (a b : Qubit) :
    (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) (a, b) (a, b) = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · have h1 : ∀ y : Qubit,
        (∑ p1 : Qubit, ∑ p2 : Qubit, ((if a = p1 then (1 : ℂ) else 0) * V b p2) * M (p1, p2) (a, y)) =
        ∑ p2 : Qubit, V b p2 * M (a, p2) (a, y) := by
      intro y
      rw [Finset.sum_eq_single a]
      · simp
      · intro p1 _ hp1; simp [Ne.symm hp1]
      · simp
    simp_rw [h1]
    simp only [↓reduceIte, one_mul]
    rcases hV with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · fin_cases b <;> simp [Fin.sum_univ_two, h00, h11, hDiag0]
    · fin_cases b <;> simp [Fin.sum_univ_two, h01, h10, hDiag0]
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · simp

private lemma isZNorm2_conjTranspose {U : QMat} (hU : IsZNorm2 U) : IsZNorm2 Uᴴ := by
  rcases hU with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
  · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩

private lemma splitOrLocal_row_cases (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B))
    (hS : IsR3SplitOrLocal g S) (m : Bus B) :
    (∃ (x : Bus B) (U : QMat), x ∉ S ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) ∧
      (∀ c a y, y ≠ x → g (c, m) (a, y) = 0)) ∨
    (∃ (u j m0 m1 : Bus B) (c : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      u ∈ S ∧ j ≠ u ∧ m0 ≠ m1 ∧ (m = m0 ∨ m = m1) ∧
      φ0 * star φ0 = 1 ∧ φ1 * star φ1 = 1 ∧ ψ0 * star ψ0 = 1 ∧ ψ1 * star ψ1 = 1 ∧
      (∀ b k, g (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) ∧
      (∀ b k, g (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) ∧
      (∀ b k, g (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) ∧
      (∀ b k, g (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) ∧
      (∀ b a y, y ≠ u → y ≠ j → g (b, m) (a, y) = 0)) := by
  -- Row (0, m) is unit norm, so some column (a₀, x₀) has g (0, m) (a₀, x₀) ≠ 0
  have hRowNz : ∃ a₀ : Qubit, ∃ x₀ : Bus B, g (0, m) (a₀, x₀) ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have h1 := congrFun (congrFun hgr (0, m)) (0, m)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
  obtain ⟨a₀, x₀, hx₀⟩ := hRowNz
  by_cases hMem : x₀ ∈ S
  · obtain ⟨j, c, m0, m1, φ0, φ1, ψ0, ψ1, hju, _, hm01, hφ0, hφ1, hψ0, hψ1, _,
      hU0, hU1, hJ0, hJ1⟩ := hS.2 x₀ hMem
    have hmEq : m = m0 ∨ m = m1 := by
      fin_cases a₀
      · by_contra hNot; push_neg at hNot; exact hx₀ (by simp [hU0, hNot.1])
      · by_contra hNot; push_neg at hNot; exact hx₀ (by simp [hU1, hNot.2])
    have hRowZ : ∀ b a y, y ≠ x₀ → y ≠ j → g (b, m) (a, y) = 0 := by
      intro b a y hyx hyj
      -- Row (b, m) already has unit-norm entry at (0 or 1, x₀ or j)
      have hUnitHit : ∃ z₀ : Qubit × Bus B, (z₀.2 = x₀ ∨ z₀.2 = j) ∧
          g (b, m) z₀ * star (g (b, m) z₀) = 1 := by
        rcases hmEq with rfl | rfl
        · by_cases hbc : b = c
          · subst hbc; exact ⟨(0, x₀), Or.inl rfl, by rw [hU0, if_pos ⟨rfl, rfl⟩]; exact hφ0⟩
          · have hbc' : b = 1 - c := by fin_cases b <;> fin_cases c <;> simp_all
            subst hbc'; exact ⟨(0, j), Or.inr rfl, by rw [hJ0, if_pos ⟨rfl, rfl⟩]; exact hψ0⟩
        · by_cases hbc : b = c
          · subst hbc; exact ⟨(1, x₀), Or.inl rfl, by rw [hU1, if_pos ⟨rfl, rfl⟩]; exact hφ1⟩
          · have hbc' : b = 1 - c := by fin_cases b <;> fin_cases c <;> simp_all
            subst hbc'; exact ⟨(1, j), Or.inr rfl, by rw [hJ1, if_pos ⟨rfl, rfl⟩]; exact hψ1⟩
      obtain ⟨z₀, hz₀, hNorm1⟩ := hUnitHit
      have hRowNorm : ∑ w : Qubit × Bus B, g (b, m) w * star (g (b, m) w) = 1 := by
        have h := congrFun (congrFun hgr (b, m)) (b, m)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hNorm1] at hRowNorm
      have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (g (b, m) w * star (g (b, m) w)).re = 0 := by
        have h1 : ∑ w ∈ Finset.univ.erase z₀, g (b, m) w * star (g (b, m) w) = 0 :=
          add_left_cancel (hRowNorm.trans (add_zero 1).symm)
        have h2 := congrArg Complex.re h1
        simpa using h2
      have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (g (b, m) w * star (g (b, m) w)).re := fun w _ => by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]
        nlinarith
      have hne : (a, y) ≠ z₀ := fun he => by
        have h2 : y = z₀.2 := congrArg Prod.snd he
        rcases hz₀ with h | h
        · exact hyx (h2.trans h)
        · exact hyj (h2.trans h)
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 (a, y)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add] at hTerm
      exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    exact Or.inr ⟨x₀, j, m0, m1, c, φ0, φ1, ψ0, ψ1, hMem, hju, hm01, hmEq,
      hφ0, hφ1, hψ0, hψ1, hU0, hU1, hJ0, hJ1, hRowZ⟩
  · obtain ⟨mu, U, hUl, hUr, hCol⟩ := hS.1 x₀ hMem
    have hmu : mu = m := by
      by_contra hne; exact hx₀ (by rw [hCol 0 m a₀, if_neg (Ne.symm hne)])
    subst mu
    have hRowZ : ∀ c a y, y ≠ x₀ → g (c, m) (a, y) = 0 := by
      intro c a y hyx
      have hRowNorm : ∑ z : Qubit × Bus B, g (c, m) z * star (g (c, m) z) = 1 := by
        have h := congrFun (congrFun hgr (c, m)) (c, m)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      have hXNorm : ∑ a' : Qubit, g (c, m) (a', x₀) * star (g (c, m) (a', x₀)) = 1 := by
        have h := congrFun (congrFun hUr c) c
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hCol] using h
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hXNorm] at hRowNorm
      have hRest : ∑ y' ∈ Finset.univ.erase x₀, ∑ a' : Qubit,
          (g (c, m) (a', y') * star (g (c, m) (a', y'))).re = 0 := by
        have h1 : ∑ y' ∈ Finset.univ.erase x₀, ∑ a' : Qubit,
            g (c, m) (a', y') * star (g (c, m) (a', y')) = 0 :=
          add_left_cancel (hRowNorm.trans (add_zero 1).symm)
        have h2 := congrArg Complex.re h1
        simpa using h2
      have hnn1 : ∀ y' ∈ Finset.univ.erase x₀,
          0 ≤ ∑ a' : Qubit, (g (c, m) (a', y') * star (g (c, m) (a', y'))).re := fun y' _ =>
        Finset.sum_nonneg fun a' _ => by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
            sub_neg_eq_add]
          nlinarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hRest y
        (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩)
      have hnn2 : ∀ a' ∈ (Finset.univ : Finset Qubit),
          0 ≤ (g (c, m) (a', y) * star (g (c, m) (a', y))).re := fun a' _ => by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]
        nlinarith
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hy0 a (Finset.mem_univ a)
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add] at ha0
      exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    exact Or.inl ⟨x₀, U, hMem, hUl, hUr, hCol, hRowZ⟩

private lemma frame_diag_zero_step_siteA
    (ω : PMat) (W : Gate B) (UA VB : Bus B → QMat)
    (hFrame : ∀ k, (UA k)ᴴ * UA k = 1 ∧ UA k * (UA k)ᴴ = 1 ∧ (VB k)ᴴ * VB k = 1 ∧ VB k * (VB k)ᴴ = 1)
    (hIH : ∀ k a b : Bus B, a ≠ b → ∀ p : Path,
      ((UA k ⊗ₖ VB k)ᴴ * matterBlock ω W k b a * (UA k ⊗ₖ VB k)) p p = 0)
    (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (hLoc : ∀ x, x ∉ S → ∀ m U, (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) →
      IsZNorm2 ((UA m)ᴴ * U * UA x) ∧ VB m = VB x)
    (hSplit : ∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
      (∀ b k, g (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
      (∀ b k, g (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
      (∀ b k, g (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
      (∀ b k, g (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
      IsZNorm2 (UA u) ∧ IsZNorm2 (UA j) ∧ IsZNorm2 (UA m0) ∧ IsZNorm2 (UA m1) ∧
      VB m0 = VB u ∧ VB m1 = VB u ∧ VB u = VB j) :
    ∀ m a b : Bus B, a ≠ b → ∀ p : Path,
      ((UA m ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * (UA m ⊗ₖ VB m)) p p = 0 := by
  intro m a b hab ⟨p1, p2⟩
  rcases splitOrLocal_row_cases g hgr S hS m with
    ⟨x, U, hx, _, _, hCol, hRowZ⟩ |
    ⟨u, j, m0, m1, c, φ0, φ1, ψ0, ψ1, huS, hju, hm01, hmEq, _, _, _, _, hU0, hU1, hJ0, hJ1, hRowZ⟩
  · -- Local output wire m <- x with Alice unitary U
    obtain ⟨hZ, hVB⟩ := hLoc x hx m U hCol
    have hBlk : ∀ r : Bus B,
        columnBlock (localLiftA g * W) m r = (U ⊗ₖ (1 : QMat)) * columnBlock W x r := by
      intro r; ext ⟨a1, b1⟩ q
      simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        have hL : (∑ a' : Qubit, ∑ b' : Qubit,
            localLiftA g ((a1, b1), m) ((a', b'), x) * W ((a', b'), x) (q, r)) =
            ∑ a' : Qubit, U a1 a' * W ((a', b1), x) (q, r) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single b1]
          · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hCol]
          · intro b' _ hb'; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb']
          · simp
        have hR : (∑ a' : Qubit, ∑ b' : Qubit,
            (U a1 a' * if b1 = b' then (1 : ℂ) else 0) * W ((a', b'), x) (q, r)) =
            ∑ a' : Qubit, U a1 a' * W ((a', b1), x) (q, r) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single b1]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · simp
        rw [hL, hR]
      · intro y _ hy
        refine Finset.sum_eq_zero fun z _ => ?_
        rcases z with ⟨a', b'⟩
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ a1 a' y hy]
      · simp
    have hMat : matterBlock ω (localLiftA g * W) m b a =
        (U ⊗ₖ (1 : QMat)) * matterBlock ω W x b a * (U ⊗ₖ (1 : QMat))ᴴ := by
      simp only [matterBlock, hBlk, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hMat]
    let M0 : PMat := (UA x ⊗ₖ VB x)ᴴ * matterBlock ω W x b a * (UA x ⊗ₖ VB x)
    let U' : QMat := (UA m)ᴴ * U * UA x
    have hEqM : (UA m ⊗ₖ VB m)ᴴ * ((U ⊗ₖ (1 : QMat)) * matterBlock ω W x b a * (U ⊗ₖ (1 : QMat))ᴴ) *
        (UA m ⊗ₖ VB m) = (U' ⊗ₖ (1 : QMat)) * M0 * (U' ⊗ₖ (1 : QMat))ᴴ := by
      have hL : (UA m ⊗ₖ VB m)ᴴ * (U ⊗ₖ (1 : QMat)) = (U' ⊗ₖ (1 : QMat)) * (UA x ⊗ₖ VB x)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hVB]
        congr 1
        · dsimp only [U']
          rw [Matrix.mul_assoc, Matrix.mul_assoc, (hFrame x).2.1, Matrix.mul_one]
        · rw [Matrix.mul_one, Matrix.one_mul]
      have hR : (U ⊗ₖ (1 : QMat))ᴴ * (UA m ⊗ₖ VB m) = (UA x ⊗ₖ VB x) * (U' ⊗ₖ (1 : QMat))ᴴ := by
        have h := congrArg Matrix.conjTranspose hL
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
      dsimp only [M0]
      calc (UA m ⊗ₖ VB m)ᴴ * ((U ⊗ₖ (1 : QMat)) * matterBlock ω W x b a * (U ⊗ₖ (1 : QMat))ᴴ) *
            (UA m ⊗ₖ VB m)
          = ((UA m ⊗ₖ VB m)ᴴ * (U ⊗ₖ (1 : QMat))) * matterBlock ω W x b a *
            ((U ⊗ₖ (1 : QMat))ᴴ * (UA m ⊗ₖ VB m)) := by simp only [Matrix.mul_assoc]
        _ = ((U' ⊗ₖ (1 : QMat)) * (UA x ⊗ₖ VB x)ᴴ) * matterBlock ω W x b a *
            ((UA x ⊗ₖ VB x) * (U' ⊗ₖ (1 : QMat))ᴴ) := by rw [hL, hR]
        _ = (U' ⊗ₖ (1 : QMat)) * ((UA x ⊗ₖ VB x)ᴴ * matterBlock ω W x b a * (UA x ⊗ₖ VB x)) *
            (U' ⊗ₖ (1 : QMat))ᴴ := by simp only [Matrix.mul_assoc]
    rw [hEqM]
    exact znorm_conj_diag_zero_left U' hZ M0 (hIH x a b hab) p1 p2
  · -- Split output wire m ∈ {m0, m1} from (u, j) → (m0, m1)
    obtain ⟨hZu, hZj, hZm0, hZm1, hVBm0, hVBm1, hVBuj⟩ :=
      hSplit u huS j c m0 m1 φ0 φ1 ψ0 ψ1 hU0 hU1 hJ0 hJ1
    have hZm : IsZNorm2 (UA m) := hmEq.elim (fun h => h ▸ hZm0) (fun h => h ▸ hZm1)
    have hVBm : VB m = VB u := hmEq.elim (fun h => h ▸ hVBm0) (fun h => h ▸ hVBm1)
    -- Reduce to showing ((1 ⊗ VB m)ᴴ * matterBlock (g * W) m b a * (1 ⊗ VB m)) has zero diagonal!
    have hMain : ∀ q1 q2 : Qubit,
        (((1 : QMat) ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * ((1 : QMat) ⊗ₖ VB m))
          (q1, q2) (q1, q2) = 0 := by
      intro q1 q2
      -- First: for any wire w ∈ {u, j}, ((1 ⊗ VB w)ᴴ * matterBlock ω W w b a * (1 ⊗ VB w)) has zero diagonal!
      have hDiagW : ∀ w : Bus B, IsZNorm2 (UA w) → ∀ a0 b0 : Qubit,
          (((1 : QMat) ⊗ₖ VB w)ᴴ * matterBlock ω W w b a * ((1 : QMat) ⊗ₖ VB w)) (a0, b0) (a0, b0) = 0 := by
        intro w hZw a0 b0
        let Mw : PMat := (UA w ⊗ₖ VB w)ᴴ * matterBlock ω W w b a * (UA w ⊗ₖ VB w)
        have hEqMw : ((1 : QMat) ⊗ₖ VB w)ᴴ * matterBlock ω W w b a * ((1 : QMat) ⊗ₖ VB w) =
            (UA w ⊗ₖ (1 : QMat)) * Mw * (UA w ⊗ₖ (1 : QMat))ᴴ := by
          have hL : (UA w ⊗ₖ (1 : QMat)) * (UA w ⊗ₖ VB w)ᴴ = ((1 : QMat) ⊗ₖ VB w)ᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
              ← Matrix.mul_kronecker_mul, (hFrame w).2.1, Matrix.one_mul, Matrix.conjTranspose_one]
          have hR : (UA w ⊗ₖ VB w) * (UA w ⊗ₖ (1 : QMat))ᴴ = (1 : QMat) ⊗ₖ VB w := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (hFrame w).2.1,
              Matrix.conjTranspose_one, Matrix.mul_one]
          dsimp only [Mw]
          calc ((1 : QMat) ⊗ₖ VB w)ᴴ * matterBlock ω W w b a * ((1 : QMat) ⊗ₖ VB w)
              = ((UA w ⊗ₖ (1 : QMat)) * (UA w ⊗ₖ VB w)ᴴ) * matterBlock ω W w b a *
                ((UA w ⊗ₖ VB w) * (UA w ⊗ₖ (1 : QMat))ᴴ) := by rw [hL, hR]
            _ = (UA w ⊗ₖ (1 : QMat)) * ((UA w ⊗ₖ VB w)ᴴ * matterBlock ω W w b a * (UA w ⊗ₖ VB w)) *
                (UA w ⊗ₖ (1 : QMat))ᴴ := by simp only [Matrix.mul_assoc]
        rw [hEqMw]
        exact znorm_conj_diag_zero_left (UA w) hZw Mw (hIH w a b hab) a0 b0
      -- For fixed Alice row q1 on output wire m, g (q1, m) selects ONLY ONE (a_in, w_in) ∈ {(0/1, u), (0/1, j)}!
      have hSelect : ∃ (a_in : Qubit) (w_in : Bus B) (ph : ℂ),
          (w_in = u ∨ w_in = j) ∧
          ∀ (r : Bus B) (b1 : Qubit) (q : Path),
            (localLiftA g * W) ((q1, b1), m) (q, r) = ph * W ((a_in, b1), w_in) (q, r) := by
        have hColOf (a_in : Qubit) (w_in : Bus B) (ph : ℂ)
            (hgOnly : ∀ a' y, g (q1, m) (a', y) = if a' = a_in ∧ y = w_in then ph else 0) :
            ∀ (r : Bus B) (b1 : Qubit) (q : Path),
              (localLiftA g * W) ((q1, b1), m) (q, r) = ph * W ((a_in, b1), w_in) (q, r) := by
          intro r b1 q
          simp only [Matrix.mul_apply]
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
            Finset.sum_eq_single w_in]
          · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a_in]
            · rw [Finset.sum_eq_single b1]
              · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hgOnly]
              · intro b' _ hb'; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb']
              · simp
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => by
                simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hgOnly, ha']
            · simp
          · intro y _ hy
            refine Finset.sum_eq_zero fun z _ => by
              rcases z with ⟨a', b'⟩
              simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hgOnly, hy]
          · simp
        have hNeC : c ≠ 1 - c := by fin_cases c <;> decide
        have hQ2 : ∀ x : Qubit, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> decide
        have hQ1Cases : q1 = c ∨ q1 = 1 - c := by fin_cases q1 <;> fin_cases c <;> decide
        rcases hmEq with hm0 | hm1
        · subst m
          rcases hQ1Cases with hqc | hqc
          · subst q1
            refine ⟨0, u, φ0, Or.inl rfl, hColOf 0 u φ0 fun a' y => ?_⟩
            by_cases hyu : y = u
            · subst y; rcases hQ2 a' with rfl | rfl
              · rw [hU0]; simp
              · rw [hU1]; simp [hm01]
            · by_cases hyj : y = j
              · subst y; rcases hQ2 a' with rfl | rfl
                · rw [hJ0]; simp [hNeC, hyu]
                · rw [hJ1]; simp [hNeC, hyu]
              · rw [hRowZ c a' y hyu hyj]; simp [hyu]
          · subst q1
            refine ⟨0, j, ψ0, Or.inr rfl, hColOf 0 j ψ0 fun a' y => ?_⟩
            by_cases hyj : y = j
            · subst y; rcases hQ2 a' with rfl | rfl
              · rw [hJ0]; simp
              · rw [hJ1]; simp [hm01]
            · by_cases hyu : y = u
              · subst y; rcases hQ2 a' with rfl | rfl
                · rw [hU0]; simp [hNeC.symm, hyj]
                · rw [hU1]; simp [hNeC.symm, hyj]
              · rw [hRowZ (1 - c) a' y hyu hyj]; simp [hyj]
        · subst m
          rcases hQ1Cases with hqc | hqc
          · subst q1
            refine ⟨1, u, φ1, Or.inl rfl, hColOf 1 u φ1 fun a' y => ?_⟩
            by_cases hyu : y = u
            · subst y; rcases hQ2 a' with rfl | rfl
              · rw [hU0]; simp [hm01.symm]
              · rw [hU1]; simp
            · by_cases hyj : y = j
              · subst y; rcases hQ2 a' with rfl | rfl
                · rw [hJ0]; simp [hNeC, hyu]
                · rw [hJ1]; simp [hNeC, hyu]
              · rw [hRowZ c a' y hyu hyj]; simp [hyu]
          · subst q1
            refine ⟨1, j, ψ1, Or.inr rfl, hColOf 1 j ψ1 fun a' y => ?_⟩
            by_cases hyj : y = j
            · subst y; rcases hQ2 a' with rfl | rfl
              · rw [hJ0]; simp [hm01.symm]
              · rw [hJ1]; simp
            · by_cases hyu : y = u
              · subst y; rcases hQ2 a' with rfl | rfl
                · rw [hU0]; simp [hNeC.symm, hyj]
                · rw [hU1]; simp [hNeC.symm, hyj]
              · rw [hRowZ (1 - c) a' y hyu hyj]; simp [hyj]
      obtain ⟨a_in, w_in, ph, hw_in, hEntry⟩ := hSelect
      have hVBw : VB m = VB w_in := by
        rcases hw_in with rfl | rfl
        · exact hVBm
        · exact hVBm.trans hVBuj
      have hZw : IsZNorm2 (UA w_in) := hw_in.elim (fun h => h ▸ hZu) (fun h => h ▸ hZj)
      -- Expand diagonal entry (q1, q2) of ((1 ⊗ VB m)ᴴ * matterBlock (g * W) m b a * (1 ⊗ VB m))!
      have hScalarEq :
          (((1 : QMat) ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * ((1 : QMat) ⊗ₖ VB m))
            (q1, q2) (q1, q2) =
          (ph * star ph) *
            (((1 : QMat) ⊗ₖ VB w_in)ᴴ * matterBlock ω W w_in b a * ((1 : QMat) ⊗ₖ VB w_in))
              (a_in, q2) (a_in, q2) := by
        rw [hVBw]
        have hEval : ∀ (M : PMat) (q0 : Qubit),
            (((1 : QMat) ⊗ₖ VB w_in)ᴴ * M * ((1 : QMat) ⊗ₖ VB w_in)) (q0, q2) (q0, q2) =
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (VB w_in d1 q2) * M (q0, d1) (q0, d2) * VB w_in d2 q2 := by
          intro M q0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single q0]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            have hIn : (∑ x : Qubit, ∑ d1 : Qubit,
                star ((if x = q0 then (1 : ℂ) else 0) * VB w_in d1 q2) * M (x, d1) (q0, d2)) =
                ∑ d1 : Qubit, star (VB w_in d1 q2) * M (q0, d1) (q0, d2) := by
              rw [Finset.sum_eq_single q0]
              · simp
              · intro x _ hx; refine Finset.sum_eq_zero fun d1 _ => by simp [hx]
              · simp
            rw [hIn]
            simp only [↓reduceIte, one_mul, Finset.sum_mul]
          · intro x _ hx; refine Finset.sum_eq_zero fun d2 _ => by simp [hx]
          · simp
        rw [hEval, hEval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        have hCol1 (r : Bus B) (d : Qubit) (q : Path) :
            columnBlock (localLiftA g * W) m r (q1, d) q = ph * columnBlock W w_in r (a_in, d) q :=
          hEntry r d q
        have hMB : matterBlock ω (localLiftA g * W) m b a (q1, d1) (q1, d2) =
            (ph * star ph) * matterBlock ω W w_in b a (a_in, d1) (a_in, d2) := by
          simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, hCol1]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul']; ring
        rw [hMB]; ring
      rw [hScalarEq, hDiagW w_in hZw a_in q2, mul_zero]
    -- Conjugate by monomial (UA m)ᴴ on the left (using znorm_conj_diag_zero_left)!
    let M1 : PMat := ((1 : QMat) ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * ((1 : QMat) ⊗ₖ VB m)
    have hEqM1 : (UA m ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * (UA m ⊗ₖ VB m) =
        ((UA m)ᴴ ⊗ₖ (1 : QMat)) * M1 * ((UA m)ᴴ ⊗ₖ (1 : QMat))ᴴ := by
      have hL : ((UA m)ᴴ ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ VB m)ᴴ = (UA m ⊗ₖ VB m)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      have hR : ((1 : QMat) ⊗ₖ VB m) * ((UA m)ᴴ ⊗ₖ (1 : QMat))ᴴ = UA m ⊗ₖ VB m := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      dsimp only [M1]
      calc (UA m ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * (UA m ⊗ₖ VB m)
          = (((UA m)ᴴ ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ VB m)ᴴ) *
              matterBlock ω (localLiftA g * W) m b a *
            (((1 : QMat) ⊗ₖ VB m) * ((UA m)ᴴ ⊗ₖ (1 : QMat))ᴴ) := by rw [hL, hR]
        _ = ((UA m)ᴴ ⊗ₖ (1 : QMat)) *
              (((1 : QMat) ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftA g * W) m b a * ((1 : QMat) ⊗ₖ VB m)) *
            ((UA m)ᴴ ⊗ₖ (1 : QMat))ᴴ := by simp only [Matrix.mul_assoc]
    rw [hEqM1]
    exact znorm_conj_diag_zero_left (UA m)ᴴ (isZNorm2_conjTranspose hZm) M1
      (fun ⟨q1, q2⟩ => hMain q1 q2) p1 p2

private lemma frame_diag_zero_step_siteB
    (ω : PMat) (W : Gate B) (UA VB : Bus B → QMat)
    (hFrame : ∀ k, (UA k)ᴴ * UA k = 1 ∧ UA k * (UA k)ᴴ = 1 ∧ (VB k)ᴴ * VB k = 1 ∧ VB k * (VB k)ᴴ = 1)
    (hIH : ∀ k a b : Bus B, a ≠ b → ∀ p : Path,
      ((UA k ⊗ₖ VB k)ᴴ * matterBlock ω W k b a * (UA k ⊗ₖ VB k)) p p = 0)
    (h : SiteGate B) (hhr : h * hᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal h S)
    (hLoc : ∀ x, x ∉ S → ∀ m V, (∀ c k a, h (c, k) (a, x) = if k = m then V c a else 0) →
      IsZNorm2 ((VB m)ᴴ * V * VB x) ∧ UA m = UA x)
    (hSplit : ∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
      (∀ b k, h (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
      (∀ b k, h (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
      (∀ b k, h (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
      (∀ b k, h (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
      IsZNorm2 (VB u) ∧ IsZNorm2 (VB j) ∧ IsZNorm2 (VB m0) ∧ IsZNorm2 (VB m1) ∧
      UA m0 = UA u ∧ UA m1 = UA u ∧ UA u = UA j) :
    ∀ m a b : Bus B, a ≠ b → ∀ p : Path,
      ((UA m ⊗ₖ VB m)ᴴ * matterBlock ω (localLiftB h * W) m b a * (UA m ⊗ₖ VB m)) p p = 0 := by
  -- Reduce directly to `frame_diag_zero_step_siteA` via `swapPathMatrix` / `swapWholeMatrix`!
  let ωs : PMat := swapPathMatrix ω
  let Ws : Gate B := swapWholeMatrix W
  have hSwapMat : ∀ (X : Gate B) (k r s : Bus B),
      matterBlock ωs (swapWholeMatrix X) k r s = swapPathMatrix (matterBlock ω X k r s) := by
    intro X k r s; ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp only [matterBlock, ωs, swapPathMatrix, swapWholeMatrix, swapWholeEquiv,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap, Matrix.mul_apply,
      Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
    conv_rhs =>
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
    conv_rhs =>
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rfl
  have hSwapKron : ∀ (U V : QMat) (M : PMat) (b1 a1 : Qubit),
      ((V ⊗ₖ U)ᴴ * swapPathMatrix M * (V ⊗ₖ U)) (b1, a1) (b1, a1) =
      ((U ⊗ₖ V)ᴴ * M * (U ⊗ₖ V)) (a1, b1) (a1, b1) := by
    intro U V M b1 a1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    have hIn : (∑ q2 : Qubit, ∑ q1 : Qubit, star (V q2 b1 * U q1 a1) * M (q1, q2) (p1, p2)) =
        ∑ q1 : Qubit, ∑ q2 : Qubit, star (U q1 a1 * V q2 b1) * M (q1, q2) (p1, p2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => by
        rw [mul_comm (V q2 b1)]
    rw [hIn, mul_comm (V p2 b1)]
  have hSwapLift : swapWholeMatrix (localLiftB h * W) = localLiftA h * Ws := by
    ext ⟨⟨b1, a1⟩, k1⟩ ⟨⟨b2, a2⟩, k2⟩
    simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Matrix.mul_apply, Ws]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    simp [HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hIHs : ∀ k a b : Bus B, a ≠ b → ∀ p : Path,
      ((VB k ⊗ₖ UA k)ᴴ * matterBlock ωs Ws k b a * (VB k ⊗ₖ UA k)) p p = 0 := by
    intro k a b hab ⟨p1, p2⟩
    rw [hSwapMat W k b a, hSwapKron (UA k) (VB k) (matterBlock ω W k b a) p1 p2]
    exact hIH k a b hab (p2, p1)
  have hStep := frame_diag_zero_step_siteA ωs Ws VB UA
    (fun k => ⟨(hFrame k).2.2.1, (hFrame k).2.2.2, (hFrame k).1, (hFrame k).2.1⟩)
    hIHs h hhr S hS hLoc hSplit
  intro m a b hab ⟨p1, p2⟩
  rw [← hSwapKron (UA m) (VB m) (matterBlock ω (localLiftB h * W) m b a) p2 p1,
    ← hSwapMat (localLiftB h * W) m b a, hSwapLift]
  exact hStep m a b hab (p2, p1)

/-- **Universal Consistent Monomial-Gauge `False` Theorem (Zero `rank(ω)`/`hSliceA`/`D`!):**
Every `Is3B3LegalWord ctx w` admitting a consistent per-wire monomial frame gauge `(UA, VB)`
(covering ALL monomial-local words of arbitrary depth, ALL `4k`-cycles, `RayAB4`, `X10c`,
and all consistent-gauge non-monomial dressings) forces every `compressedEffect ω ctx.T k` to
be diagonal, immediately contradicting `hKern` + `H ≠ 0`! -/
theorem b2r3_3b3_monomial_gauge_false [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w)
    (hGauge : IsConsistentMonomialGauge w) :
    False := by
  obtain ⟨UA, VB, hFrame, hGA, hGB⟩ := hGauge
  have hInd : ∀ (p : List (LocalLetter B)),
      (∀ l ∈ p, l ∈ w) →
      ∀ k a b : Bus B, a ≠ b → ∀ q : Path,
        ((UA k ⊗ₖ VB k)ᴴ * matterBlock ctx.ω.matrix (localCircuit p) k b a * (UA k ⊗ₖ VB k)) q q = 0 := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _ k a b hab q
      have h0 : matterBlock ctx.ω.matrix (localCircuit ([] : List (LocalLetter B))) k b a = 0 := by
        ext r s
        simp only [localCircuit, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
          columnBlock, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hka : k = a
        · subst hka
          have hL0 : ∑ y : Path, (if (r, k) = (y, b) then (1 : ℂ) else 0) * ctx.ω.matrix y x = 0 :=
            Finset.sum_eq_zero fun y _ => by
              have hne : (r, k) ≠ (y, b) := fun h => hab (congrArg Prod.snd h)
              simp [hne]
          rw [hL0, zero_mul]
        · simp [hka]
      simp [h0]
    | append_singleton p ℓ ih =>
      intro hSub
      have hIH := ih fun l hl => hSub l (List.mem_append_left [ℓ] hl)
      have hℓw : ℓ ∈ w := hSub ℓ (List.mem_append_right p (List.mem_singleton_self ℓ))
      have hℓG : ℓ.toMatrix ∈ ctx.G := hMem ℓ hℓw
      have hSing : localCircuit [ℓ] = ℓ.toMatrix := by simp [localCircuit]
      rw [localCircuit_append, hSing]
      cases ℓ with
      | siteA g =>
        obtain ⟨S, hS, hLoc, hSplit⟩ := hGA g hℓw
        have hgr : g * gᴴ = 1 := by
          have hL : (localLiftA g)ᴴ * localLiftA g = 1 := (ctx.hG_unit _ hℓG).1
          exact mul_eq_one_comm.mp (localLiftA_unitary_left g hL)
        exact frame_diag_zero_step_siteA ctx.ω.matrix (localCircuit p) UA VB hFrame hIH
          g hgr S hS hLoc hSplit
      | siteB h =>
        obtain ⟨S, hS, hLoc, hSplit⟩ := hGB h hℓw
        have hhr : h * hᴴ = 1 := by
          have hL : (localLiftB h)ᴴ * localLiftB h = 1 := (ctx.hG_unit _ hℓG).1
          have h1 : hᴴ * h = 1 := by
            ext ⟨b1, m1⟩ ⟨b2, m2⟩
            have he := congrFun (congrFun hL ((0, b1), m1)) ((0, b2), m2)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he ⊢
            rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at he
            simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, ↓reduceIte, one_ne_zero,
              star_zero, zero_mul, Finset.sum_const_zero, add_zero] at he
            rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
            simpa using he
          exact mul_eq_one_comm.mp h1
        exact frame_diag_zero_step_siteB ctx.ω.matrix (localCircuit p) UA VB hFrame hIH
          h hhr S hS hLoc hSplit
  refine b2r3_3b3_diagZero_false ctx H hDiag hNe hKern fun k a b hab => ?_
  rw [hTerm]
  have hU : (UA k ⊗ₖ VB k) * (UA k ⊗ₖ VB k)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (hFrame k).2.1, (hFrame k).2.2.2,
      Matrix.one_kronecker_one]
  calc (matterBlock ctx.ω.matrix (localCircuit w) k b a).trace
      = (matterBlock ctx.ω.matrix (localCircuit w) k b a *
          ((UA k ⊗ₖ VB k) * (UA k ⊗ₖ VB k)ᴴ)).trace := by rw [hU, Matrix.mul_one]
    _ = ((UA k ⊗ₖ VB k)ᴴ * matterBlock ctx.ω.matrix (localCircuit w) k b a *
          (UA k ⊗ₖ VB k)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ∑ q : Path, ((UA k ⊗ₖ VB k)ᴴ * matterBlock ctx.ω.matrix (localCircuit w) k b a *
          (UA k ⊗ₖ VB k)) q q := rfl
    _ = 0 := Finset.sum_eq_zero fun q _ => hInd w (fun _ hl => hl) k a b hab q

/-- **Corollary: Every Monomial-Local Legal Word Contradicts Strict B2 (`H ≠ 0`) Directly!** -/
theorem b2r3_3b3_monomial_word_false [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w)
    (hMon : IsMonomialLocalWord w) :
    False :=
  b2r3_3b3_monomial_gauge_false ctx H hDiag hNe hKern w hMem hTerm
    (isConsistentMonomialGauge_of_monomialLocalWord hMon)

/-! ### Section 4: Controlled-Unitary PPT Congruence (`C-V` on `om_XX` / `om_XY`) -/

/-- Controlled-Bob unitary `|0⟩⟨0| ⊗ V0 + |1⟩⟨1| ⊗ V1`. -/
def ctrlBOp (V0 V1 : QMat) : PMat :=
  Matrix.of fun r c => if r.1 = c.1 then (if r.1 = 0 then V0 r.2 c.2 else V1 r.2 c.2) else 0

/-- **Exact Controlled-Unitary PPT Congruence:**
Under `hEqA`, if `V0 * diagBlockA0 ω * V0ᴴ = V1 * diagBlockA0 ω * V1ᴴ`, then the entangling
controlled unitary `ctrlBOp V0 V1` preserves PPT of `ω` via the exact congruence
`PT((C-V) ω (C-V)ᴴ) = ctrlBOp (star V1) (star V0) * PT(ω) * (ctrlBOp (star V1) (star V0))ᴴ`! -/
theorem b2r3_3b3_ctrlB_preserves_ppt (ω : PMat) (hPPT : (Classification.partialTranspose ω).PosSemidef)
    (hEqA : ∀ b d : Qubit, ω (0, b) (0, d) = ω (1, b) (1, d))
    (V0 V1 : QMat)
    (hSame : V0 * diagBlockA0 ω * V0ᴴ = V1 * diagBlockA0 ω * V1ᴴ) :
    (Classification.partialTranspose (ctrlBOp V0 V1 * ω * (ctrlBOp V0 V1)ᴴ)).PosSemidef := by
  let Wc : PMat := ctrlBOp (Matrix.of fun b1 b2 => star (V1 b1 b2))
    (Matrix.of fun b1 b2 => star (V0 b1 b2))
  have hCong : Classification.partialTranspose (ctrlBOp V0 V1 * ω * (ctrlBOp V0 V1)ᴴ) =
      Wc * Classification.partialTranspose ω * Wcᴴ := by
    have hV01 : ∀ b1 b2 : Qubit,
        (∑ y : Qubit, (∑ x : Qubit, V0 b1 x * ω (0, x) (0, y)) * star (V0 b2 y)) =
        (∑ y : Qubit, (∑ x : Qubit, V1 b1 x * ω (0, x) (0, y)) * star (V1 b2 y)) := by
      intro b1 b2
      have h := congrFun (congrFun hSame b1) b2
      simpa [diagBlockA0, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, ctrlBOp, Wc, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have hSimpL (a1' a2' b1' b2' : Qubit) :
        (∑ x1 : Qubit, ∑ x2 : Qubit,
          (∑ y1 : Qubit, ∑ y2 : Qubit,
            (if a1' = y1 then if a1' = 0 then V0 b1' y2 else V1 b1' y2 else 0) * ω (y1, y2) (x1, x2)) *
          star (if a2' = x1 then if a2' = 0 then V0 b2' x2 else V1 b2' x2 else 0)) =
        ∑ x2 : Qubit, (∑ y2 : Qubit, (if a1' = 0 then V0 b1' y2 else V1 b1' y2) * ω (a1', y2) (a2', x2)) *
          star (if a2' = 0 then V0 b2' x2 else V1 b2' x2) := by
      rw [Finset.sum_eq_single a2']
      · refine Finset.sum_congr rfl fun x2 _ => ?_
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single a1']
        · simp
        · intro y1 _ hy1; refine Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hy1]
        · simp
      · intro x1 _ hx1; refine Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hx1]
      · simp
    have hSimpR :
        (∑ x1 : Qubit, ∑ x2 : Qubit,
          (∑ y1 : Qubit, ∑ y2 : Qubit,
            (if a1 = y1 then if a1 = 0 then star (V1 b1 y2) else star (V0 b1 y2) else 0) *
              ω (y1, x2) (x1, y2)) *
          star (if a2 = x1 then if a2 = 0 then star (V1 b2 x2) else star (V0 b2 x2) else 0)) =
        ∑ x2 : Qubit, (∑ y2 : Qubit,
          (if a1 = 0 then star (V1 b1 y2) else star (V0 b1 y2)) * ω (a1, x2) (a2, y2)) *
          (if a2 = 0 then V1 b2 x2 else V0 b2 x2) := by
      rw [Finset.sum_eq_single a2]
      · refine Finset.sum_congr rfl fun x2 _ => ?_
        simp only [↓reduceIte]
        have hSt : star (if a2 = 0 then star (V1 b2 x2) else star (V0 b2 x2)) =
            if a2 = 0 then V1 b2 x2 else V0 b2 x2 := by
          fin_cases a2 <;> simp
        rw [hSt]
        congr 1
        rw [Finset.sum_eq_single a1]
        · simp
        · intro y1 _ hy1; refine Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hy1]
        · simp
      · intro x1 _ hx1; refine Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hx1]
      · simp
    rw [hSimpL a1 a2 b2 b1, hSimpR]
    fin_cases a1 <;> fin_cases a2
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [hV01 b2 b1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by ring
    · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by ring
    · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      have hEq1 : (∑ x2 : Qubit, (∑ y2 : Qubit, V1 b2 y2 * ω (1, y2) (1, x2)) * star (V1 b1 x2)) =
          (∑ x2 : Qubit, (∑ y2 : Qubit, V0 b2 y2 * ω (0, y2) (0, x2)) * star (V0 b1 x2)) := by
        rw [hV01 b2 b1]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun y2 _ => by rw [hEqA y2 x2]
      rw [hEq1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by
        rw [hEqA y2 x2]; ring
  rw [hCong]
  exact hPPT.mul_mul_conjTranspose_same Wc

/-! ### Section 5: Magic Identity (Arbitrary `siteB` Split Gate Preserves `busDiagAOp`) -/

/-- **Magic Identity (`siteB` Split Preservation of `busDiagAOp`):**
For ANY unitary `siteB` gate `h` (`IsR3SplitOrLocal h S`, arbitrary `S`!) and any Alice-operator
family `A : Qubit → QMat` indexed by a sector map `f : Bus B → Qubit` that is constant on every
split target pair of `h`, `(localLiftB h)ᴴ * busDiagAOp (fun k => A (f k)) * localLiftB h` is
EXACTLY `busDiagAOp (fun k => A (f' k))` with ZERO off-diagonal bus entries! -/
theorem b2r3_3b3_splitB_conj_busDiagAOp
    (h : SiteGate B) (hhl : hᴴ * h = 1) (_S : Set (Bus B)) (_hS : IsR3SplitOrLocal h _S)
    (A : Qubit → QMat) (f f' : Bus B → Qubit)
    (hPull : ∀ b m a k, h (b, m) (a, k) ≠ 0 → f m = f' k) :
    (localLiftB h)ᴴ * busDiagAOp (fun k => A (f k)) * localLiftB h =
      busDiagAOp (fun k => A (f' k)) := by
  ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, busDiagAOp, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [HeadlineShadowGQFTExclusion.localLiftB_apply]
  rw [Finset.sum_eq_single a2]
  · have hInner (d2 : Qubit) (m : Bus B) :
        (∑ z : Whole (Bus B),
          star (localLiftB h z ((a1, b1), x)) *
            if z.2 = m ∧ z.1.2 = d2 then A (f z.2) z.1.1 a2 else 0) =
        star (h (d2, m) (b1, x)) * A (f m) a1 a2 := by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single d2]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro m' _ hm'; simp [hm']
          · simp
        · intro d1 _ hd1; refine Finset.sum_eq_zero fun m' _ => by simp [hd1]
        · simp
      · intro c1 _ hc1
        refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun m' _ => by simp [hc1]
      · simp
    simp_rw [hInner]
    simp only [↓reduceIte, one_mul]
    have hFactor :
        (∑ d2 : Qubit, ∑ m : Bus B, star (h (d2, m) (b1, x)) * A (f m) a1 a2 * h (d2, m) (b2, y)) =
        A (f' y) a1 a2 * (∑ d2 : Qubit, ∑ m : Bus B, star (h (d2, m) (b1, x)) * h (d2, m) (b2, y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hnz : h (d2, m) (b2, y) = 0
      · simp [hnz]
      · rw [hPull d2 m b2 y hnz]; ring
    rw [hFactor]
    have hOrth : (∑ d2 : Qubit, ∑ m : Bus B, star (h (d2, m) (b1, x)) * h (d2, m) (b2, y)) =
        if (b1, x) = (b2, y) then (1 : ℂ) else 0 := by
      have he := congrFun (congrFun hhl (b1, x)) (b2, y)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type] using he
    rw [hOrth]
    by_cases hxy : x = y
    · subst hxy
      by_cases hbb : b1 = b2
      · subst hbb; simp
      · simp [hbb]
    · simp [hxy]
  · intro c2 _ hc2
    refine Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun m _ => by simp [hc2]
  · simp

/-! ### Section 6: Honest Cell-1 Reduction on `3B3_C1_RANK_GE3_V2` -/

/-- **Honest Reduced Cell-1 Return (`3B3_C1_RANK_GE3_V2`):**
Matches the exact `hC1` callback signature of frozen `b2r3_3b3_rank_2cell_partition`,
unconditionally discharging every word admitting a consistent monomial gauge (including ALL
monomial-local words of arbitrary depth, all `4k`-cycles, `RayAB4`, and `X10c` across arbitrary
bus `B`) while exposing ONLY the single remaining non-monomial-gauge branch `¬ IsConsistentMonomialGauge w`
together with unconditionally proved `K_A ≠ 0` and `K_B ≠ 0`! -/
theorem b2r3_3b3_cell1_rank_ge3_reduced [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (_hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (_hρ : ρ.PosSemidef)
    (_hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (_hCardB : 3 ≤ Fintype.card B)
    (_hDetA : (diagBlockA0 ctx.ω.matrix).det ≠ 0)
    (_hDetB : (diagBlockB0 ctx.ω.matrix).det ≠ 0)
    (_hNotAbs : ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
      (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)))
    (_p : List (LocalLetter B)) (_ℓ : LocalLetter B) (_suf : List (LocalLetter B))
    (_hw : w = _p ++ _ℓ :: _suf) (_hPairP : Is3B3PairWord ctx _p)
    (_hNotNext : ¬ Is3B3PairWord ctx (_p ++ [_ℓ]))
    (_c : GraphComp H hH) (_k : Bus B)
    (_hFailA : HasFailedTerminalACutMinor ctx.T (compOf H hH) _c _k)
    (_hFailB : HasFailedTerminalBCutMinor ctx.T (compOf H hH) _c _k)
    (_hCell1 : Cell3B3_RankGe3_V2 ctx)
    (hNonMonomial : ¬ IsConsistentMonomialGauge w →
      (∃ b d : Qubit, ctx.ω.matrix (0, b) (1, d) ≠ 0) →
      (∃ a c : Qubit, ctx.ω.matrix (a, 0) (c, 1) ≠ 0) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hG : IsConsistentMonomialGauge w
  · exact (b2r3_3b3_monomial_gauge_false ctx H hDiag hNe hKern w hLeg.1 hTerm hG).elim
  · exact hNonMonomial hG (b2r3_3b3_offDiagBlockA_ne_zero ctx hEqA)
      (b2r3_3b3_offDiagBlockB_ne_zero ctx hEqB)

end B2R33B3RankGe3Close

end SixBirdsQGGR.Verdict
