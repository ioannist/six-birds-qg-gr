import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1SepClockBoundary
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Unconditional Closure of Unitary-Dressed Terminals (`T = V ⊗ U`) & Sharp Compact-Polytope
Finite Vertex Certificate (`P_F`) on the Actual Literal Signed Alphabet (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`)

Under `WAVE-20261201-R1-LITERAL-ORBIT-BOUNDARY-CERTIFICATE-NEON`
(`ROUTE-B2-R1-LITERAL-ORBIT-BOUNDARY-CERTIFICATE`), this strictly additive Lean 4 module builds
directly on verified Module #132 (`HeadlineShadowGQuantumB2NativeR1SepClockBoundary.lean`),
Module #125 (`HeadlineShadowGQuantumB2NativeR1PositiveCone.lean`), and
`HeadlineShadowGQuantumB2NativeComponentsClose.lean` (`ctx_reached_comparison_matter_sign_all_bus`),
with ZERO `ω`-invertibility assumptions, ZERO unproved separate-clock assumptions, and ZERO proof holes:

1. **100% Unconditional Closure of Every Matter-Independent & Unitary-Dressed Terminal
   `T = V ⊗ₖ U` (Covering `T = I_4 ⊗ₖ U` and `T = (U_A ⊗ₖ U_B) ⊗ₖ U`, §1):**
   - Proves `compressedEffect_kronecker_unitary` (`D_j(V ⊗ₖ U)_{a, b} = star (U j a) * U j b`)
     and `offDiag_proportional_to_H_of_mem_G` for every `W ∈ ctx.G`.
   - Proves unconditionally across EVERY finite nonempty bus `B` that unitary row orthogonality
     forces the mixing rows of `U` to form a SINGLE `2`-label block `{p₀, q₀}` with EXACTLY TWO
     mixing output rows `{j₁, j₂}` (`3 ≤ 2` norm-sum contradiction rules out a third row!).
   - Uses literal weighted reflection (`reachedOrderReflection`) to force `j₁.1 = j₂.1` (same
     physical output order) and `ctx.Tᴴ ∈ ctx.G` to force `{j₁, j₂} = {p₀, q₀}` (hence `p₀.1 = q₀.1`).
   - Constructs the explicit nonzero-diagonal kernel witness
     `X := 2|z|² (E_{p₀,p₀} - E_{q₀,q₀}) + (1 - 2p)(z̄ E_{p₀,q₀} + z E_{q₀,p₀})`
     (covering BOTH balanced `p = 1/2` and unbalanced `p ≠ 1/2` blocks simultaneously!),
     proving `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T` with `X p₀ p₀ = 2|z|² ≠ 0`,
     yielding `False` and discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
     with **ZERO exit hypotheses**!

2. **Sharp Compact-Polytope Finite Vertex Certificate `P_F` on the Actual Literal Signed Alphabet (§2):**
   - For any finite nonempty collection `F ⊆ BSet` of actual signed-orbit ratios `q_j = p_j / |c_j|`
     from `S = wordLetters ∪ temporalLetters ∪ {T, D}`, defines the compact convex polytope
     `polytopePF F := {(λ, t) : λ ∈ Δ_α, 0 ≤ t ≤ ∑ λ_i q_i ∀ q ∈ F}`.
   - Proves `boundaryPoint_mem_polytopePF`, `polytopePF_convex`, `polytopePF_isCompact`.
   - Proves **Krein–Milman Vertex-to-Polytope Affine Transfer + `ε ↓ 0` PSD Cone Closedness**
     (`boundary_shifted_pt_of_polytope_extremePoints`): if for every `ε > 0` there exists a finite
     nonempty `F ⊆ BSet` whose extreme points satisfy `∑ λ_i C_i - σ t Y + (11/1000 + ε) I_4 ⪰ 0`,
     then the exact `ε = 0` boundary inequality holds at every `(λ, boundaryParam BSet λ)`.
   - Proves **Converse Compactness Sharpness** (`exists_finite_polytope_of_boundary_shifted_pt`
     via `IsCompact.elim_finite_subfamily_closed`): if the exact boundary inequality holds (together
     with diagonal shifted-PT positivity), then such a finite nonempty `F ⊆ BSet` exists for EVERY `ε > 0`!

3. **Unified All-Bus & Model-Level Master Returns (§3):**
   - Exports unconditional `quantum_strict_b2_r1_not_gie_of_unitaryDressed_T`,
     `quantum_strict_b2_r1_not_gie_of_matterIndependent_T`,
     `quantum_strict_b2_r1_not_gie_of_productDressed_T`,
     the sharp polytope-vertex master returns discharging Module #132 `L1572`/`L1632`,
     and the unified disjunctive `quantum_strict_b2_r1_literalPolytope_not_gie`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1LiteralPolytope

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Label (B : Type) := Qubit × B
local notation "Matter" => CMatrix Path Path
local notation "BusMat" B => CMatrix (Qubit × B) (Qubit × B)
local notation "Gate" B => CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))

section UnitaryDressedContradiction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- For any unitary `V : Matter` (`Vᴴ * V = 1`) and any mediator matrix `U : BusMat B`, the
compressed population effect of `V ⊗ₖ U` is purely rank-1: `D_j(V ⊗ₖ U)_{a, b} = star (U j a) * U j b`. -/
theorem compressedEffect_kronecker_unitary (ω : Matter) (hω : ω.trace = 1)
    (V : Matter) (hV : Vᴴ * V = 1) (U : BusMat B) (j a b : Label B) :
    compressedEffect ω (V ⊗ₖ U) j a b = star (U j a) * U j b := by
  have hConj : (V ⊗ₖ U)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * (V ⊗ₖ U) =
      (1 : Matter) ⊗ₖ (Uᴴ * Matrix.single j j (1 : ℂ) * U) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hV]
  simp only [compressedEffect, hConj, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hSum : (∑ p : Path, ∑ q : Path, ω p q * ((if q = p then (1 : ℂ) else 0) *
      (Uᴴ * Matrix.single j j (1 : ℂ) * U) a b)) =
      ω.trace * (Uᴴ * Matrix.single j j (1 : ℂ) * U) a b := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp [mul_assoc]
    · intro q _ hqp; simp [hqp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  rw [hSum, hω, one_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro k _ hk
    have hZ : (∑ x : Label B, star (U x a) * if j = x ∧ j = k then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hk]
    rw [hZ, zero_mul]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Under strict 1D off-diagonal kernel `hk`, EVERY compressed population effect `D_j(W)` for
EVERY `W ∈ ctx.G` has off-diagonal part proportional to `H`! -/
theorem offDiag_proportional_to_H_of_mem_G (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {W : Gate B} (hW : W ∈ ctx.G) (j : Label B) :
    ∃ c : ℂ, ∀ p q : Label B, p ≠ q → compressedEffect ctx.ω.matrix W j p q = c * H p q := by
  let M : BusMat B := compressedEffect ctx.ω.matrix W j
  let M_off : BusMat B := fun p q => if p = q then 0 else M p q
  have hTrH : (H * H).trace ≠ 0 := trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn
  let c : ℂ := (H * M_off).trace / (H * H).trace
  let X : BusMat B := M_off - c • H
  have hXdiag : ∀ i, X i i = 0 := fun i => by
    simp [X, M_off, hd i]
  have hHX : (H * X).trace = 0 := by
    simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, c]
    rw [div_mul_cancel₀ _ hTrH, sub_self]
  have hXadjKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xᴴ := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Matrix.conjTranspose_apply, hXdiag i, star_zero]
    · rw [trace_hermitian_mul_conjTranspose H X hH, hHX, star_zero]
  have hMX : (M * Xᴴ).trace = 0 := (ctx.hAnn W hW Xᴴ hXadjKer).2 j
  have hMoffEq : (M * Xᴴ).trace = (M_off * Xᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.conjTranspose_apply, hXdiag p, star_zero, mul_zero]
    · simp [M_off, hpq]
  have hXX : (X * Xᴴ).trace = 0 := by
    have hDecomp : M_off = X + c • H := by
      ext p q; simp [X]
    have hHXadj : (H * Xᴴ).trace = 0 := by
      rw [trace_hermitian_mul_conjTranspose H X hH, hHX, star_zero]
    calc
      (X * Xᴴ).trace = (X * Xᴴ).trace + c * (H * Xᴴ).trace := by rw [hHXadj, mul_zero, add_zero]
      _ = ((X + c • H) * Xᴴ).trace := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = (M_off * Xᴴ).trace := by rw [← hDecomp]
      _ = (M * Xᴴ).trace := hMoffEq.symm
      _ = 0 := hMX
  have hXZero : X = 0 := by
    have hRe := congrArg Complex.re hXX
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.zero_re] at hRe
    have hTerm : ∀ p q : Label B, (X p q * star (X p q)).re = ‖X p q‖ ^ 2 := fun p q => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hTerm] at hRe
    have hRow0 : ∀ p ∈ (Finset.univ : Finset (Label B)), ∑ q : Label B, ‖X p q‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        Finset.sum_nonneg fun q _ => sq_nonneg _).mp hRe
    ext p q
    have hE0 : ‖X p q‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => sq_nonneg _).mp
        (hRow0 p (Finset.mem_univ p)) q (Finset.mem_univ q)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hE0)
  refine ⟨c, fun p q hpq => ?_⟩
  have hEntry := congrFun (congrFun hXZero p) q
  simp only [X, M_off, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    hpq, ↓reduceIte] at hEntry
  exact sub_eq_zero.mp hEntry

/-- **UNCONDITIONAL CONTRADICTION FOR EVERY UNITARY-DRESSED TERMINAL `T = V ⊗ₖ U`:**
Covers EVERY matter-independent terminal `T = 1 ⊗ₖ U` AND every product-unitary-dressed terminal
`T = (U_A ⊗ₖ U_B) ⊗ₖ U` across EVERY finite nonempty bus `B`, BOTH `1C` and BOTH `1B` orientations,
with ZERO `ω`-invertibility assumptions and ZERO exit hypotheses! -/
theorem false_of_strict_b2_r1_unitaryDressed_T (ctx : QuantumContext B)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (U : BusMat B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = V ⊗ₖ U)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    False := by
  -- Step 1: Extract proportionality scalars c_row j for every row j of U
  have hPropAll : ∀ j : Label B, ∃ c : ℂ,
      ∀ p q : Label B, p ≠ q → star (U j p) * U j q = c * H p q := by
    intro j
    obtain ⟨c, hc⟩ := offDiag_proportional_to_H_of_mem_G ctx H hH hd hn hk ctx.hT_mem j
    refine ⟨c, fun p q hpq => ?_⟩
    have h1 := hc p q hpq
    rw [hT_eq, compressedEffect_kronecker_unitary ctx.ω.matrix ctx.ω.trace_one V hV.1 U] at h1
    exact h1
  choose c_row hc_row using hPropAll
  -- Extract a nonzero off-diagonal entry (p₀, q₀) of H
  have hExOff : ∃ p₀ q₀ : Label B, p₀ ≠ q₀ ∧ H p₀ q₀ ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply hn
    ext p q
    by_cases hpq : p = q
    · subst hpq; exact hd p
    · exact hAll p q hpq
  obtain ⟨p₀, q₀, hp₀q₀, hHp₀q₀⟩ := hExOff
  -- Step 2: Existence of TWO distinct mixing rows j₁ ≠ j₂ with c_row ≠ 0
  have hExJ1 : ∃ j₁ : Label B, c_row j₁ ≠ 0 := by
    by_contra hAll0
    push_neg at hAll0
    have hHKer : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
      refine ⟨fun j => ?_, fun c => ?_⟩
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        by_cases hpq : p = q
        · subst hpq; simp [hd p]
        · rw [hT_eq, compressedEffect_kronecker_unitary ctx.ω.matrix ctx.ω.trace_one V hV.1 U,
            hc_row j p q hpq, hAll0 j, zero_mul, zero_mul]
      · simp only [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hd, mul_zero,
          Finset.sum_const_zero]
    exact trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn ((hk H).mp hHKer).2
  obtain ⟨j₁, hj₁⟩ := hExJ1
  have hSumC : ∑ j : Label B, c_row j = 0 := by
    have hOrth : ∑ j : Label B, star (U j p₀) * U j q₀ = 0 := by
      have h0 := congrFun (congrFun hU.1 p₀) q₀
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hp₀q₀,
        Complex.star_def] using h0
    have hMul : (∑ j : Label B, c_row j) * H p₀ q₀ = 0 := by
      rw [Finset.sum_mul]
      have hEq : ∑ j : Label B, c_row j * H p₀ q₀ = ∑ j : Label B, star (U j p₀) * U j q₀ :=
        Finset.sum_congr rfl fun j _ => (hc_row j p₀ q₀ hp₀q₀).symm
      rw [hEq, hOrth]
    exact (mul_eq_zero.mp hMul).resolve_right hHp₀q₀
  have hExJ2 : ∃ j₂ : Label B, j₂ ≠ j₁ ∧ c_row j₂ ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    have hEq : ∑ j : Label B, c_row j = c_row j₁ := by
      rw [Finset.sum_eq_single j₁]
      · intro j _ hjj; exact hAll j hjj
      · intro h; exact (h (Finset.mem_univ j₁)).elim
    rw [hEq] at hSumC
    exact hj₁ hSumC
  obtain ⟨j₂, hj₂ne, hj₂⟩ := hExJ2
  -- Step 3: Row j₁ cannot be supported on 3 pairwise distinct labels (contradicts row orthogonality!)
  have hNoThird : ∀ (r : Label B), r ≠ p₀ → r ≠ q₀ → U j₁ r = 0 := by
    intro r hrp hrq
    by_contra hUrNe
    have hUp0 : U j₁ p₀ ≠ 0 := by
      intro h0
      have hProd := hc_row j₁ p₀ q₀ hp₀q₀
      rw [h0, star_zero, zero_mul] at hProd
      exact mul_ne_zero hj₁ hHp₀q₀ hProd.symm
    have hUq0 : U j₁ q₀ ≠ 0 := by
      intro h0
      have hProd := hc_row j₁ p₀ q₀ hp₀q₀
      rw [h0, mul_zero] at hProd
      exact mul_ne_zero hj₁ hHp₀q₀ hProd.symm
    let lam : ℂ := c_row j₂ / c_row j₁
    have hLamNe : lam ≠ 0 := div_ne_zero hj₂ hj₁
    have hRatio : ∀ x y : Label B, x ≠ y →
        star (U j₂ x) * U j₂ y = lam * (star (U j₁ x) * U j₁ y) := by
      intro x y hxy
      rw [hc_row j₂ x y hxy, hc_row j₁ x y hxy]
      dsimp only [lam]
      field_simp [hj₁]
    have hU2p0 : U j₂ p₀ ≠ 0 := by
      intro h0
      have h1 := hRatio p₀ q₀ hp₀q₀
      rw [h0, star_zero, zero_mul] at h1
      exact mul_ne_zero hLamNe (mul_ne_zero (star_ne_zero.mpr hUp0) hUq0) h1.symm
    have hU2q0 : U j₂ q₀ ≠ 0 := by
      intro h0
      have h1 := hRatio p₀ q₀ hp₀q₀
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hLamNe (mul_ne_zero (star_ne_zero.mpr hUp0) hUq0) h1.symm
    let αp : ℂ := U j₂ p₀ / U j₁ p₀
    let αq : ℂ := U j₂ q₀ / U j₁ q₀
    let αr : ℂ := U j₂ r / U j₁ r
    have hαpNe : αp ≠ 0 := div_ne_zero hU2p0 hUp0
    have hαqNe : αq ≠ 0 := div_ne_zero hU2q0 hUq0
    have hpq_eq : star αp * αq = lam := by
      have h1 := hRatio p₀ q₀ hp₀q₀
      have h2 : star (U j₂ p₀) * U j₂ q₀ = (star αp * αq) * (star (U j₁ p₀) * U j₁ q₀) := by
        dsimp only [αp, αq]
        rw [star_div₀, mul_mul_mul_comm, div_mul_cancel₀ _ (star_ne_zero.mpr hUp0),
          div_mul_cancel₀ _ hUq0]
      rw [h2] at h1
      exact mul_right_cancel₀ (mul_ne_zero (star_ne_zero.mpr hUp0) hUq0) h1
    have hpr_eq : star αp * αr = lam := by
      have h1 := hRatio p₀ r hrp.symm
      have h2 : star (U j₂ p₀) * U j₂ r = (star αp * αr) * (star (U j₁ p₀) * U j₁ r) := by
        dsimp only [αp, αr]
        rw [star_div₀, mul_mul_mul_comm, div_mul_cancel₀ _ (star_ne_zero.mpr hUp0),
          div_mul_cancel₀ _ hUrNe]
      rw [h2] at h1
      exact mul_right_cancel₀ (mul_ne_zero (star_ne_zero.mpr hUp0) hUrNe) h1
    have hqr_eq : star αq * αr = lam := by
      have h1 := hRatio q₀ r hrq.symm
      have h2 : star (U j₂ q₀) * U j₂ r = (star αq * αr) * (star (U j₁ q₀) * U j₁ r) := by
        dsimp only [αq, αr]
        rw [star_div₀, mul_mul_mul_comm, div_mul_cancel₀ _ (star_ne_zero.mpr hUq0),
          div_mul_cancel₀ _ hUrNe]
      rw [h2] at h1
      exact mul_right_cancel₀ (mul_ne_zero (star_ne_zero.mpr hUq0) hUrNe) h1
    have hαqr : αq = αr := mul_left_cancel₀ (star_ne_zero.mpr hαpNe) (hpq_eq.trans hpr_eq.symm)
    have hαpq : αp = αq := by
      have hStar : star αp = star αq :=
        mul_right_cancel₀ hαqNe (hpq_eq.trans (by rw [← hαqr] at hqr_eq; exact hqr_eq.symm))
      exact star_injective hStar
    have hLamEq : lam = star αp * αp := by rw [← hpq_eq, ← hαpq]
    have hRowProp : ∀ s : Label B, U j₂ s = αp * U j₁ s := by
      intro s
      by_cases hsp : s = p₀
      · subst hsp; dsimp only [αp]; field_simp [hUp0]
      · have h1 := hRatio p₀ s (Ne.symm hsp)
        rw [hLamEq] at h1
        have h2 : star (U j₂ p₀) = star αp * star (U j₁ p₀) := by
          dsimp only [αp]; rw [star_div₀, div_mul_cancel₀ _ (star_ne_zero.mpr hUp0)]
        have h3 : star (U j₂ p₀) * U j₂ s = star (U j₂ p₀) * (αp * U j₁ s) := by
          rw [h1, h2]; ring
        exact mul_left_cancel₀ (star_ne_zero.mpr hU2p0) h3
    have hOrthRow : (U * Uᴴ) j₂ j₁ = 0 := by
      rw [hU.2]; simp [hj₂ne]
    have hNormRow : (U * Uᴴ) j₁ j₁ = 1 := by
      rw [hU.2]; simp
    have hCalc : (U * Uᴴ) j₂ j₁ = αp * (U * Uᴴ) j₁ j₁ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [hRowProp s, mul_assoc]
    rw [hNormRow, mul_one] at hCalc
    exact hαpNe (hCalc.symm.trans hOrthRow)
  -- Step 4: H is supported exclusively on {(p₀, q₀), (q₀, p₀)}
  have hHsupp : ∀ x y : Label B, x ≠ y → H x y ≠ 0 →
      (x = p₀ ∧ y = q₀) ∨ (x = q₀ ∧ y = p₀) := by
    intro x y hxy hHxy
    have hProd := hc_row j₁ x y hxy
    have hUx : U j₁ x ≠ 0 := by
      intro h0; rw [h0, star_zero, zero_mul] at hProd
      exact mul_ne_zero hj₁ hHxy hProd.symm
    have hUy : U j₁ y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hProd
      exact mul_ne_zero hj₁ hHxy hProd.symm
    have hxIn : x = p₀ ∨ x = q₀ := by
      by_contra hN; push_neg at hN; exact hUx (hNoThird x hN.1 hN.2)
    have hyIn : y = p₀ ∨ y = q₀ := by
      by_contra hN; push_neg at hN; exact hUy (hNoThird y hN.1 hN.2)
    rcases hxIn with rfl | rfl <;> rcases hyIn with rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hxy rfl).elim
  -- Every row j with c_row j ≠ 0 is supported strictly on {p₀, q₀} (and nonzero on both)
  have hMixSupp : ∀ j : Label B, c_row j ≠ 0 →
      U j p₀ ≠ 0 ∧ U j q₀ ≠ 0 ∧ ∀ s : Label B, s ≠ p₀ → s ≠ q₀ → U j s = 0 := by
    intro j hcj
    have hProd := hc_row j p₀ q₀ hp₀q₀
    have hUp : U j p₀ ≠ 0 := by
      intro h0; rw [h0, star_zero, zero_mul] at hProd
      exact mul_ne_zero hcj hHp₀q₀ hProd.symm
    have hUq : U j q₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hProd
      exact mul_ne_zero hcj hHp₀q₀ hProd.symm
    refine ⟨hUp, hUq, fun s hsp hsq => ?_⟩
    have hHps : H p₀ s = 0 := by
      by_contra hne
      rcases hHsupp p₀ s (Ne.symm hsp) hne with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · exact hsq rfl
      · exact hp₀q₀ hEq
    have hPs := hc_row j p₀ s (Ne.symm hsp)
    rw [hHps, mul_zero] at hPs
    exact (mul_eq_zero.mp hPs).resolve_left (star_ne_zero.mpr hUp)
  -- Every row j with c_row j = 0 vanishes on BOTH p₀ and q₀!
  have hNonMixZero : ∀ j : Label B, c_row j = 0 → U j p₀ = 0 ∧ U j q₀ = 0 := by
    intro j hcj
    have hSide : ∀ a : Label B, U j₁ a ≠ 0 → U j a = 0 := by
      intro a hU1a
      by_contra hUja
      have hRest : ∀ s : Label B, s ≠ a → U j s = 0 := by
        intro s hsa
        have hPs := hc_row j a s (Ne.symm hsa)
        rw [hcj, zero_mul] at hPs
        exact (mul_eq_zero.mp hPs).resolve_left (star_ne_zero.mpr hUja)
      have hRowNorm : ‖U j a‖ ^ 2 = 1 := by
        have h1 := congrFun (congrFun hU.2 j) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
        rw [Finset.sum_eq_single a] at h1
        · have hRe := congrArg Complex.re h1
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
            Complex.one_re] at hRe
          exact hRe
        · intro s _ hsa; rw [hRest s hsa, zero_mul]
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hColNorm : ∑ k : Label B, ‖U k a‖ ^ 2 = 1 := by
        have h1 := congrFun (congrFun hU.1 a) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
        have hRe := congrArg Complex.re h1
        simp only [Complex.re_sum, Complex.one_re] at hRe
        have hT : ∀ k : Label B, (star (U k a) * U k a).re = ‖U k a‖ ^ 2 := fun k => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        simpa only [hT] using hRe
      have hNeJ : j ≠ j₁ := fun hEq => by subst hEq; exact hj₁ hcj
      have hPairLe : ‖U j a‖ ^ 2 + ‖U j₁ a‖ ^ 2 ≤ ∑ k : Label B, ‖U k a‖ ^ 2 := by
        have hSub : ({j, j₁} : Finset (Label B)) ⊆ Finset.univ := Finset.subset_univ _
        have hLe := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Label B => ‖U k a‖ ^ 2)
          hSub (fun k _ _ => sq_nonneg _)
        rwa [Finset.sum_pair hNeJ] at hLe
      have hPos1 : 0 < ‖U j₁ a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU1a)
      linarith
    exact ⟨hSide p₀ (hMixSupp j₁ hj₁).1, hSide q₀ (hMixSupp j₁ hj₁).2.1⟩
  -- Step 5: EXACTLY TWO mixing rows {j₁, j₂} (by the 3 ≤ 2 norm-sum contradiction!)
  have hOnlyTwo : ∀ j : Label B, j ≠ j₁ → j ≠ j₂ → c_row j = 0 := by
    intro j₃ hj31 hj32
    by_contra hcj3
    have hRow2 : ∀ k : Label B, c_row k ≠ 0 → ‖U k p₀‖ ^ 2 + ‖U k q₀‖ ^ 2 = 1 := by
      intro k hck
      have hSupp := (hMixSupp k hck).2.2
      have h1 := congrFun (congrFun hU.2 k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
      have hSumPair : ∑ s : Label B, U k s * star (U k s) =
          U k p₀ * star (U k p₀) + U k q₀ * star (U k q₀) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p₀, q₀} : Finset (Label B)))]
        · exact Finset.sum_pair hp₀q₀
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          rw [hSupp s hs.1 hs.2, zero_mul]
      rw [hSumPair] at h1
      have hRe := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.one_re] at hRe
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hRe
      exact hRe
    have hColNorm : ∀ a : Label B, ∑ k : Label B, ‖U k a‖ ^ 2 = 1 := by
      intro a
      have h1 := congrFun (congrFun hU.1 a) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
      have hRe := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hRe
      have hT : ∀ k : Label B, (star (U k a) * U k a).re = ‖U k a‖ ^ 2 := fun k => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simpa only [hT] using hRe
    let S3 : Finset (Label B) := {j₁, j₂, j₃}
    have hSum3 : ∑ k ∈ S3, (‖U k p₀‖ ^ 2 + ‖U k q₀‖ ^ 2) = 3 := by
      have h12 : j₁ ∉ ({j₂, j₃} : Finset (Label B)) := by
        simp [hj₂ne.symm, hj31.symm]
      have h23 : j₂ ≠ j₃ := hj32.symm
      simp only [S3, Finset.sum_insert h12, Finset.sum_pair h23,
        hRow2 j₁ hj₁, hRow2 j₂ hj₂, hRow2 j₃ hcj3]
      norm_num
    have hLe2 : ∑ k ∈ S3, (‖U k p₀‖ ^ 2 + ‖U k q₀‖ ^ 2) ≤ 2 := by
      calc
        ∑ k ∈ S3, (‖U k p₀‖ ^ 2 + ‖U k q₀‖ ^ 2)
          ≤ ∑ k : Label B, (‖U k p₀‖ ^ 2 + ‖U k q₀‖ ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S3)
                (fun k _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (∑ k : Label B, ‖U k p₀‖ ^ 2) + (∑ k : Label B, ‖U k q₀‖ ^ 2) :=
              Finset.sum_add_distrib
        _ = 1 + 1 := by rw [hColNorm p₀, hColNorm q₀]
        _ = 2 := by norm_num
    linarith
  -- Every row j ∉ {j₁, j₂} vanishes on {p₀, q₀}!
  have hOtherZero : ∀ j : Label B, j ≠ j₁ → j ≠ j₂ → U j p₀ = 0 ∧ U j q₀ = 0 :=
    fun j hj1 hj2 => hNonMixZero j (hOnlyTwo j hj1 hj2)
  -- Step 6: Weighted reflection forces j₁.1 = j₂.1 (same physical output order!)
  have hSameOutOrder : j₁.1 = j₂.1 := by
    let Zord : BusMat B := Matrix.diagonal fun k : Label B => if k.1 = 0 then (1 : ℂ) else -1
    have hReflEq : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ (Uᴴ * Zord * U) := by
      have hZ : outputOrderSign (M := Label B) Prod.fst = (1 : Matter) ⊗ₖ Zord := by
        ext ⟨p1, k1⟩ ⟨p2, k2⟩
        simp only [outputOrderSign, Zord, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        by_cases hp : p1 = p2 <;> by_cases hk12 : k1 = k2
        · subst hp; subst hk12; simp
        · simp [hp, hk12]
        · simp [hp, hk12]
        · simp [hp, hk12]
      simp only [reachedOrderReflection, hT_eq, hZ, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV.1]
    rw [hReflEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hCompare
    have hBlk : ((Uᴴ * Zord * U) p₀ q₀) • ctx.ω.matrix = 0 := by
      ext a b
      have hE := congrFun (congrFun hCompare (a, p₀)) (b, q₀)
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hp₀q₀, ↓reduceIte, mul_zero,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hE ⊢
      rw [mul_comm]
      exact hE
    have hZoff0 : (Uᴴ * Zord * U) p₀ q₀ = 0 := by
      have hTr := congrArg Matrix.trace hBlk
      rw [Matrix.trace_smul, smul_eq_mul, ctx.ω.trace_one, mul_one, Matrix.trace_zero] at hTr
      exact hTr
    have hZexpand : (Uᴴ * Zord * U) p₀ q₀ =
        (if j₁.1 = 0 then (1 : ℂ) else -1) * (star (U j₁ p₀) * U j₁ q₀) +
        (if j₂.1 = 0 then (1 : ℂ) else -1) * (star (U j₂ p₀) * U j₂ q₀) := by
      rw [Matrix.mul_apply]
      have hMulDiag : ∀ j : Label B, (Uᴴ * Zord) p₀ j =
          star (U j p₀) * (if j.1 = 0 then (1 : ℂ) else -1) := fun j => by
        simp [Zord, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp_rw [hMulDiag]
      rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Label B)))]
      · rw [Finset.sum_pair hj₂ne.symm]
        ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [(hOtherZero j hj.1 hj.2).1, star_zero, zero_mul, zero_mul]
    have hOrth2 : star (U j₁ p₀) * U j₁ q₀ + star (U j₂ p₀) * U j₂ q₀ = 0 := by
      have h0 := congrFun (congrFun hU.1 p₀) q₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hp₀q₀,
        ↓reduceIte] at h0
      rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Label B)))] at h0
      · rwa [Finset.sum_pair hj₂ne.symm] at h0
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [(hOtherZero j hj.1 hj.2).1, star_zero, zero_mul]
    have hz1Ne : star (U j₁ p₀) * U j₁ q₀ ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr (hMixSupp j₁ hj₁).1) (hMixSupp j₁ hj₁).2.1
    have hz2Eq : star (U j₂ p₀) * U j₂ q₀ = -(star (U j₁ p₀) * U j₁ q₀) :=
      eq_neg_of_add_eq_zero_right hOrth2
    rw [hZexpand, hz2Eq] at hZoff0
    have hSgnEq : (if j₁.1 = 0 then (1 : ℂ) else -1) = (if j₂.1 = 0 then (1 : ℂ) else -1) := by
      have hFac : ((if j₁.1 = 0 then (1 : ℂ) else -1) - (if j₂.1 = 0 then (1 : ℂ) else -1)) *
          (star (U j₁ p₀) * U j₁ q₀) = 0 := by
        calc
          _ = (if j₁.1 = 0 then (1 : ℂ) else -1) * (star (U j₁ p₀) * U j₁ q₀) +
                (if j₂.1 = 0 then (1 : ℂ) else -1) * -(star (U j₁ p₀) * U j₁ q₀) := by ring
          _ = 0 := hZoff0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hz1Ne)
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · rw [h1, h2]
    · simp [h1, h2] at hSgnEq
      norm_num at hSgnEq
    · simp [h1, h2] at hSgnEq
      norm_num at hSgnEq
    · have h1' : j₁.1 = 1 := by
        ext; have := j₁.1.isLt; have h0v : j₁.1.val ≠ 0 := fun hv => h1 (Fin.ext hv); omega
      have h2' : j₂.1 = 1 := by
        ext; have := j₂.1.isLt; have h0v : j₂.1.val ≠ 0 := fun hv => h2 (Fin.ext hv); omega
      rw [h1', h2']
  -- Step 7: Admission of Tᴴ ∈ ctx.G forces {j₁, j₂} = {p₀, q₀}, hence p₀.1 = q₀.1!
  have hSameInOrder : p₀.1 = q₀.1 := by
    have hTadj : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
    obtain ⟨d, hdProp⟩ := offDiag_proportional_to_H_of_mem_G ctx H hH hd hn hk hTadj p₀
    have hEqAdj : ctx.Tᴴ = Vᴴ ⊗ₖ Uᴴ := by rw [hT_eq, Matrix.conjTranspose_kronecker]
    have hVh : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa using hV.2
    have hEntry := hdProp j₁ j₂ hj₂ne.symm
    rw [hEqAdj, compressedEffect_kronecker_unitary ctx.ω.matrix ctx.ω.trace_one Vᴴ hVh Uᴴ] at hEntry
    simp only [Matrix.conjTranspose_apply, star_star] at hEntry
    have hNe : U j₁ p₀ * star (U j₂ p₀) ≠ 0 :=
      mul_ne_zero (hMixSupp j₁ hj₁).1 (star_ne_zero.mpr (hMixSupp j₂ hj₂).1)
    have hHj12 : H j₁ j₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hEntry; exact hNe hEntry
    rcases hHsupp j₁ j₂ hj₂ne.symm hHj12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hSameOutOrder
    · exact hSameOutOrder.symm
  -- Step 8: Explicit nonzero-diagonal kernel witness X ∈ InQuantumShadowKernel with X p₀ p₀ = 2|z|² ≠ 0!
  let p : ℂ := star (U j₁ p₀) * U j₁ p₀
  let z : ℂ := star (U j₁ p₀) * U j₁ q₀
  have hzNe : z ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hMixSupp j₁ hj₁).1) (hMixSupp j₁ hj₁).2.1
  have hz2Ne : star z * z ≠ 0 := mul_ne_zero (star_ne_zero.mpr hzNe) hzNe
  have hP1q : star (U j₁ q₀) * U j₁ q₀ = 1 - p := by
    have h1 := congrFun (congrFun hU.2 j₁) j₁
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({p₀, q₀} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hp₀q₀] at h1
      dsimp only [p]
      linear_combination h1
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [(hMixSupp j₁ hj₁).2.2 s hs.1 hs.2, zero_mul]
  have hP2p : star (U j₂ p₀) * U j₂ p₀ = 1 - p := by
    have h1 := congrFun (congrFun hU.1 p₀) p₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hj₂ne.symm] at h1
      dsimp only [p]
      linear_combination h1
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [(hOtherZero j hj.1 hj.2).1, star_zero, zero_mul]
  have hP2q : star (U j₂ q₀) * U j₂ q₀ = p := by
    have h1 := congrFun (congrFun hU.1 q₀) q₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hj₂ne.symm] at h1
      linear_combination h1 - hP1q
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [(hOtherZero j hj.1 hj.2).2, star_zero, zero_mul]
  have hZ2 : star (U j₂ p₀) * U j₂ q₀ = -z := by
    have h1 := congrFun (congrFun hU.1 p₀) q₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hp₀q₀,
      ↓reduceIte] at h1
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Label B)))] at h1
    · rw [Finset.sum_pair hj₂ne.symm] at h1
      dsimp only [z]
      exact eq_neg_of_add_eq_zero_right h1
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [(hOtherZero j hj.1 hj.2).1, star_zero, zero_mul]
  have hZ1conj : star (U j₁ q₀) * U j₁ p₀ = star z := by
    dsimp only [z]; rw [star_mul', star_star, mul_comm]
  have hZ2conj : star (U j₂ q₀) * U j₂ p₀ = -star z := by
    have h := congrArg star hZ2
    simpa [star_mul', mul_comm] using h
  let X : BusMat B :=
    (2 * (star z * z)) • (Matrix.single p₀ p₀ (1 : ℂ) - Matrix.single q₀ q₀ (1 : ℂ)) +
    (1 - 2 * p) • (z • Matrix.single p₀ q₀ (1 : ℂ) + star z • Matrix.single q₀ p₀ (1 : ℂ))
  have hTrSingle : ∀ (M : BusMat B) (a b : Label B),
      (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
    intro M a b
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro r _ hrb
      refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hrb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun j => ?_, fun c => ?_⟩
    · let Dj : BusMat B := compressedEffect ctx.ω.matrix ctx.T j
      have hDj_entry : ∀ a b : Label B, Dj a b = star (U j a) * U j b := fun a b => by
        dsimp only [Dj]
        rw [hT_eq, compressedEffect_kronecker_unitary ctx.ω.matrix ctx.ω.trace_one V hV.1 U]
      have hTrX : (Dj * X).trace =
          (2 * (star z * z)) * (Dj p₀ p₀ - Dj q₀ q₀) +
          (1 - 2 * p) * (z * Dj q₀ p₀ + star z * Dj p₀ q₀) := by
        simp only [X, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hTrSingle]
      rw [hTrX, hDj_entry p₀ p₀, hDj_entry q₀ q₀, hDj_entry q₀ p₀, hDj_entry p₀ q₀]
      by_cases hj1 : j = j₁
      · subst hj1
        rw [hP1q, hZ1conj]
        change (2 * (star z * z)) * (p - (1 - p)) + (1 - 2 * p) * (z * star z + star z * z) = 0
        ring
      · by_cases hj2 : j = j₂
        · subst hj2
          rw [hP2p, hP2q, hZ2, hZ2conj]
          ring
        · have h0 := hOtherZero j hj1 hj2
          rw [h0.1, h0.2]
          simp
    · simp only [X, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hTrSingle, orderProj,
        Matrix.diagonal_apply, hp₀q₀, hp₀q₀.symm, ↓reduceIte, hSameInOrder]
      ring
  have hXdiag0 : X p₀ p₀ = 0 := ((hk X).mp hXKer).1 p₀
  have hXp0 : X p₀ p₀ = 2 * (star z * z) := by
    simp [X, hp₀q₀.symm]
  rw [hXp0] at hXdiag0
  exact mul_ne_zero (by norm_num) hz2Ne hXdiag0

/-- **Unconditional Contradiction for Every Matter-Independent Terminal `T = I_4 ⊗ₖ U`:** -/
theorem false_of_strict_b2_r1_matterIndependent_T (ctx : QuantumContext B)
    (U : BusMat B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = (1 : Matter) ⊗ₖ U)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    False :=
  false_of_strict_b2_r1_unitaryDressed_T ctx (1 : Matter) (by simp) U hU hT_eq
    H hH hd hn hk K f hCompare

/-- **Unconditional Contradiction for Every Product-Unitary-Dressed Terminal `T = (U_A ⊗ₖ U_B) ⊗ₖ U`:** -/
theorem false_of_strict_b2_r1_productDressed_T (ctx : QuantumContext B)
    (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (U : BusMat B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = (UA ⊗ₖ UB) ⊗ₖ U)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    False := by
  have hV : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 ∧ (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := by
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
        Matrix.one_kronecker_one]
  exact false_of_strict_b2_r1_unitaryDressed_T ctx (UA ⊗ₖ UB) hV U hU hT_eq
    H hH hd hn hk K f hCompare

end UnitaryDressedContradiction

/-! ## Section 2: Sharp Compact Polytope `P_F` Finite Vertex Certificate (`ε ↓ 0` & Converse Sharpness) -/

section CompactPolytopeCertificate

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Compact Polytope `P_F`:**
For any finite collection `F` of nonnegative signed-readout ratio vectors `q : α → ℝ`,
`polytopePF F = {(λ, t) : λ ∈ Δ_α, 0 ≤ t ≤ ∑ λ_i q_i for all q ∈ F}`. -/
def polytopePF {α : Type*} [Fintype α] (F : Finset (α → ℝ)) : Set ((α → ℝ) × ℝ) :=
  {x | (∀ i : α, 0 ≤ x.1 i) ∧ (∑ i : α, x.1 i = 1) ∧ 0 ≤ x.2 ∧
    ∀ q ∈ F, x.2 ≤ ∑ i : α, x.1 i * q i}

/-- Every true boundary point `(λ, boundaryParam BSet λ)` lies in `polytopePF F` for every
finite subset `F ⊆ BSet` (assuming `BSet ⊆ nonnegOrthant α` and `BSet.Nonempty`). -/
theorem boundaryPoint_mem_polytopePF {α : Type*} [Fintype α]
    (BSet : Set (α → ℝ)) (hNN : BSet ⊆ nonnegOrthant α)
    (F : Finset (α → ℝ)) (hFsub : ∀ q ∈ F, q ∈ BSet)
    (lam : α → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1) :
    (lam, boundaryParam BSet lam) ∈ polytopePF F := by
  refine ⟨hlam, hSum, ?_, ?_⟩
  · apply Real.sInf_nonneg
    rintro y ⟨q, hq, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hNN hq i)
  · intro q hq
    have hBdd : BddBelow ((fun u => ∑ i : α, lam i * u i) '' BSet) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hNN hu i)⟩
    have hEq : ∑ i : α, lam i * q i = ∑ i : α, q i * lam i := by
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact csInf_le hBdd ⟨q, hFsub q hq, rfl⟩

/-- `polytopePF F` is convex for every finite set `F`. -/
theorem polytopePF_convex {α : Type*} [Fintype α] (F : Finset (α → ℝ)) :
    Convex ℝ (polytopePF F) := by
  rintro ⟨l₁, t₁⟩ ⟨hl₁, hs₁, ht₁, hq₁⟩ ⟨l₂, t₂⟩ ⟨hl₂, hs₂, ht₂, hq₂⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hl₁ i)) (mul_nonneg hb (hl₂ i)), ?_,
    add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_⟩
  · change ∑ i : α, (a * l₁ i + b * l₂ i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]
    linarith
  · intro q hq
    change a * t₁ + b * t₂ ≤ ∑ i : α, (a * l₁ i + b * l₂ i) * q i
    have hSplit : ∑ i : α, (a * l₁ i + b * l₂ i) * q i =
        a * (∑ i : α, l₁ i * q i) + b * (∑ i : α, l₂ i * q i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hSplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (hq₁ q hq) ha)
      (mul_le_mul_of_nonneg_left (hq₂ q hq) hb)

/-- `polytopePF F` is closed in `(α → ℝ) × ℝ`. -/
theorem polytopePF_isClosed {α : Type*} [Fintype α] (F : Finset (α → ℝ)) :
    IsClosed (polytopePF F) := by
  have h1 : IsClosed {x : (α → ℝ) × ℝ | ∀ i : α, 0 ≤ x.1 i} := by
    have hEq : {x : (α → ℝ) × ℝ | ∀ i : α, 0 ≤ x.1 i} =
        ⋂ i : α, {x : (α → ℝ) × ℝ | 0 ≤ x.1 i} := by ext x; simp
    rw [hEq]
    exact isClosed_iInter fun i : α =>
      isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  have h2 : IsClosed {x : (α → ℝ) × ℝ | ∑ i : α, x.1 i = 1} :=
    isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst)
      continuous_const
  have h3 : IsClosed {x : (α → ℝ) × ℝ | 0 ≤ x.2} :=
    isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {x : (α → ℝ) × ℝ | ∀ q ∈ F, x.2 ≤ ∑ i : α, x.1 i * q i} := by
    have hEq : {x : (α → ℝ) × ℝ | ∀ q ∈ F, x.2 ≤ ∑ i : α, x.1 i * q i} =
        ⋂ q ∈ F, {x : (α → ℝ) × ℝ | x.2 ≤ ∑ i : α, x.1 i * q i} := by
      ext x; simp
    rw [hEq]
    exact isClosed_biInter fun q _ =>
      isClosed_le continuous_snd
        (continuous_finset_sum _ fun i _ =>
          ((continuous_apply i).comp continuous_fst).mul continuous_const)
  have hEq : polytopePF F =
      ({x : (α → ℝ) × ℝ | ∀ i : α, 0 ≤ x.1 i} ∩ {x : (α → ℝ) × ℝ | ∑ i : α, x.1 i = 1}) ∩
      ({x : (α → ℝ) × ℝ | 0 ≤ x.2} ∩ {x : (α → ℝ) × ℝ | ∀ q ∈ F, x.2 ≤ ∑ i : α, x.1 i * q i}) := by
    ext x; simp only [polytopePF, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter h4)

/-- `polytopePF F` is compact whenever `F` is nonempty (bounded in both `λ ∈ Δ_α` and `t ∈ [0, ∑ |q₀ i|]`). -/
theorem polytopePF_isCompact {α : Type*} [Fintype α]
    (F : Finset (α → ℝ)) (hFne : F.Nonempty) :
    IsCompact (polytopePF F) := by
  obtain ⟨q₀, hq₀⟩ := hFne
  let R : ℝ := max 1 (∑ i : α, |q₀ i|)
  have hSub : polytopePF F ⊆ Metric.closedBall (0 : (α → ℝ) × ℝ) R := by
    rintro ⟨l, t⟩ ⟨hl, hs, ht, hq⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hl i)]
      have hle1 : l i ≤ 1 := by
        calc
          l i ≤ ∑ j : α, l j := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
          _ = 1 := hs
      exact le_trans hle1 (le_max_left _ _)
    · rw [Real.norm_eq_abs, abs_of_nonneg ht]
      have htLe : t ≤ ∑ i : α, |q₀ i| := by
        calc
          t ≤ ∑ i : α, l i * q₀ i := hq q₀ hq₀
          _ ≤ ∑ i : α, |q₀ i| := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hli1 : l i ≤ 1 := by
                calc
                  l i ≤ ∑ j : α, l j := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
                  _ = 1 := hs
              calc
                l i * q₀ i ≤ l i * |q₀ i| := mul_le_mul_of_nonneg_left (le_abs_self _) (hl i)
                _ ≤ 1 * |q₀ i| := mul_le_mul_of_nonneg_right hli1 (abs_nonneg _)
                _ = |q₀ i| := one_mul _
      exact le_trans htLe (le_max_right _ _)
  exact (isCompact_closedBall (0 : (α → ℝ) × ℝ) R).of_isClosed_subset
    (polytopePF_isClosed F) hSub

/-- **Closedness of the PSD Cone under `ε ↓ 0`:**
If `A + ε • 1` is PSD for every `ε > 0`, then `A` is PSD! -/
theorem posSemidef_of_forall_pos_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι)
    (hPos : ∀ ε : ℝ, 0 < ε → (A + ((ε : ℝ) : ℂ) • (1 : CMatrix ι ι)).PosSemidef) :
    A.PosSemidef := by
  have hHerm : A.IsHermitian := by
    have h1 := (hPos 1 one_pos).1
    rw [Matrix.IsHermitian] at h1 ⊢
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, Matrix.one_apply] at hij
    have hsub := congrArg (fun z : ℂ => z - (1 : ℂ) * if i = j then 1 else 0) hij
    simpa [Matrix.conjTranspose_apply] using hsub
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  have hPosDot : ∀ ε : ℝ, 0 < ε →
      (0 : ℂ) ≤ star v ⬝ᵥ (A + ((ε : ℝ) : ℂ) • (1 : CMatrix ι ι)).mulVec v :=
    fun ε hε => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPos ε hε)).2 v
  have hReIm : (star v ⬝ᵥ A.mulVec v).im = 0 := by
    have h1 := hPosDot 1 one_pos
    have hExpand : star v ⬝ᵥ (A + ((1 : ℝ) : ℂ) • (1 : CMatrix ι ι)).mulVec v =
        star v ⬝ᵥ A.mulVec v + star v ⬝ᵥ v := by
      simp [Matrix.add_mulVec, dotProduct_add]
    rw [hExpand] at h1
    have hvvIm : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    have hIm := (Complex.le_def.mp h1).2
    simp only [Complex.zero_im, Complex.add_im, hvvIm, add_zero] at hIm
    exact hIm.symm
  rw [Complex.le_def]
  refine ⟨?_, hReIm.symm⟩
  by_contra hlt
  push_neg at hlt
  have hvNormPos : 0 < (star v ⬝ᵥ v).re := by
    have hvv : (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hvv]
    by_contra hle
    push_neg at hle
    have hSum0 : ∑ i : ι, ‖v i‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hv0 : v = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hSum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    subst hv0
    simp at hlt
  let ε : ℝ := (-(star v ⬝ᵥ A.mulVec v).re) / (2 * (star v ⬝ᵥ v).re)
  have hεPos : 0 < ε := div_pos (by simp only [Complex.zero_re] at hlt; linarith) (by positivity)
  have hGe := (Complex.le_def.mp (hPosDot ε hεPos)).1
  have hExpand : (star v ⬝ᵥ (A + ((ε : ℝ) : ℂ) • (1 : CMatrix ι ι)).mulVec v).re =
      (star v ⬝ᵥ A.mulVec v).re + ε * (star v ⬝ᵥ v).re := by
    have hE : star v ⬝ᵥ (A + ((ε : ℝ) : ℂ) • (1 : CMatrix ι ι)).mulVec v =
        star v ⬝ᵥ A.mulVec v + ((ε : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hE, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hExpand] at hGe
  have hCalc : ε * (star v ⬝ᵥ v).re = -(star v ⬝ᵥ A.mulVec v).re / 2 := by
    dsimp only [ε]
    field_simp [hvNormPos.ne']
  simp only [Complex.zero_re] at hlt hGe
  linarith

/-- Closedness of the PSD cone `{A : Matter | A.PosSemidef}` in the finite-dimensional matrix space. -/
theorem posSemidef_isClosed_matter : IsClosed {A : Matter | A.PosSemidef} := by
  have hHermClosed : IsClosed {A : Matter | A.IsHermitian} := by
    have hEq : {A : Matter | A.IsHermitian} =
        ⋂ p : Path, ⋂ q : Path, {A : Matter | star (A q p) = A p q} := by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Matrix.IsHermitian, Matrix.ext_iff]
      rfl
    rw [hEq]
    exact isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_eq (continuous_star.comp ((continuous_apply p).comp (continuous_apply q)))
        ((continuous_apply q).comp (continuous_apply p))
  have hQuadClosed : ∀ v : Path → ℂ, IsClosed {A : Matter | (0 : ℂ) ≤ star v ⬝ᵥ A.mulVec v} := by
    intro v
    have hCont : Continuous (fun A : Matter => star v ⬝ᵥ A.mulVec v) := by
      change Continuous (fun A : Matter => ∑ p : Path, star (v p) * ∑ q : Path, A p q * v q)
      refine continuous_finset_sum _ fun p _ => Continuous.mul continuous_const ?_
      refine continuous_finset_sum _ fun q _ => Continuous.mul ?_ continuous_const
      exact (continuous_apply q).comp (continuous_apply p)
    have hEq : {A : Matter | (0 : ℂ) ≤ star v ⬝ᵥ A.mulVec v} =
        {A : Matter | 0 ≤ (star v ⬝ᵥ A.mulVec v).re} ∩
        {A : Matter | (star v ⬝ᵥ A.mulVec v).im = 0} := by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Complex.le_def, Complex.zero_re,
        Complex.zero_im, eq_comm]
    rw [hEq]
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hCont)).inter
      (isClosed_eq (Complex.continuous_im.comp hCont) continuous_const)
  have hAll : {A : Matter | A.PosSemidef} =
      {A : Matter | A.IsHermitian} ∩ ⋂ v : Path → ℂ, {A : Matter | (0 : ℂ) ≤ star v ⬝ᵥ A.mulVec v} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [hAll]
  exact hHermClosed.inter (isClosed_iInter hQuadClosed)

/-- **Shifted Terminal-PT Affine Pencil on `(α → ℝ) × ℝ`:**
`M_η(λ, t) := terminalPT ctx (sectorBoundaryInput H f s λ σ t) + η • 1`. -/
def sectorBoundaryPencil (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (σ : ℝ) (η : ℝ)
    (x : ({i : Label B // f i = s} → ℝ) × ℝ) : Matter :=
  terminalPT ctx (sectorBoundaryInput H f s x.1 σ x.2) + ((η : ℝ) : ℂ) • (1 : Matter)

private theorem terminalPT_add_priv (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
  have hM : terminalMatter ctx (X + Y) = terminalMatter ctx X + terminalMatter ctx Y := by
    unfold terminalMatter
    have hK : ctx.ω.matrix ⊗ₖ (X + Y) = ctx.ω.matrix ⊗ₖ X + ctx.ω.matrix ⊗ₖ Y := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    rw [hK, Matrix.mul_add, Matrix.add_mul]
    ext p q
    simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [terminalPT, Classification.partialTranspose, hM]

private theorem terminalPT_smul_priv (ctx : QuantumContext B) (c : ℂ) (X : BusMat B) :
    terminalPT ctx (c • X) = c • terminalPT ctx X := by
  have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
    unfold terminalMatter
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext p q
    simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [terminalPT, Classification.partialTranspose, hM]

private theorem terminalPT_sub_priv (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X - Y) = terminalPT ctx X - terminalPT ctx Y := by
  have hEq : X - Y = X + (-1 : ℂ) • Y := by ext i j; simp [sub_eq_add_neg]
  rw [hEq, terminalPT_add_priv, terminalPT_smul_priv]
  ext p q; simp [sub_eq_add_neg]

private theorem sectorBoundaryPencil_expand (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (σ η : ℝ) (x : ({i : Label B // f i = s} → ℝ) × ℝ) :
    sectorBoundaryPencil ctx H f s σ η x =
      (∑ i : {i : Label B // f i = s},
          ((x.1 i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))) -
        (((σ * x.2 : ℝ) : ℂ) •
          terminalPT ctx (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
            embedSectorPhase H f s)) +
      ((η : ℝ) : ℂ) • (1 : Matter) := by
  unfold sectorBoundaryPencil sectorBoundaryInput
  rw [terminalPT_sub_priv, terminalPT_smul_priv, embedSectorDiag_eq_sum]
  have hSum : terminalPT ctx (∑ i : {i : Label B // f i = s},
        ((x.1 i : ℝ) : ℂ) • Matrix.single i.1 i.1 (1 : ℂ)) =
      ∑ i : {i : Label B // f i = s},
        ((x.1 i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) := by
    have hM : ∀ (F : {i : Label B // f i = s} → BusMat B) (t : Finset {i : Label B // f i = s}),
        terminalPT ctx (∑ i ∈ t, F i) = ∑ i ∈ t, terminalPT ctx (F i) := by
      intro F t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hZ := terminalPT_smul_priv ctx 0 (0 : BusMat B)
        simpa using hZ
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, terminalPT_add_priv, ih]
    rw [hM]
    refine Finset.sum_congr rfl fun i _ => terminalPT_smul_priv ctx _ _
  rw [hSum]

theorem sectorBoundaryPencil_continuous (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (σ η : ℝ) :
    Continuous (sectorBoundaryPencil ctx H f s σ η) := by
  have hEq : sectorBoundaryPencil ctx H f s σ η =
      fun x =>
        (∑ i : {i : Label B // f i = s},
            ((x.1 i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))) -
          (((σ * x.2 : ℝ) : ℂ) •
            terminalPT ctx (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
              embedSectorPhase H f s)) +
        ((η : ℝ) : ℂ) • (1 : Matter) :=
    funext (sectorBoundaryPencil_expand ctx H f s σ η)
  rw [hEq]
  refine Continuous.add ?_ continuous_const
  refine Continuous.sub ?_ ?_
  · refine continuous_finset_sum _ fun i _ => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).smul
      continuous_const
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).smul
      continuous_const

theorem sectorBoundaryPencil_affine (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (x y : ({i : Label B // f i = s} → ℝ) × ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    sectorBoundaryPencil ctx H f s σ η (a • x + b • y) =
      ((a : ℝ) : ℂ) • sectorBoundaryPencil ctx H f s σ η x +
      ((b : ℝ) : ℂ) • sectorBoundaryPencil ctx H f s σ η y := by
  rw [sectorBoundaryPencil_expand, sectorBoundaryPencil_expand, sectorBoundaryPencil_expand]
  have habC : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hSum :
      (∑ i : {i : Label B // f i = s},
          ((a : ℂ) * (x.1 i : ℂ) + (b : ℂ) * (y.1 i : ℂ)) *
            terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) p q) =
      (a : ℂ) * (∑ i : {i : Label B // f i = s},
          (x.1 i : ℂ) * terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) p q) +
      (b : ℂ) * (∑ i : {i : Label B // f i = s},
          (y.1 i : ℂ) * terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) p q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hSum]
  linear_combination ((η : ℂ) * (1 : Matter) p q) * habC.symm

/-- **FORWARD KREIN–MILMAN VERTEX-TO-POLYTOPE AFFINE TRANSFER + `ε ↓ 0` CLOSEDNESS:**
If for EVERY `ε > 0` there exists a finite nonempty subset `F ⊆ BSet` of actual signed-orbit
ratios such that `sectorBoundaryPencil ctx H f s σ (η + ε) v ⪰ 0` at EVERY extreme point
(vertex) `v ∈ (polytopePF F).extremePoints ℝ`, then `sectorBoundaryPencil ctx H f s σ η`
is PSD at EVERY true boundary point `(λ, boundaryParam BSet λ)`! -/
theorem boundary_shifted_pt_of_polytope_extremePoints (ctx : QuantumContext B)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (BSet : Set ({i : Label B // f i = s} → ℝ))
    (hNN : BSet ⊆ nonnegOrthant {i : Label B // f i = s})
    (hVert : ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ({i : Label B // f i = s} → ℝ),
        F.Nonempty ∧ (∀ q ∈ F, q ∈ BSet) ∧
        ∀ v ∈ (polytopePF F).extremePoints ℝ,
          (sectorBoundaryPencil ctx H f s σ (η + ε) v).PosSemidef)
    (lam : {i : Label B // f i = s} → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1) :
    (sectorBoundaryPencil ctx H f s σ η (lam, boundaryParam BSet lam)).PosSemidef := by
  refine posSemidef_of_forall_pos_add_smul_one _ fun ε hε => ?_
  obtain ⟨F, hFne, hFsub, hExtPSD⟩ := hVert ε hε
  let S_psd : Set (({i : Label B // f i = s} → ℝ) × ℝ) :=
    {x | (sectorBoundaryPencil ctx H f s σ (η + ε) x).PosSemidef}
  have hSClosed : IsClosed S_psd :=
    posSemidef_isClosed_matter.preimage (sectorBoundaryPencil_continuous ctx H f s σ (η + ε))
  have hSConv : Convex ℝ S_psd := by
    intro x hx y hy a b ha hb hab
    change (sectorBoundaryPencil ctx H f s σ (η + ε) (a • x + b • y)).PosSemidef
    rw [sectorBoundaryPencil_affine ctx H f s σ (η + ε) x y hab]
    exact (hx.smul (by exact_mod_cast ha)).add (hy.smul (by exact_mod_cast hb))
  have hPolySub : polytopePF F ⊆ S_psd := by
    rw [← closure_convexHull_extremePoints (polytopePF_isCompact F hFne) (polytopePF_convex F)]
    exact closure_minimal (convexHull_min hExtPSD hSConv) hSClosed
  have hMem : (lam, boundaryParam BSet lam) ∈ polytopePF F :=
    boundaryPoint_mem_polytopePF BSet hNN F hFsub lam hlam hSum
  have hPSD := hPolySub hMem
  have hEq : sectorBoundaryPencil ctx H f s σ η (lam, boundaryParam BSet lam) +
      ((ε : ℝ) : ℂ) • (1 : Matter) =
      sectorBoundaryPencil ctx H f s σ (η + ε) (lam, boundaryParam BSet lam) := by
    unfold sectorBoundaryPencil
    rw [Complex.ofReal_add, add_smul, add_assoc]
  rwa [hEq]

/-- Whenever `H.IsHermitian`, `sectorBoundaryPencil ctx H f s σ η x` is Hermitian for every `x`. -/
theorem sectorBoundaryPencil_isHermitian (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (x : ({i : Label B // f i = s} → ℝ) × ℝ) :
    (sectorBoundaryPencil ctx H f s σ η x).IsHermitian := by
  have hTPT : ∀ M : BusMat B, M.IsHermitian → (terminalPT ctx M).IsHermitian := by
    intro M hMh
    have hMatH : (terminalMatter ctx M).IsHermitian := by
      unfold terminalMatter
      rw [Matrix.IsHermitian]
      ext p q
      simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hFullH : (ctx.T * (ctx.ω.matrix ⊗ₖ M) * ctx.Tᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
          ctx.ω.positive.1.eq, hMh.eq, Matrix.mul_assoc]
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hFullH.eq (p, j)) (q, j)
    rw [Matrix.IsHermitian]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [terminalPT, Classification.partialTranspose, Matrix.conjTranspose_apply]
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hMatH.eq (a1, b2)) (a2, b1)
  have hInputH : (sectorBoundaryInput H f s x.1 σ x.2).IsHermitian := by
    have hDiagH : (embedSectorDiag f s x.1).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      simp only [embedSectorDiag, Matrix.conjTranspose_apply]
      by_cases hij : j = i
      · subst hij
        by_cases hi : f j = s <;> simp [hi]
      · simp [hij, Ne.symm hij]
    have hEsH : (embedSectorPhase H f s).IsHermitian := embedSectorPhase_isHermitian hH f s
    have hTrReal : star (embedSectorPhase H f s * embedSectorPhase H f s).trace =
        (embedSectorPhase H f s * embedSectorPhase H f s).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hEsH.eq]
    have hPhaseH : (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
        embedSectorPhase H f s).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, hTrReal, hEsH.eq]
    unfold sectorBoundaryInput
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hDiagH.eq, hPhaseH.eq]
  unfold sectorBoundaryPencil
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, (hTPT _ hInputH).eq]

/-- **CONVERSE COMPACTNESS SHARPNESS (FINITE INTERSECTION PROPERTY):**
Conversely, if `H.IsHermitian`, the diagonal probes are shifted-PT PSD (`t = 0`), AND the exact
boundary inequality holds (`∀ λ ∈ Δ_α, sectorBoundaryPencil ctx H f s σ η (λ, boundaryParam BSet λ) ⪰ 0`),
then for EVERY `ε > 0`, there EXISTS a finite nonempty subset `F ⊆ BSet` such that
`sectorBoundaryPencil ctx H f s σ (η + ε) x ⪰ 0` holds at EVERY point `x ∈ polytopePF F`
(and in particular at every extreme point of `P_F`)! -/
theorem exists_finite_polytope_of_boundary_shifted_pt (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (BSet : Set ({i : Label B // f i = s} → ℝ))
    (hNe : BSet.Nonempty)
    (hDiag : ∀ i : {i : Label B // f i = s},
      (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hBdry : ∀ lam : {i : Label B // f i = s} → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
      (sectorBoundaryPencil ctx H f s σ η (lam, boundaryParam BSet lam)).PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset ({i : Label B // f i = s} → ℝ),
      F.Nonempty ∧ (∀ q ∈ F, q ∈ BSet) ∧
      ∀ x ∈ polytopePF F, (sectorBoundaryPencil ctx H f s σ (η + ε) x).PosSemidef := by
  obtain ⟨q₀, hq₀⟩ := hNe
  let P₀ : Set (({i : Label B // f i = s} → ℝ) × ℝ) := polytopePF {q₀}
  have hP₀Comp : IsCompact P₀ := polytopePF_isCompact {q₀} (Finset.singleton_nonempty q₀)
  have hUnderPSD : ∀ x ∈ P₀, x.2 ≤ boundaryParam BSet x.1 →
      (sectorBoundaryPencil ctx H f s σ η x).PosSemidef := by
    rintro ⟨l, t⟩ ⟨hl, hs, ht, _⟩ htLe
    have hDiagL : (sectorBoundaryPencil ctx H f s σ η (l, 0)).PosSemidef := by
      have hEq : sectorBoundaryPencil ctx H f s σ η (l, 0) =
          ∑ i : {i : Label B // f i = s}, ((l i : ℝ) : ℂ) •
            (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) + ((η : ℝ) : ℂ) • (1 : Matter)) := by
        rw [sectorBoundaryPencil_expand]
        simp only [mul_zero, Complex.ofReal_zero, zero_smul, sub_zero, smul_add,
          Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_smul]
        have hsC : (∑ i : {i : Label B // f i = s}, ((l i : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
        rw [hsC, one_smul]
      rw [hEq]
      have hSumPSD : ∀ (tS : Finset {i : Label B // f i = s}),
          (∑ i ∈ tS, ((l i : ℝ) : ℂ) •
            (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
              ((η : ℝ) : ℂ) • (1 : Matter))).PosSemidef := by
        intro tS
        induction tS using Finset.induction_on with
        | empty => simpa using Matrix.PosSemidef.zero
        | @insert a t' ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hDiag a).smul (by exact_mod_cast (hl a))).add ih
      exact hSumPSD Finset.univ
    let tStar : ℝ := boundaryParam BSet l
    have hStarPSD : (sectorBoundaryPencil ctx H f s σ η (l, tStar)).PosSemidef := hBdry l hl hs
    by_cases htStar0 : tStar = 0
    · have ht0 : t = 0 := le_antisymm (htLe.trans_eq htStar0) ht
      subst ht0; exact hDiagL
    · have htStarPos : 0 < tStar := lt_of_le_of_ne (ht.trans htLe) (Ne.symm htStar0)
      let θ : ℝ := t / tStar
      have hθ0 : 0 ≤ θ := div_nonneg ht htStarPos.le
      have hθ1 : θ ≤ 1 := (div_le_one htStarPos).mpr htLe
      have hComb : (l, t) = (1 - θ) • (l, (0 : ℝ)) + θ • (l, tStar) := by
        ext i
        · simp [Pi.add_apply, Pi.smul_apply]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
          dsimp only [θ]; field_simp [htStarPos.ne']
      rw [hComb, sectorBoundaryPencil_affine ctx H f s σ η (l, 0) (l, tStar) (by ring)]
      exact (hDiagL.smul (by exact_mod_cast (show (0 : ℝ) ≤ 1 - θ by linarith))).add
        (hStarPSD.smul (by exact_mod_cast hθ0))
  let S_unit : Set (Path → ℂ) := {v | ∑ p : Path, ‖v p‖ ^ 2 = 1}
  have hSUnitComp : IsCompact S_unit := by
    have hClosed : IsClosed S_unit :=
      isClosed_eq (continuous_finset_sum _ fun p _ =>
        (continuous_norm.comp (continuous_apply p)).pow 2) continuous_const
    have hSub : S_unit ⊆ Metric.closedBall (0 : Path → ℂ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro p
      have hsq : ‖v p‖ ^ 2 ≤ 1 := by
        calc
          ‖v p‖ ^ 2 ≤ ∑ q : Path, ‖v q‖ ^ 2 :=
            Finset.single_le_sum (f := fun q : Path => ‖v q‖ ^ 2)
              (fun q _ => sq_nonneg _) (Finset.mem_univ p)
          _ = 1 := hv
      nlinarith [norm_nonneg (v p)]
    exact (isCompact_closedBall (0 : Path → ℂ) 1).of_isClosed_subset hClosed hSub
  let E_bad : Set (({i : Label B // f i = s} → ℝ) × ℝ) :=
    P₀ ∩ (Prod.fst '' {xv : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) |
      xv.1 ∈ P₀ ∧ xv.2 ∈ S_unit ∧
      (star xv.2 ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η xv.1).mulVec xv.2).re ≤ -ε})
  have hEComp : IsCompact E_bad := by
    let pairSet : Set ((({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ)) :=
      (P₀ ×ˢ S_unit) ∩ {xv : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) |
        (star xv.2 ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η xv.1).mulVec xv.2).re ≤ -ε}
    have hContQ : Continuous (fun xv : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) =>
        (star xv.2 ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η xv.1).mulVec xv.2).re) := by
      refine Complex.continuous_re.comp ?_
      change Continuous (fun xv : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) =>
        ∑ p : Path, star (xv.2 p) *
          ∑ q : Path, sectorBoundaryPencil ctx H f s σ η xv.1 p q * xv.2 q)
      refine continuous_finset_sum _ fun p _ => ?_
      refine (continuous_star.comp ((continuous_apply p).comp continuous_snd)).mul ?_
      refine continuous_finset_sum _ fun q _ => ?_
      have hMatCont : Continuous (fun xv : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) =>
          sectorBoundaryPencil ctx H f s σ η xv.1 p q) :=
        ((continuous_apply q).comp ((continuous_apply p).comp
          ((sectorBoundaryPencil_continuous ctx H f s σ η).comp continuous_fst)))
      exact hMatCont.mul ((continuous_apply q).comp continuous_snd)
    have hPairComp : IsCompact pairSet :=
      (hP₀Comp.prod hSUnitComp).of_isClosed_subset
        ((hP₀Comp.isClosed.prod hSUnitComp.isClosed).inter
          (isClosed_le hContQ continuous_const))
        Set.inter_subset_left
    have hImgComp : IsCompact (Prod.fst '' pairSet) := hPairComp.image continuous_fst
    have hEqE : E_bad = P₀ ∩ (Prod.fst '' pairSet) := by
      ext x; simp [E_bad, pairSet, and_assoc]
    rw [hEqE]
    exact hImgComp.of_isClosed_subset (hP₀Comp.isClosed.inter hImgComp.isClosed) Set.inter_subset_right
  let C : BSet → Set (({i : Label B // f i = s} → ℝ) × ℝ) :=
    fun q => {x | x.2 ≤ ∑ i : {i : Label B // f i = s}, x.1 i * q.1 i}
  have hCClosed : ∀ q : BSet, IsClosed (C q) := fun q =>
    isClosed_le continuous_snd
      (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul continuous_const)
  have hInterEmpty : E_bad ∩ ⋂ q : BSet, C q = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hxP₀, ⟨⟨x', v⟩, ⟨_, hvS, hvNeg⟩, rfl⟩⟩, hxAll⟩
    have hxLe : x'.2 ≤ boundaryParam BSet x'.1 := by
      refine le_csInf ⟨_, q₀, hq₀, rfl⟩ ?_
      rintro y ⟨q, hq, rfl⟩
      exact Set.mem_iInter.mp hxAll ⟨q, hq⟩
    have hPSD := hUnderPSD x' hxP₀ hxLe
    have hGe0 : 0 ≤ (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x').mulVec v).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 v)).1
    linarith
  obtain ⟨F₀, hF₀Empty⟩ := hEComp.elim_finite_subfamily_closed C hCClosed hInterEmpty
  let F : Finset ({i : Label B // f i = s} → ℝ) := insert q₀ (F₀.image Subtype.val)
  refine ⟨F, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hImg
    · exact hq₀
    · rcases Finset.mem_image.mp hImg with ⟨q', _, rfl⟩
      exact q'.2
  · intro x hxF
    have hxP₀ : x ∈ P₀ := by
      refine ⟨hxF.1, hxF.2.1, hxF.2.2.1, fun q hq => ?_⟩
      rw [Finset.mem_singleton] at hq
      rw [hq]
      exact hxF.2.2.2 q₀ (Finset.mem_insert_self _ _)
    have hxInF₀ : x ∈ ⋂ q ∈ F₀, C q := by
      simp only [Set.mem_iInter]
      intro q hq
      exact hxF.2.2.2 q.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hq))
    have hxNotBad : x ∉ E_bad := fun hxBad => by
      have : x ∈ E_bad ∩ ⋂ q ∈ F₀, C q := ⟨hxBad, hxInF₀⟩
      rw [hF₀Empty] at this
      exact this
    have hHerm : (sectorBoundaryPencil ctx H f s σ (η + ε) x).IsHermitian :=
      sectorBoundaryPencil_isHermitian ctx H hH f s σ (η + ε) x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    have hIm0 : (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v).im = 0 := by
      have hConj : star (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v) =
          star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hEq := congrFun (congrFun hHerm.eq p) q
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [hEq]; ring
      have hI := congrArg Complex.im hConj
      simp only [Complex.star_def, Complex.conj_im] at hI
      linarith
    rw [Complex.le_def]
    refine ⟨?_, hIm0.symm⟩
    let r2 : ℝ := ∑ p : Path, ‖v p‖ ^ 2
    by_cases hr2 : r2 = 0
    · have hv0 : v = 0 := by
        ext p
        have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp hr2 p (Finset.mem_univ p)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
      subst hv0; simp
    · have hr2Pos : 0 < r2 := lt_of_le_of_ne (Finset.sum_nonneg fun p _ => sq_nonneg _) (Ne.symm hr2)
      let r : ℝ := Real.sqrt r2
      have hrPos : 0 < r := Real.sqrt_pos.mpr hr2Pos
      let u : Path → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
      have huUnit : u ∈ S_unit := by
        change ∑ p : Path, ‖((r⁻¹ : ℝ) : ℂ) * v p‖ ^ 2 = 1
        have hEq : (∑ p : Path, ‖((r⁻¹ : ℝ) : ℂ) * v p‖ ^ 2) = (r ^ 2)⁻¹ * r2 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrPos),
            mul_pow, inv_pow, ← Finset.mul_sum, r2]
        rw [hEq, Real.sq_sqrt hr2Pos.le, inv_mul_cancel₀ hr2Pos.ne']
      have huGt : -ε < (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u).re := by
        by_contra hle
        push_neg at hle
        exact hxNotBad ⟨hxP₀, ⟨(x, u), ⟨hxP₀, huUnit, hle⟩, rfl⟩⟩
      have hScale : (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v).re =
          r2 * ((star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u).re + ε) := by
        have hvEq : v = ((r : ℝ) : ℂ) • u := by
          ext p
          simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hrPos.ne', Complex.ofReal_one, one_mul]
        have hMatSplit : sectorBoundaryPencil ctx H f s σ (η + ε) x =
            sectorBoundaryPencil ctx H f s σ η x + ((ε : ℝ) : ℂ) • (1 : Matter) := by
          unfold sectorBoundaryPencil; rw [Complex.ofReal_add, add_smul, add_assoc]
        have huu : star u ⬝ᵥ u = 1 := by
          have hSum : star u ⬝ᵥ u = ((∑ p : Path, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          rw [hSum, huUnit, Complex.ofReal_one]
        have hQuad : star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v =
            ((r2 : ℝ) : ℂ) * (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u + ((ε : ℝ) : ℂ)) := by
          rw [hMatSplit, hvEq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul, star_smul, dotProduct_add, dotProduct_smul, smul_dotProduct,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, huu, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          have hr2C : ((r : ℝ) : ℂ) * ((r : ℝ) : ℂ) = ((r2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr2Pos.le]
          calc
            ((r : ℝ) : ℂ) * (((r : ℝ) : ℂ) * (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u)) +
              ((ε : ℝ) : ℂ) * (((r : ℝ) : ℂ) * (((r : ℝ) : ℂ) * 1))
              = (((r : ℝ) : ℂ) * ((r : ℝ) : ℂ)) *
                  (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u + ((ε : ℝ) : ℂ)) := by ring
            _ = ((r2 : ℝ) : ℂ) *
                  (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ η x).mulVec u + ((ε : ℝ) : ℂ)) := by rw [hr2C]
        rw [hQuad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re]
      rw [hScale]
      exact mul_nonneg hr2Pos.le (by linarith)

/-- **EXACT BIDIRECTIONAL SHARPNESS EQUIVALENCE:**
Under `H.IsHermitian`, `BSet ⊆ nonnegOrthant`, `BSet.Nonempty`, and diagonal shifted-PT PSD,
the exact infinite-infimum boundary inequality `hBoundary` holds **IF AND ONLY IF** for every
`ε > 0` there exists a finite nonempty `F ⊆ BSet` whose extreme points (vertices) satisfy
`sectorBoundaryPencil ctx H f s σ (η + ε) v ⪰ 0`! -/
theorem boundary_shifted_pt_iff_polytope_extremePoints (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (BSet : Set ({i : Label B // f i = s} → ℝ))
    (hNN : BSet ⊆ nonnegOrthant {i : Label B // f i = s})
    (hNe : BSet.Nonempty)
    (hDiag : ∀ i : {i : Label B // f i = s},
      (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef) :
    (∀ lam : {i : Label B // f i = s} → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
      (sectorBoundaryPencil ctx H f s σ η (lam, boundaryParam BSet lam)).PosSemidef) ↔
    (∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ({i : Label B // f i = s} → ℝ),
        F.Nonempty ∧ (∀ q ∈ F, q ∈ BSet) ∧
        ∀ v ∈ (polytopePF F).extremePoints ℝ,
          (sectorBoundaryPencil ctx H f s σ (η + ε) v).PosSemidef) := by
  constructor
  · intro hBdry ε hε
    obtain ⟨F, hFne, hFsub, hAll⟩ :=
      exists_finite_polytope_of_boundary_shifted_pt ctx H hH f s σ η BSet hNe hDiag hBdry ε hε
    exact ⟨F, hFne, hFsub, fun v hv => hAll v (extremePoints_subset hv)⟩
  · intro hVert lam hlam hSum
    exact boundary_shifted_pt_of_polytope_extremePoints ctx H f s σ η BSet hNN hVert lam hlam hSum

end CompactPolytopeCertificate

/-! ## Section 3: Unified All-Bus & Model-Level Master Returns (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`) -/

section MasterReturns

/-- **100% UNCONDITIONAL CLOSURE OF EVERY UNITARY-DRESSED TERMINAL `T = V ⊗ₖ U` (ZERO EXIT HYPOTHESES!):**
Covers EVERY matter-independent terminal `T = I_4 ⊗ₖ U` AND every product-unitary-dressed terminal
`T = (U_A ⊗ₖ U_B) ⊗ₖ U` across EVERY finite nonempty bus `B`, BOTH `1C` and BOTH `1B` orientations! -/
theorem quantum_strict_b2_r1_not_gie_of_unitaryDressed_T
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (U : BusMat (Fin rest)) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = V ⊗ₖ U)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (false_of_strict_b2_r1_unitaryDressed_T ctx V hV U hU hT_eq H hH hd hn hk K f hCompare).elim

/-- **100% UNCONDITIONAL CLOSURE OF EVERY MATTER-INDEPENDENT TERMINAL `T = I_4 ⊗ₖ U` (ZERO EXIT HYPOTHESES!):** -/
theorem quantum_strict_b2_r1_not_gie_of_matterIndependent_T
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (U : BusMat (Fin rest)) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = (1 : Matter) ⊗ₖ U)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r1_not_gie_of_unitaryDressed_T kappa m hB hG hBg e hOrder ctx hω hT
    (1 : Matter) (by simp) U hU hT_eq H hH hd hn hk

/-- **100% UNCONDITIONAL CLOSURE OF EVERY PRODUCT-UNITARY-DRESSED TERMINAL `T = (U_A ⊗ₖ U_B) ⊗ₖ U`
(ZERO EXIT HYPOTHESES!):** -/
theorem quantum_strict_b2_r1_not_gie_of_productDressed_T
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (U : BusMat (Fin rest)) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT_eq : ctx.T = (UA ⊗ₖ UB) ⊗ₖ U)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hV : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 ∧ (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := by
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
        Matrix.one_kronecker_one]
  exact quantum_strict_b2_r1_not_gie_of_unitaryDressed_T kappa m hB hG hBg e hOrder ctx hω hT
    (UA ⊗ₖ UB) hV U hU hT_eq H hH hd hn hk

/-- **All-Bus Literal-Alphabet Compact-Polytope Vertex Master Return (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Discharges Module #132 (`quantum_strict_b2_r1_all_bus_not_gie_of_sepClock_boundary_ppt`) purely from
finite compact-polytope vertex certificates `P_F` over the ACTUAL literal signed alphabet
`S = wordLetters ∪ temporalLetters ∪ {T, D}` for every `ε > 0`, with ZERO `ω`-invertibility! -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_literalPolytope_vertices
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hTempMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hWordEq : localCircuit wordLetters = ctx.T)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hPolytope :
      let S : Set (Gate (Fin rest)) :=
        {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
          W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
      ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        ∀ (s : ℂ), (s = 1 ∨ s = -1) →
          (∀ i : {i : Label (Fin rest) // f i = s},
            (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
              ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
          (sectorH H f s ≠ 0 →
            (∀ ε : ℝ, 0 < ε →
              ∃ F : Finset ({i : Label (Fin rest) // f i = s} → ℝ),
                F.Nonempty ∧ (∀ q ∈ F, q ∈ posBudgetSet ctx S H f s) ∧
                ∀ v ∈ (polytopePF F).extremePoints ℝ,
                  (sectorBoundaryPencil ctx H f s 1 (11 / 1000 + ε) v).PosSemidef) ∧
            (∀ ε : ℝ, 0 < ε →
              ∃ F : Finset ({i : Label (Fin rest) // f i = s} → ℝ),
                F.Nonempty ∧ (∀ q ∈ F, q ∈ negBudgetSet ctx S H f s) ∧
                ∀ v ∈ (polytopePF F).extremePoints ℝ,
                  (sectorBoundaryPencil ctx H f s (-1) (11 / 1000 + ε) v).PosSemidef))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_all_bus_not_gie_of_sepClock_boundary_ppt
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk ρ hOut ?_
  dsimp only
  intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  let S : Set (Gate (Fin rest)) :=
    {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
      W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
  have hSec := hPolytope f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  refine ⟨hSec.1, fun hHsNe lam hlam hSum => ?_⟩
  have hPosNN : posBudgetSet ctx S H f s ⊆ nonnegOrthant {i : Label (Fin rest) // f i = s} :=
    posBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
  have hNegNN : negBudgetSet ctx S H f s ⊆ nonnegOrthant {i : Label (Fin rest) // f i = s} :=
    negBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
  exact ⟨boundary_shifted_pt_of_polytope_extremePoints ctx H f s 1 (11 / 1000)
      (posBudgetSet ctx S H f s) hPosNN (hSec.2 hHsNe).1 lam hlam hSum,
    boundary_shifted_pt_of_polytope_extremePoints ctx H f s (-1) (11 / 1000)
      (negBudgetSet ctx S H f s) hNegNN (hSec.2 hHsNe).2 lam hlam hSum⟩

/-- **UNIFIED MODEL-LEVEL MASTER RETURN (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Closes EVERY strict Rank-1 B2 quantum model (`1C` and both `1B` orientations across EVERY finite
nonempty bus `B`) via EITHER:
- **(Branch 1, 100% UNCONDITIONAL — ZERO exit hypotheses!):** `ctx.T = V ⊗ₖ U` for any unitary `V, U`
  (covering all matter-independent `I_4 ⊗ₖ U` and product-unitary-dressed `(U_A ⊗ₖ U_B) ⊗ₖ U` terminals!), OR
- **(Branch 2, Sharp Compact-Polytope Certificate `P_F`):** finite vertex certificates on the ACTUAL
  literal signed alphabet `S = wordLetters ∪ temporalLetters ∪ {T, D}` for every `ε > 0`! -/
theorem quantum_strict_b2_r1_literalPolytope_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrict : ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          ((∃ (V : Matter) (U : BusMat (Fin rest)),
              (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ ctx.T = V ⊗ₖ U) ∨
           (let S : Set (Gate (Fin rest)) :=
              {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
                W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
            ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
              (∀ i, f i = 1 ∨ f i = -1) →
              Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
              reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
                (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
              (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
              ∀ (s : ℂ), (s = 1 ∨ s = -1) →
                (∀ i : {i : Label (Fin rest) // f i = s},
                  (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
                (sectorH H f s ≠ 0 →
                  (∀ ε : ℝ, 0 < ε →
                    ∃ F : Finset ({i : Label (Fin rest) // f i = s} → ℝ),
                      F.Nonempty ∧ (∀ q ∈ F, q ∈ posBudgetSet ctx S H f s) ∧
                      ∀ v ∈ (polytopePF F).extremePoints ℝ,
                        (sectorBoundaryPencil ctx H f s 1 (11 / 1000 + ε) v).PosSemidef) ∧
                  (∀ ε : ℝ, 0 < ε →
                    ∃ F : Finset ({i : Label (Fin rest) // f i = s} → ℝ),
                      F.Nonempty ∧ (∀ q ∈ F, q ∈ negBudgetSet ctx S H f s) ∧
                      ∀ v ∈ (polytopePF F).extremePoints ℝ,
                        (sectorBoundaryPencil ctx H f s (-1) (11 / 1000 + ε) v).PosSemidef))))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hBranch⟩ :=
    hStrict rest hrest e ctx wordLetters temporalLetters
      hOrder hω hWordMem hTempMem hWordEq hTempEq hT
  rcases hBranch with ⟨V, U, hV, hU, hTeq⟩ | hPolytope
  · exact quantum_strict_b2_r1_not_gie_of_unitaryDressed_T
      kappa m hB hG hBg e hOrder ctx hω hT V hV U hU hTeq H hH hd hn hk
  · exact quantum_strict_b2_r1_all_bus_not_gie_of_literalPolytope_vertices
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
      hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm hPolytope

end MasterReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1LiteralPolytope

