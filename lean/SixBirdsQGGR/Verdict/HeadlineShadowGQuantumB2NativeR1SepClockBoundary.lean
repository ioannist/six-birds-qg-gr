import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PositiveCone
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12SingleOrderClose
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Dual Cone Boundary Shifted-PPT Equivalence (`X_{λ, t_*}` ↔ `closedBudgetCone`)
and Unconditional Separate-Clock `D_A^m D_B^n` Product-Diagonal Commutant Confinement
for `V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B` (`ROUTE-B2-R1-SEPARATE-CLOCK-BOUNDARY-PPT`)

Strictly additive Lean 4 mechanization of `ROUTE-B2-R1-SEPARATE-CLOCK-BOUNDARY-PPT`
over an **arbitrary finite nonempty bus** `{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]`
with **ZERO `ω`-invertibility assumptions**, covering `1C` (mixed–mixed) AND BOTH `1B`
(one-pure) orientations simultaneously, wiring directly into Module #125
(`HeadlineShadowGQuantumB2NativeR1PositiveCone`):

1. **Section 1 — Exact Dual Cone Boundary Equivalence (`X_{λ, t_*}` ↔ `closedBudgetCone`):**
   - Defines the sector-embedded phase `embedSectorPhase H f s`, the boundary probe
     `sectorBoundaryInput H f s λ σ t` (`X_{λ, t} = diag(λ) - σ t (embedH_s / Tr(H_s^2))`),
     and the boundary support parameter `boundaryParam BSet λ := sInf { ∑ i, λ i * q i | q ∈ BSet }`.
   - Proves `terminalPT_embedSectorPhase_eq`: because `embedH_s / Tr(H_s^2) - H / Tr(H^2)` lies
     in `InQuantumShadowKernel ctx.ω.matrix ctx.T` whenever `H` decouples across `f`-sectors,
     `terminalPT ctx (embedH_s / Tr(H_s^2)) = terminalPT ctx (H / Tr(H^2))`.
   - Proves **`mem_closedBudgetCone_iff_prob_dot_ge_sInf`** via finite-dimensional Hahn–Banach
     separation (`geometric_hahn_banach_closed_point`) + upward-closure nonnegativity of the
     separating normal: for any nonempty `BSet ⊆ nonnegOrthant α`,
     `u ∈ closedBudgetCone BSet ↔ ∀ λ prob, boundaryParam BSet λ ≤ ∑ i, λ i * u i`.
   - Proves **`diag_budget_of_sector_boundary_shifted_pt`**: the `4 × 4` boundary shifted-PPT
     condition `Φ_T(X_{λ, t_*(λ, σ)})^{Γ_B} + (11/1000) I_4 ⪰ 0` (together with diagonal probes
     `E_{ii}` when `H_s = 0`) implies the exact `hBudget` premise of Module #125 (`L994`/`L1050`)!

2. **Section 2 — Unconditional Separate-Clock `D_A^m D_B^n` Product-Diagonal Commutant Confinement:**
   - Defines the separate single-site temporal operators `clockOpA ctx.LA` (`D_A`) and
     `clockOpB ctx.LB` (`D_B`) and physical-order matter marginals `orderMatterMarginal ctx W X c` (`R_0, R_1`).
   - Proves unconditionally from `D_A, D_B ∈ ctx.G` and `ctx.hAnn`:
     - `R_0 + R_1 = 0` (`R_1 = -R_0`) and `R_0.trace = 0`,
     - `Commute R_0 ((((ctx.LA 1) ^ m)ᴴ * (ctx.LA 0) ^ m) ⊗ₖ 1)` and
       `Commute R_0 (1 ⊗ₖ (((ctx.LB 1) ^ n)ᴴ * (ctx.LB 0) ^ n))` for all `m, n : ℕ`, AND
       `Commute R_0 (((ctx.LA 1)ᴴ * ctx.LA 0) ^ m ⊗ₖ 1)` and
       `Commute R_0 (1 ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0) ^ n)` for all `m, n : ℕ`,
     - **`orderMatterMarginal_product_diagonal_confinement`**: from `ctx.hTO_not_prop` alone
       (via `2 × 2` adjugate Fuglede + `Matrix.IsHermitian.spectral_theorem`), there exist fixed
       clock-determined unitaries `UA, UB` (independent of `W` and `X`!) such that for EVERY
       `W ∈ ctx.G` and EVERY strict-kernel probe `X`, `R_0 = (UA ⊗ₖ UB) * diag(d) * (UA ⊗ₖ UB)ᴴ`
       with `∑ p, d p = 0` (exact 3-dim trace-zero product-diagonal algebra confinement!),
     - **`separate_clock_powers_crossed_source`**: exact pre-`T` crossed source identity
       `D_A^m D_B^n ((ω_A ⊗ ω_B) ⊗ E_{ij}) (D_A^m D_B^n)ᴴ = ((LA_{i.1}^m ω_A (LA_{j.1}^m)ᴴ) ⊗ (LB_{i.1}^n ω_B (LB_{j.1}^n)ᴴ)) ⊗ E_{ij}`,
     - **`reached_comparison_sector_order_insertion`**: exact sector-supported weighted comparison
       insertion `matterBlock ctx.T k i * ω = matterBlock ctx.T k i * (((1/2) • (1 + sgn(k.1) s K)) * ω)`.

3. **Section 3 — Unified All-Bus & Literal Model-Level Master Returns:**
   - `quantum_strict_b2_r1_all_bus_not_gie_of_sepClock_boundary_ppt` and
     `quantum_strict_b2_r1_model_not_gie_of_sepClock_boundary_ppt` directly discharge Module #125
     to `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across EVERY
     finite nonempty bus `B`, BOTH `1C` and BOTH `1B` orientations, with ZERO `ω`-invertibility!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical Pointwise

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1SepClockBoundary

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR12SingleOrderClose
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Dual Cone Boundary Equivalence (`X_{λ, t_*}` ↔ `closedBudgetCone`) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Zero-extended restriction `embedH_s` of `H` to sign sector `{i : Label B // f i = s}`. -/
def embedSectorPhase (H : BusMat B) (f : Label B → ℂ) (s : ℂ) : BusMat B :=
  fun i j => if f i = s ∧ f j = s then H i j else 0

omit [Fintype B] [Nonempty B] in
/-- Zero-extended diagonal matrix of `λ : {i : Label B // f i = s} → ℝ` on `BusMat B`. -/
def embedSectorDiag (f : Label B → ℂ) (s : ℂ) (lam : {i : Label B // f i = s} → ℝ) : BusMat B :=
  Matrix.diagonal fun i => if h : f i = s then (lam ⟨i, h⟩ : ℂ) else 0

omit [Nonempty B] in
/-- Exact dual cone boundary probe `X_{λ, t} = diag(λ) - (σ * t) • (embedH_s / Tr(embedH_s^2))`
extended by zero outside `{i : Label B // f i = s}`. -/
def sectorBoundaryInput (H : BusMat B) (f : Label B → ℂ) (s : ℂ)
    (lam : {i : Label B // f i = s} → ℝ) (σ t : ℝ) : BusMat B :=
  embedSectorDiag f s lam -
    ((σ * t : ℝ) : ℂ) •
      (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ • embedSectorPhase H f s)

/-- Dual boundary support value `t_*(λ) := inf_{q ∈ BSet} (∑ i, λ i * q i)`. -/
def boundaryParam {α : Type*} [Fintype α] (BSet : Set (α → ℝ)) (lam : α → ℝ) : ℝ :=
  sInf ((fun q : α → ℝ => ∑ i : α, lam i * q i) '' BSet)

/-- For any nonzero Hermitian matrix `A`, `(A * A).trace ≠ 0` (in fact `0 < (A * A).trace.re`). -/
theorem trace_mul_self_ne_zero_of_isHermitian_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : A.IsHermitian) (hNe : A ≠ 0) :
    (A * A).trace ≠ 0 := by
  obtain ⟨u, v, huv⟩ : ∃ u v : ι, A u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hNe (Matrix.ext hc)
  have hSq : (A * A).trace = ∑ i : ι, ∑ j : ι, (Complex.normSq (A i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : A j i = star (A i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj]
  have hPos : 0 < (A * A).trace.re := by
    rw [hSq, Complex.re_sum]
    simp_rw [Complex.re_sum, Complex.ofReal_re]
    have h0 : 0 < Complex.normSq (A u v) := Complex.normSq_pos.mpr huv
    have h1 : Complex.normSq (A u v) ≤ ∑ j : ι, Complex.normSq (A u j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ v)
    have h2 : (∑ j : ι, Complex.normSq (A u j)) ≤
        ∑ i : ι, ∑ j : ι, Complex.normSq (A i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ u)
    linarith
  intro hZero
  rw [hZero, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem embedSectorPhase_isHermitian {H : BusMat B} (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) :
    (embedSectorPhase H f s).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, embedSectorPhase]
  by_cases hi : f i = s <;> by_cases hj : f j = s
  · simp only [hi, hj, and_self, ↓reduceIte]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem embedSectorPhase_ne_zero_of_sectorH_ne_zero {H : BusMat B} {f : Label B → ℂ} {s : ℂ}
    (hHsNe : sectorH H f s ≠ 0) :
    embedSectorPhase H f s ≠ 0 := by
  intro hZero
  apply hHsNe
  ext i j
  have h := congrFun (congrFun hZero i.1) j.1
  simpa [embedSectorPhase, sectorH, i.2, j.2] using h

/-- **Strict-Kernel Identification of Sector-Embedded Phase:**
Whenever `H` has zero diagonal and `sectorH H f s ≠ 0`, the difference
`embedH_s / Tr(embedH_s^2) - H / Tr(H^2)` lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T`,
so `terminalPT` agrees identically on both! -/
theorem terminalPT_embedSectorPhase_eq (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ)
    (hHsNe : sectorH H f s ≠ 0) :
    terminalPT ctx
        (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ • embedSectorPhase H f s) =
      terminalPT ctx (((H * H).trace)⁻¹ • H) := by
  let Es : BusMat B := embedSectorPhase H f s
  have hEsH : Es.IsHermitian := embedSectorPhase_isHermitian hH f s
  have hEsNe : Es ≠ 0 := embedSectorPhase_ne_zero_of_sectorH_ne_zero hHsNe
  have hTrEsNe : (Es * Es).trace ≠ 0 := trace_mul_self_ne_zero_of_isHermitian_ne_zero hEsH hEsNe
  have hTrHNe : (H * H).trace ≠ 0 := trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn
  have hTrMatch : (H * Es).trace = (Es * Es).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Es, embedSectorPhase]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : f i = s <;> by_cases hj : f j = s <;> simp [hi, hj]
  let Δ : BusMat B := ((Es * Es).trace)⁻¹ • Es - ((H * H).trace)⁻¹ • H
  have hΔker : InQuantumShadowKernel ctx.ω.matrix ctx.T Δ := by
    rw [hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Δ, Es, embedSectorPhase, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hd i,
        ite_self, mul_zero, sub_self]
    · simp only [Δ, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hTrMatch]
      rw [inv_mul_cancel₀ hTrEsNe, inv_mul_cancel₀ hTrHNe, sub_self]
  have hAnnΔ : terminalMatter ctx Δ = 0 := (ctx.hAnn ctx.T ctx.hT_mem Δ hΔker).1
  have hSubZero : terminalMatter ctx (((Es * Es).trace)⁻¹ • Es) -
      terminalMatter ctx (((H * H).trace)⁻¹ • H) = 0 := by
    have hLin : terminalMatter ctx Δ =
        terminalMatter ctx (((Es * Es).trace)⁻¹ • Es) -
          terminalMatter ctx (((H * H).trace)⁻¹ • H) := by
      unfold terminalMatter
      change partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (((Es * Es).trace)⁻¹ • Es -
          ((H * H).trace)⁻¹ • H)) * ctx.Tᴴ) = _
      have hK : ctx.ω.matrix ⊗ₖ (((Es * Es).trace)⁻¹ • Es - ((H * H).trace)⁻¹ • H) =
          ctx.ω.matrix ⊗ₖ (((Es * Es).trace)⁻¹ • Es) -
            ctx.ω.matrix ⊗ₖ (((H * H).trace)⁻¹ • H) := by
        ext ⟨p1, i1⟩ ⟨p2, i2⟩
        simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hK, Matrix.mul_sub, Matrix.sub_mul, partialTraceRight_sub]
    rwa [hLin] at hAnnΔ
  have hEqM : terminalMatter ctx (((Es * Es).trace)⁻¹ • Es) =
      terminalMatter ctx (((H * H).trace)⁻¹ • H) := sub_eq_zero.mp hSubZero
  unfold terminalPT
  exact congrArg Classification.partialTranspose hEqM

private theorem terminalPT_sub (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X - Y) = terminalPT ctx X - terminalPT ctx Y := by
  have hM : terminalMatter ctx (X - Y) = terminalMatter ctx X - terminalMatter ctx Y := by
    unfold terminalMatter
    have hK : ctx.ω.matrix ⊗ₖ (X - Y) = ctx.ω.matrix ⊗ₖ X - ctx.ω.matrix ⊗ₖ Y := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, partialTraceRight_sub]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [terminalPT, Classification.partialTranspose, hM]

private theorem terminalPT_smul (ctx : QuantumContext B) (c : ℂ) (X : BusMat B) :
    terminalPT ctx (c • X) = c • terminalPT ctx X := by
  have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
    unfold terminalMatter
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext p q
    simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [terminalPT, Classification.partialTranspose, hM]

private theorem terminalPT_sum {ι : Type*} (ctx : QuantumContext B) (s : Finset ι)
    (F : ι → BusMat B) :
    terminalPT ctx (∑ i ∈ s, F i) = ∑ i ∈ s, terminalPT ctx (F i) := by
  have hM : terminalMatter ctx (∑ i ∈ s, F i) = ∑ i ∈ s, terminalMatter ctx (F i) := by
    unfold terminalMatter
    have hK : ctx.ω.matrix ⊗ₖ (∑ i ∈ s, F i) = ∑ i ∈ s, (ctx.ω.matrix ⊗ₖ F i) := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hK, Matrix.mul_sum, Matrix.sum_mul]
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [terminalPT, Classification.partialTranspose, hM, Matrix.sum_apply]

omit [Nonempty B] in
/-- Exact expansion of `embedSectorDiag f s lam` as a finite linear combination of `Matrix.single`. -/
theorem embedSectorDiag_eq_sum (f : Label B → ℂ) (s : ℂ)
    (lam : {i : Label B // f i = s} → ℝ) :
    embedSectorDiag f s lam =
      ∑ i : {i : Label B // f i = s}, (lam i : ℂ) • Matrix.single i.1 i.1 (1 : ℂ) := by
  ext a b
  simp only [embedSectorDiag, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases ha : f a = s
    · rw [dif_pos ha, if_pos rfl]
      rw [Finset.sum_eq_single (⟨a, ha⟩ : {i : Label B // f i = s})]
      · simp
      · intro j _ hja
        have hne : j.1 ≠ a := fun h => hja (Subtype.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ (⟨a, ha⟩ : {i : Label B // f i = s}))).elim
    · rw [dif_neg ha, if_pos rfl]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 ≠ a := fun h => ha (h ▸ j.2)
      simp [hne]
  · rw [if_neg hab]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : j.1 = a
    · subst h1; simp [hab]
    · simp [h1]

/-- **Finite-Dimensional Hahn–Banach Dual Cone Equivalence:**
For ANY finite type `α`, ANY nonempty `BSet ⊆ nonnegOrthant α`, and ANY `u : α → ℝ`:
`u ∈ closedBudgetCone BSet ↔ ∀ λ probability vector on α, boundaryParam BSet λ ≤ ∑ i, λ i * u i`! -/
theorem mem_closedBudgetCone_iff_prob_dot_ge_sInf {α : Type*} [Fintype α] [DecidableEq α]
    (BSet : Set (α → ℝ)) (hNe : BSet.Nonempty) (hNN : BSet ⊆ nonnegOrthant α)
    (u : α → ℝ) :
    u ∈ closedBudgetCone BSet ↔
      ∀ lam : α → ℝ, (∀ i, 0 ≤ lam i) → (∑ i : α, lam i = 1) →
        boundaryParam BSet lam ≤ ∑ i : α, lam i * u i := by
  have hBddBelow : ∀ lam : α → ℝ, (∀ i, 0 ≤ lam i) →
      BddBelow ((fun q : α → ℝ => ∑ i : α, lam i * q i) '' BSet) := by
    intro lam hlam
    refine ⟨0, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hNN hq i)
  constructor
  · intro hu lam hlam _
    let m : ℝ := boundaryParam BSet lam
    let Hhalf : Set (α → ℝ) := {x : α → ℝ | m ≤ ∑ i : α, lam i * x i}
    have hClosed : IsClosed Hhalf := by
      have hCont : Continuous (fun x : α → ℝ => ∑ i : α, lam i * x i) :=
        continuous_finset_sum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
      exact isClosed_Ici.preimage hCont
    have hConv : Convex ℝ Hhalf := by
      intro x hx y hy a b ha hb hab
      change m ≤ ∑ i : α, lam i * (a * x i + b * y i)
      have hSplit : ∑ i : α, lam i * (a * x i + b * y i) =
          a * (∑ i : α, lam i * x i) + b * (∑ i : α, lam i * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hSplit]
      calc
        m = (a + b) * m := by rw [hab, one_mul]
        _ = a * m + b * m := by ring
        _ ≤ a * (∑ i : α, lam i * x i) + b * (∑ i : α, lam i * y i) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hBsub : BSet ⊆ Hhalf := by
      intro q hq
      exact csInf_le (hBddBelow lam hlam) ⟨q, hq, rfl⟩
    have hHullSub : convexHull ℝ BSet ⊆ Hhalf := convexHull_min hBsub hConv
    have hSumSub : convexHull ℝ BSet + nonnegOrthant α ⊆ Hhalf := by
      rintro z ⟨x, hx, r, hr, rfl⟩
      change m ≤ ∑ i : α, lam i * (x i + r i)
      have hSplit : ∑ i : α, lam i * (x i + r i) =
          (∑ i : α, lam i * x i) + ∑ i : α, lam i * r i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hSplit]
      have hR : 0 ≤ ∑ i : α, lam i * r i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hr i)
      have hxM : m ≤ ∑ i : α, lam i * x i := hHullSub hx
      linarith
    exact closure_minimal hSumSub hClosed hu
  · intro hAll
    by_contra huNot
    have hConvOrth : Convex ℝ (nonnegOrthant α) := by
      intro x hx y hy a b ha hb _ i
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    have hConvC : Convex ℝ (closedBudgetCone BSet) :=
      ((convex_convexHull ℝ BSet).add hConvOrth).closure
    have hClosedC : IsClosed (closedBudgetCone BSet) := isClosed_closure
    obtain ⟨φ, c, hφC, hφu⟩ :=
      geometric_hahn_banach_closed_point hConvC hClosedC huNot
    let ψ : (α → ℝ) →L[ℝ] ℝ := -φ
    let d : ℝ := -c
    have hψu : ψ u < d := by simpa [ψ, d] using neg_lt_neg hφu
    have hψC : ∀ x ∈ closedBudgetCone BSet, d < ψ x := fun x hx => by
      simpa [ψ, d] using neg_lt_neg (hφC x hx)
    let eVec : α → (α → ℝ) := fun i => Pi.single (M := fun _ => ℝ) i (1 : ℝ)
    let w : α → ℝ := fun i => ψ (eVec i)
    have hψEval : ∀ x : α → ℝ, ψ x = ∑ i : α, w i * x i := by
      intro x
      have hxEq : x = ∑ i : α, x i • eVec i := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact (h (Finset.mem_univ j)).elim
      conv_lhs => rw [hxEq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨q₀, hq₀⟩ := hNe
    have hq₀C : q₀ ∈ closedBudgetCone BSet := by
      apply subset_closure
      refine ⟨q₀, subset_convexHull ℝ BSet hq₀, 0, fun _ => le_rfl, add_zero q₀⟩
    have hwNN : ∀ i : α, 0 ≤ w i := by
      intro i
      by_contra hlt
      push_neg at hlt
      let t : ℝ := (|d| + |ψ q₀| + 1) / (-w i)
      have htPos : 0 < t := div_pos (by positivity) (by linarith)
      have hRay : q₀ + t • eVec i ∈ closedBudgetCone BSet := by
        apply subset_closure
        refine ⟨q₀, subset_convexHull ℝ BSet hq₀, t • eVec i, ?_, rfl⟩
        intro j
        by_cases hj : j = i
        · subst hj; simp [eVec, htPos.le]
        · simp [eVec, Pi.single_eq_of_ne hj]
      have hGt := hψC _ hRay
      rw [map_add, map_smul, smul_eq_mul] at hGt
      have hEvalT : t * w i = -(|d| + |ψ q₀| + 1) := by
        have hne : w i ≠ 0 := hlt.ne
        dsimp only [t]
        field_simp [hne]
      have hGt' : d < ψ q₀ - (|d| + |ψ q₀| + 1) := by
        have : ψ q₀ + t * w i = ψ q₀ - (|d| + |ψ q₀| + 1) := by rw [hEvalT]; ring
        linarith
      have h1 : ψ q₀ ≤ |ψ q₀| := le_abs_self _
      have h2 : -d ≤ |d| := neg_le_abs _
      linarith
    have hSumPos : 0 < ∑ i : α, w i := by
      by_contra hle
      push_neg at hle
      have hSum0 : ∑ i : α, w i = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hwNN i)
      have hAll0 : ∀ i ∈ (Finset.univ : Finset α), w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hwNN i).mp hSum0
      have hu0 : ψ u = 0 := by
        rw [hψEval]; exact Finset.sum_eq_zero fun i hi => by simp [hAll0 i hi]
      have hq0 : ψ q₀ = 0 := by
        rw [hψEval]; exact Finset.sum_eq_zero fun i hi => by simp [hAll0 i hi]
      linarith [hψu, hψC q₀ hq₀C]
    let S_w : ℝ := ∑ i : α, w i
    let lam : α → ℝ := fun i => w i / S_w
    have hlamNN : ∀ i, 0 ≤ lam i := fun i => div_nonneg (hwNN i) hSumPos.le
    have hlamSum : ∑ i : α, lam i = 1 := by
      simp only [lam, ← Finset.sum_div]
      exact div_self hSumPos.ne'
    have hDotScale : ∀ x : α → ℝ, ∑ i : α, lam i * x i = ψ x / S_w := by
      intro x
      rw [hψEval, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by simp only [lam]; ring
    have hInfGe : d / S_w ≤ boundaryParam BSet lam := by
      refine le_csInf ⟨_, q₀, hq₀, rfl⟩ ?_
      rintro y ⟨q, hq, rfl⟩
      dsimp only
      rw [hDotScale]
      have hqC : q ∈ closedBudgetCone BSet :=
        subset_closure ⟨q, subset_convexHull ℝ BSet hq, 0, fun _ => le_rfl, add_zero q⟩
      exact (div_le_div_iff_of_pos_right hSumPos).mpr (hψC q hqC).le
    have hULt : ∑ i : α, lam i * u i < d / S_w := by
      rw [hDotScale]
      exact (div_lt_div_iff_of_pos_right hSumPos).mpr hψu
    have hGe := hAll lam hlamNN hlamSum
    linarith

/-- Every point in `posBudgetSet` or `negBudgetSet` lies in `nonnegOrthant` whenever `∀ i, H i i = 0`. -/
theorem posBudgetSet_subset_nonnegOrthant_of_diag_zero (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hd : ∀ i, H i i = 0) (f : Label B → ℂ) (s : ℂ) :
    posBudgetSet ctx S H f s ⊆ nonnegOrthant {i : Label B // f i = s} := by
  rintro q ⟨p, c, hcPos, hEntry, rfl⟩ i
  have hPsd := readoutConeEntry_posSemidef ctx S H f s hEntry
  have hDiag := (Complex.nonneg_iff.mp (hPsd.diag_nonneg (i := i))).1
  have hpi : 0 ≤ p i := by
    simpa [sectorSliceMatrix, sectorH, hd i.1, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply] using hDiag
  exact div_nonneg hpi hcPos.le

theorem negBudgetSet_subset_nonnegOrthant_of_diag_zero (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hd : ∀ i, H i i = 0) (f : Label B → ℂ) (s : ℂ) :
    negBudgetSet ctx S H f s ⊆ nonnegOrthant {i : Label B // f i = s} := by
  rintro q ⟨p, c, hcNeg, hEntry, rfl⟩ i
  have hPsd := readoutConeEntry_posSemidef ctx S H f s hEntry
  have hDiag := (Complex.nonneg_iff.mp (hPsd.diag_nonneg (i := i))).1
  have hpi : 0 ≤ p i := by
    simpa [sectorSliceMatrix, sectorH, hd i.1, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply] using hDiag
  exact div_nonneg hpi (by linarith)

/-- Whenever `ctx.T ∈ S` and `H` is strict, BOTH `posBudgetSet ctx S H f s` and
`negBudgetSet ctx S H f s` are unconditionally nonempty (via Module #125's
`exists_terminal_pop_pos_and_neg_coeff`). -/
theorem posBudgetSet_and_negBudgetSet_nonempty (ctx : QuantumContext B) (S : Set (Gate B))
    (hTmemS : ctx.T ∈ S)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) :
    (posBudgetSet ctx S H f s).Nonempty ∧ (negBudgetSet ctx S H f s).Nonempty := by
  obtain ⟨⟨jp, pp, cp, hcp, _, hEqp⟩, ⟨jm, pm, cm, hcm, _, hEqm⟩⟩ :=
    exists_terminal_pop_pos_and_neg_coeff ctx H hH hd hn hk
  have hSub : ∀ (j : Label B) (p : Label B → ℝ) (c : ℝ),
      compressedEffect ctx.ω.matrix ctx.T j = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H →
      (compressedEffect ctx.ω.matrix ctx.T j).submatrix Subtype.val Subtype.val =
        sectorSliceMatrix (sectorH H f s) (fun i => p i.1) c := by
    intro j p c hEq
    ext i k
    simp only [hEq, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      sectorSliceMatrix, sectorH, Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik; simp
    · have hval : i.1 ≠ k.1 := fun h => hik (Subtype.ext h)
      simp [hik, hval]
  refine ⟨⟨fun i => pp i.1 / cp, fun i => pp i.1, cp, hcp, ?_, rfl⟩,
    ⟨fun i => pm i.1 / (-cm), fun i => pm i.1, cm, hcm, ?_, rfl⟩⟩
  · exact ⟨ctx.T, SignedWordSubgroup.gen hTmemS, Or.inl ⟨jp, hSub jp pp cp hEqp⟩⟩
  · exact ⟨ctx.T, SignedWordSubgroup.gen hTmemS, Or.inl ⟨jm, hSub jm pm cm hEqm⟩⟩

/-- **Exact Dual Boundary Shifted-PPT ⇒ Module #125 Closed-Budget Premise (`hBudget`):** -/
theorem diag_budget_of_sector_boundary_shifted_pt (ctx : QuantumContext B) (S : Set (Gate B))
    (hTmemS : ctx.T ∈ S)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ)
    (hDiag : ∀ i : {i : Label B // f i = s},
      (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hBdPos : sectorH H f s ≠ 0 →
      ∀ lam : {i : Label B // f i = s} → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
        (terminalPT ctx (sectorBoundaryInput H f s lam 1
            (boundaryParam (posBudgetSet ctx S H f s) lam)) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hBdNeg : sectorH H f s ≠ 0 →
      ∀ lam : {i : Label B // f i = s} → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
        (terminalPT ctx (sectorBoundaryInput H f s lam (-1)
            (boundaryParam (negBudgetSet ctx S H f s) lam)) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (v : Path → ℂ) (hv : ∑ p : Path, star (v p) * v p = 1) :
    let H_s := sectorH H f s
    let a : {i : Label B // f i = s} → ℝ := fun i =>
      (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
    let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
    ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
    ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
    ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s)) := by
  intro H_s a b
  have hvDot : star v ⬝ᵥ v = 1 := by simpa [dotProduct, Pi.star_apply] using hv
  have hQuadShift : ∀ (M : Matter),
      (M + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef →
      0 ≤ (11 / 1000 : ℝ) + (star v ⬝ᵥ (M *ᵥ v)).re := by
    intro M hPos
    have hNN := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 v)).1
    have hEval : (star v ⬝ᵥ ((M + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v)).re =
        (star v ⬝ᵥ (M *ᵥ v)).re + (11 / 1000 : ℝ) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, hvDot, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
    linarith
  have hQuadBd : ∀ (hHsNe : H_s ≠ 0) (lam : {i : Label B // f i = s} → ℝ)
      (_ : ∀ i, 0 ≤ lam i) (hSum : ∑ i, lam i = 1) (σ t : ℝ),
      (terminalPT ctx (sectorBoundaryInput H f s lam σ t) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef →
      σ * t * b ≤ ∑ i, lam i * a i := by
    intro hHsNe lam _ hSum σ t hPos
    have hNN := hQuadShift _ hPos
    have hExp : terminalPT ctx (sectorBoundaryInput H f s lam σ t) =
        (∑ i : {i : Label B // f i = s}, (lam i : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 1)) -
        ((σ * t : ℝ) : ℂ) • terminalPT ctx (((H * H).trace)⁻¹ • H) := by
      simp only [sectorBoundaryInput, terminalPT_sub, terminalPT_smul,
        terminalPT_embedSectorPhase_eq ctx H hH hd hn hk f s hHsNe,
        embedSectorDiag_eq_sum, terminalPT_sum]
    have hEval : (star v ⬝ᵥ (terminalPT ctx (sectorBoundaryInput H f s lam σ t) *ᵥ v)).re =
        (∑ i, lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re) -
          σ * t * b := by
      rw [hExp, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      congr 1
      · have hS : (∑ i : {i : Label B // f i = s},
              (lam i : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 1)) *ᵥ v =
            ∑ i : {i : Label B // f i = s},
              (lam i : ℂ) • (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v) := by
          ext p
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          exact Finset.sum_comm
        rw [hS, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, b]
    have hSumA : ∑ i, lam i * a i =
        (11 / 1000 : ℝ) + ∑ i, lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re := by
      have h1 : ∑ i, lam i * a i =
          (∑ i, lam i * (11 / 1000 : ℝ)) +
          ∑ i, lam i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [a]; ring
      rw [h1, ← Finset.sum_mul, hSum, one_mul]
    linarith
  obtain ⟨hPosNe, hNegNe⟩ := posBudgetSet_and_negBudgetSet_nonempty ctx S hTmemS H hH hd hn hk f s
  have hPosNN := posBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
  have hNegNN := negBudgetSet_subset_nonnegOrthant_of_diag_zero ctx S H hd f s
  refine ⟨fun _ i => hQuadShift _ (hDiag i), ?_, ?_⟩
  · rintro ⟨hbPos, hHsNe⟩
    rw [mem_closedBudgetCone_iff_prob_dot_ge_sInf _ hPosNe hPosNN]
    intro lam hlam hSum
    have hIneq := hQuadBd hHsNe lam hlam hSum 1
      (boundaryParam (posBudgetSet ctx S H f s) lam) (hBdPos hHsNe lam hlam hSum)
    have hDiv : ∑ i, lam i * (a i / b) = (∑ i, lam i * a i) / b := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hDiv, le_div_iff₀ hbPos]
    linarith
  · rintro ⟨hbNeg, hHsNe⟩
    rw [mem_closedBudgetCone_iff_prob_dot_ge_sInf _ hNegNe hNegNN]
    intro lam hlam hSum
    have hIneq := hQuadBd hHsNe lam hlam hSum (-1)
      (boundaryParam (negBudgetSet ctx S H f s) lam) (hBdNeg hHsNe lam hlam hSum)
    have hPosB : 0 < -b := by linarith
    have hDiv : ∑ i, lam i * (a i / (-b)) = (∑ i, lam i * a i) / (-b) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hDiv, le_div_iff₀ hPosB]
    linarith

/-! ## Section 2: Unconditional Separate-Clock `D_A^m D_B^n` Product-Diagonal Commutant Confinement -/

omit [Fintype B] [Nonempty B] in
/-- Separate Site-A temporal clock operator `D_A = ∑ c, (LA c ⊗ 1_B) ⊗ orderProj c`. -/
def clockOpA (LA : Qubit → QMat) : Gate B :=
  ∑ c : Qubit, (LA c ⊗ₖ (1 : QMat)) ⊗ₖ orderProj c

omit [Fintype B] [Nonempty B] in
/-- Separate Site-B temporal clock operator `D_B = ∑ c, (1_A ⊗ LB c) ⊗ orderProj c`. -/
def clockOpB (LB : Qubit → QMat) : Gate B :=
  ∑ c : Qubit, ((1 : QMat) ⊗ₖ LB c) ⊗ₖ orderProj c

omit [Fintype B] [Nonempty B] in
@[simp] theorem clockOpA_apply (LA : Qubit → QMat) (a₁ b₁ a₂ b₂ : Qubit) (m₁ m₂ : Label B) :
    clockOpA LA ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
      (LA m₁.1 a₁ a₂ * if b₁ = b₂ then (1 : ℂ) else 0) * if m₁ = m₂ then (1 : ℂ) else 0 := by
  simp only [clockOpA, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single m₁.1]
  · by_cases hm : m₁ = m₂
    · subst hm; simp
    · simp [hm]
  · intro c _ hc
    by_cases hm : m₁ = m₂
    · subst hm; simp [Ne.symm hc]
    · simp [hm]
  · intro h; exact (h (Finset.mem_univ m₁.1)).elim

omit [Fintype B] [Nonempty B] in
@[simp] theorem clockOpB_apply (LB : Qubit → QMat) (a₁ b₁ a₂ b₂ : Qubit) (m₁ m₂ : Label B) :
    clockOpB LB ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
      ((if a₁ = a₂ then (1 : ℂ) else 0) * LB m₁.1 b₁ b₂) * if m₁ = m₂ then (1 : ℂ) else 0 := by
  simp only [clockOpB, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single m₁.1]
  · by_cases hm : m₁ = m₂
    · subst hm; simp
    · simp [hm]
  · intro c _ hc
    by_cases hm : m₁ = m₂
    · subst hm; simp [Ne.symm hc]
    · simp [hm]
  · intro h; exact (h (Finset.mem_univ m₁.1)).elim

omit [Nonempty B] in
theorem clockOpA_mul_clockOpB_eq_sharedTemporalOp (LA LB : Qubit → QMat) :
    clockOpA (B := B) LA * clockOpB (B := B) LB = sharedTemporalOp (B := B) LA LB := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [Matrix.mul_apply, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    orderProj, Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [clockOpA_apply, clockOpB_apply]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single m₁.1]
        · by_cases hm : m₁ = m₂
          · subst hm; simp
          · simp [hm]
        · intro c _ hc
          by_cases hm : m₁ = m₂
          · subst hm; simp [Ne.symm hc]
          · simp [hm]
        · intro h; exact (h (Finset.mem_univ m₁.1)).elim
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ m₁)).elim
    · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ b₁)).elim
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro m _; simp [ha]
  · intro h; exact (h (Finset.mem_univ a₂)).elim

omit [Nonempty B] in
theorem clockOpA_pow (LA : Qubit → QMat) (m : ℕ) :
    (clockOpA (B := B) LA) ^ m = clockOpA (B := B) (fun c => (LA c) ^ m) := by
  induction m with
  | zero =>
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp only [pow_zero, Matrix.one_apply, clockOpA_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
      simp [ha, hb, hm]
  | succ k ih =>
    rw [pow_succ, ih]
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp only [Matrix.mul_apply, clockOpA_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [clockOpA_apply]
    have hS : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        ((LA m₁.1 ^ k) a₁ a * if b₁ = b then (1 : ℂ) else 0) * (if m₁ = m then (1 : ℂ) else 0) *
          ((LA m.1 a a₂ * if b = b₂ then (1 : ℂ) else 0) * if m = m₂ then (1 : ℂ) else 0) =
        ((∑ a : Qubit, (LA m₁.1 ^ k) a₁ a * LA m₁.1 a a₂) *
          if b₁ = b₂ then (1 : ℂ) else 0) * if m₁ = m₂ then (1 : ℂ) else 0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single m₁]
        · by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;> simp [hb, hm]
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ m₁)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ b₁)).elim
    rw [hS, pow_succ, Matrix.mul_apply]

omit [Nonempty B] in
theorem clockOpB_pow (LB : Qubit → QMat) (n : ℕ) :
    (clockOpB (B := B) LB) ^ n = clockOpB (B := B) (fun c => (LB c) ^ n) := by
  induction n with
  | zero =>
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp only [pow_zero, Matrix.one_apply, clockOpB_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
      simp [ha, hb, hm]
  | succ k ih =>
    rw [pow_succ, ih]
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp only [Matrix.mul_apply, clockOpB_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [clockOpB_apply]
    have hS : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        (((if a₁ = a then (1 : ℂ) else 0) * (LB m₁.1 ^ k) b₁ b) * if m₁ = m then (1 : ℂ) else 0) *
          (((if a = a₂ then (1 : ℂ) else 0) * LB m.1 b b₂) * if m = m₂ then (1 : ℂ) else 0) =
        ((if a₁ = a₂ then (1 : ℂ) else 0) *
          ∑ b : Qubit, (LB m₁.1 ^ k) b₁ b * LB m₁.1 b b₂) * if m₁ = m₂ then (1 : ℂ) else 0 := by
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single m₁]
        · by_cases ha : a₁ = a₂ <;> by_cases hm : m₁ = m₂ <;> simp [ha, hm]
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ m₁)).elim
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro m _; simp [Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ a₁)).elim
    rw [hS, pow_succ, Matrix.mul_apply]

theorem pow_mem_G (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) (m : ℕ) :
    W ^ m ∈ ctx.G := by
  induction m with
  | zero => simpa only [pow_zero] using ctx.hG_one
  | succ k ih => simpa only [pow_succ] using ctx.hG_mul _ ih _ hW

/-- Physical-order matter marginal `R_c := ∑_{j : Label B, j.1 = c} (W (ω ⊗ X) Wᴴ)_{(·, j), (·, j)}`
for `c : Qubit`. -/
def orderMatterMarginal (ctx : QuantumContext B) (W : Gate B) (X : BusMat B) (c : Qubit) :
    Matter :=
  fun p q => ∑ j : Label B,
    if j.1 = c then (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (p, j) (q, j) else 0

/-- `R_0 + R_1 = partialTraceRight (W (ω ⊗ X) Wᴴ) = 0`, so `R_1 = -R_0` on every `W ∈ ctx.G`
and strict-kernel probe `X`. -/
theorem orderMatterMarginal_sum_zero (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderMatterMarginal ctx W X 0 + orderMatterMarginal ctx W X 1 = 0 := by
  have hAnnM := (ctx.hAnn W hW X hX).1
  ext p q
  simp only [Matrix.add_apply, orderMatterMarginal, Matrix.zero_apply]
  rw [← Finset.sum_add_distrib]
  have hEq : ∑ j : Label B,
      ((if j.1 = 0 then (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (p, j) (q, j) else 0) +
       (if j.1 = 1 then (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (p, j) (q, j) else 0)) =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) p q := by
    simp only [partialTraceRight]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : j.1 = 0
    · simp [h0]
    · have h1 : j.1 = 1 := by
        ext; have := j.1.isLt; have h0v : j.1.val ≠ 0 := fun hv => h0 (Fin.ext hv); omega
      simp [h1]
  rw [hEq, hAnnM, Matrix.zero_apply]

theorem orderMatterMarginal_one_eq_neg_zero (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderMatterMarginal ctx W X 1 = -orderMatterMarginal ctx W X 0 :=
  eq_neg_of_add_eq_zero_right (orderMatterMarginal_sum_zero ctx hW hX)

/-- `Tr(R_c) = 0` unconditionally from population annihilation `(ctx.hAnn W hW X hX).2`. -/
theorem orderMatterMarginal_trace_zero (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (c : Qubit) :
    (orderMatterMarginal ctx W X c).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, orderMatterMarginal]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.1 = c
  · simp only [hj, ↓reduceIte]
    have hPop := (ctx.hAnn W hW X hX).2 j
    rwa [compressedEffect_trace_eq_diag_sum] at hPop
  · simp [hj]

private theorem partialTraceRight_clockOpA_conj (ctx : QuantumContext B) (LA : Qubit → QMat)
    (W : Gate B) (X : BusMat B) :
    partialTraceRight ((clockOpA (B := B) LA * W) * (ctx.ω.matrix ⊗ₖ X) *
      (clockOpA (B := B) LA * W)ᴴ) =
      (LA 0 ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 * (LA 0 ⊗ₖ (1 : QMat))ᴴ +
      (LA 1 ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 1 * (LA 1 ⊗ₖ (1 : QMat))ᴴ := by
  let Z : Gate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc : (clockOpA (B := B) LA * W) * (ctx.ω.matrix ⊗ₖ X) *
      (clockOpA (B := B) LA * W)ᴴ = clockOpA (B := B) LA * Z * (clockOpA (B := B) LA)ᴴ := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight, Matrix.add_apply]
  have hTerm : ∀ j : Label B,
      (clockOpA (B := B) LA * Z * (clockOpA (B := B) LA)ᴴ) ((a₁, b₁), j) ((a₂, b₂), j) =
      ∑ a' : Qubit, ∑ a'' : Qubit,
        LA j.1 a₁ a' * Z ((a', b₁), j) ((a'', b₂), j) * star (LA j.1 a₂ a'') := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [clockOpA_apply]
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b₂]
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp only [clockOpA_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single j]
          · simp [mul_assoc]
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
        · intro h; exact (h (Finset.mem_univ b₁)).elim
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro b _ hb; apply Finset.sum_eq_zero; intro a'' _
      apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ b₂)).elim
  have hRHS : ∀ c : Qubit,
      ((LA c ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X c * (LA c ⊗ₖ (1 : QMat))ᴴ)
        (a₁, b₁) (a₂, b₂) =
      ∑ j : Label B, if j.1 = c then
        ∑ a' : Qubit, ∑ a'' : Qubit,
          LA c a₁ a' * Z ((a', b₁), j) ((a'', b₂), j) * star (LA c a₂ a'') else 0 := by
    intro c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp only [orderMatterMarginal]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one]
      have hIn : ∀ a'' : Qubit,
          (∑ x : Path, (LA c a₁ x.1 * if b₁ = x.2 then (1 : ℂ) else 0) *
            (∑ j : Label B, if j.1 = c then (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (x, j) ((a'', b₂), j) else 0)) =
          ∑ a' : Qubit, LA c a₁ a' *
            (∑ j : Label B, if j.1 = c then Z ((a', b₁), j) ((a'', b₂), j) else 0) := by
        intro a''
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp [Z]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact (h (Finset.mem_univ b₁)).elim
      simp_rw [hIn]
      simp only [Finset.sum_mul, Finset.mul_sum]
      trans (∑ a'' : Qubit, ∑ a' : Qubit, ∑ j : Label B,
        if j.1 = c then LA c a₁ a' * Z ((a', b₁), j) ((a'', b₂), j) * star (LA c a₂ a'') else 0)
      · refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun a' _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 = c
        · simp only [hj, ↓reduceIte, mul_assoc]
        · simp [hj]
      · trans (∑ a'' : Qubit, ∑ j : Label B, ∑ a' : Qubit,
          if j.1 = c then LA c a₁ a' * Z ((a', b₁), j) ((a'', b₂), j) * star (LA c a₂ a'') else 0)
        · refine Finset.sum_congr rfl fun a'' _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 = c
          · simp only [hj, ↓reduceIte]; exact Finset.sum_comm
          · simp [hj]
    · intro b _ hb; apply Finset.sum_eq_zero; intro a'' _; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ b₂)).elim
  simp_rw [hTerm, hRHS]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : j.1 = 0
  · simp [h0]
  · have h1 : j.1 = 1 := by
      ext; have := j.1.isLt; have h0v : j.1.val ≠ 0 := fun hv => h0 (Fin.ext hv); omega
    simp [h1]

private theorem partialTraceRight_clockOpB_conj (ctx : QuantumContext B) (LB : Qubit → QMat)
    (W : Gate B) (X : BusMat B) :
    partialTraceRight ((clockOpB (B := B) LB * W) * (ctx.ω.matrix ⊗ₖ X) *
      (clockOpB (B := B) LB * W)ᴴ) =
      ((1 : QMat) ⊗ₖ LB 0) * orderMatterMarginal ctx W X 0 * ((1 : QMat) ⊗ₖ LB 0)ᴴ +
      ((1 : QMat) ⊗ₖ LB 1) * orderMatterMarginal ctx W X 1 * ((1 : QMat) ⊗ₖ LB 1)ᴴ := by
  let Z : Gate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hAssoc : (clockOpB (B := B) LB * W) * (ctx.ω.matrix ⊗ₖ X) *
      (clockOpB (B := B) LB * W)ᴴ = clockOpB (B := B) LB * Z * (clockOpB (B := B) LB)ᴴ := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight, Matrix.add_apply]
  have hTerm : ∀ j : Label B,
      (clockOpB (B := B) LB * Z * (clockOpB (B := B) LB)ᴴ) ((a₁, b₁), j) ((a₂, b₂), j) =
      ∑ b' : Qubit, ∑ b'' : Qubit,
        LB j.1 b₁ b' * Z ((a₁, b'), j) ((a₂, b''), j) * star (LB j.1 b₂ b'') := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [clockOpB_apply]
    rw [Finset.sum_eq_single a₂]
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b'' _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul, mul_one]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        simp only [clockOpB_apply]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [mul_assoc]
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · intro a _ ha; apply Finset.sum_eq_zero; intro b' _
          apply Finset.sum_eq_zero; intro m _; simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ a₁)).elim
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro a _ ha; apply Finset.sum_eq_zero; intro b'' _
      apply Finset.sum_eq_zero; intro m _; simp [Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ a₂)).elim
  have hRHS : ∀ c : Qubit,
      (((1 : QMat) ⊗ₖ LB c) * orderMatterMarginal ctx W X c * ((1 : QMat) ⊗ₖ LB c)ᴴ)
        (a₁, b₁) (a₂, b₂) =
      ∑ j : Label B, if j.1 = c then
        ∑ b' : Qubit, ∑ b'' : Qubit,
          LB c b₁ b' * Z ((a₁, b'), j) ((a₂, b''), j) * star (LB c b₂ b'') else 0 := by
    intro c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp only [orderMatterMarginal]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte, one_mul]
      have hIn : ∀ b'' : Qubit,
          (∑ x : Path, ((if a₁ = x.1 then (1 : ℂ) else 0) * LB c b₁ x.2) *
            (∑ j : Label B, if j.1 = c then (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (x, j) ((a₂, b''), j) else 0)) =
          ∑ b' : Qubit, LB c b₁ b' *
            (∑ j : Label B, if j.1 = c then Z ((a₁, b'), j) ((a₂, b''), j) else 0) := by
        intro b''
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun b' _ => by simp [Z]
        · intro a _ ha; apply Finset.sum_eq_zero; intro b' _; simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ a₁)).elim
      simp_rw [hIn]
      simp only [Finset.sum_mul, Finset.mul_sum]
      trans (∑ b'' : Qubit, ∑ b' : Qubit, ∑ j : Label B,
        if j.1 = c then LB c b₁ b' * Z ((a₁, b'), j) ((a₂, b''), j) * star (LB c b₂ b'') else 0)
      · refine Finset.sum_congr rfl fun b'' _ => Finset.sum_congr rfl fun b' _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 = c
        · simp only [hj, ↓reduceIte, mul_assoc]
        · simp [hj]
      · trans (∑ b'' : Qubit, ∑ j : Label B, ∑ b' : Qubit,
          if j.1 = c then LB c b₁ b' * Z ((a₁, b'), j) ((a₂, b''), j) * star (LB c b₂ b'') else 0)
        · refine Finset.sum_congr rfl fun b'' _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 = c
          · simp only [hj, ↓reduceIte]; exact Finset.sum_comm
          · simp [hj]
    · intro a _ ha; apply Finset.sum_eq_zero; intro b'' _; simp [Ne.symm ha]
    · intro h; exact (h (Finset.mem_univ a₂)).elim
  simp_rw [hTerm, hRHS]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : j.1 = 0
  · simp [h0]
  · have h1 : j.1 = 1 := by
      ext; have := j.1.isLt; have h0v : j.1.val ≠ 0 := fun hv => h0 (Fin.ext hv); omega
    simp [h1]

private theorem pow_unitary {U : QMat} (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (m : ℕ) :
    (U ^ m)ᴴ * (U ^ m) = 1 ∧ (U ^ m) * (U ^ m)ᴴ = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · calc
        (U ^ (k + 1))ᴴ * U ^ (k + 1) = Uᴴ * ((U ^ k)ᴴ * U ^ k) * U := by
          rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.mul_one, hU.1]
    · calc
        U ^ (k + 1) * (U ^ (k + 1))ᴴ = U ^ k * (U * Uᴴ) * (U ^ k)ᴴ := by
          rw [pow_succ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU.2, Matrix.mul_one, ih.2]

/-- **Separate Site-A Clock Power Commutant Law:**
For EVERY `m : ℕ`, `D_A ∈ ctx.G` forces `R_0` to commute with `(((LA 1)^m)ᴴ * (LA 0)^m) ⊗ₖ 1`! -/
theorem orderMatterMarginal_commute_clockA_pow (ctx : QuantumContext B)
    (hDA : clockOpA (B := B) ctx.LA ∈ ctx.G)
    {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (m : ℕ) :
    Commute (orderMatterMarginal ctx W X 0)
      ((((ctx.LA 1) ^ m)ᴴ * (ctx.LA 0) ^ m) ⊗ₖ (1 : QMat)) := by
  have hMem : (clockOpA (B := B) ctx.LA) ^ m * W ∈ ctx.G :=
    ctx.hG_mul _ (pow_mem_G ctx hDA m) _ hW
  have hAnnM := (ctx.hAnn _ hMem X hX).1
  rw [clockOpA_pow, partialTraceRight_clockOpA_conj,
    orderMatterMarginal_one_eq_neg_zero ctx hW hX] at hAnnM
  have hEq : ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 *
      ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))ᴴ =
      ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 *
      ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ := by
    have hNeg : ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat)) * (-orderMatterMarginal ctx W X 0) *
        ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ =
        -(((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 *
        ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ) := by simp
    rw [hNeg] at hAnnM
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hAnnM)
  have hKUnit : ∀ c : Qubit,
      ((ctx.LA c ^ m) ⊗ₖ (1 : QMat))ᴴ * ((ctx.LA c ^ m) ⊗ₖ (1 : QMat)) = 1 := by
    intro c
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      (pow_unitary (ctx.hLA_unit c) m).1, Matrix.mul_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hMul := congrArg (fun M => ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ * M *
      ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))) hEq
  dsimp only at hMul
  have hLHS : ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ *
      (((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 *
        ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))ᴴ) * ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) =
      (((ctx.LA 1 ^ m)ᴴ * ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 := by
    calc
      _ = (((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ * ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))) *
            orderMatterMarginal ctx W X 0 *
            (((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))ᴴ * ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))) := by
            simp only [Matrix.mul_assoc]
      _ = (((ctx.LA 1 ^ m)ᴴ * ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 := by
            rw [hKUnit 0, Matrix.mul_one, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hRHS : ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ *
      (((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat)) * orderMatterMarginal ctx W X 0 *
        ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ) * ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) =
      orderMatterMarginal ctx W X 0 * (((ctx.LA 1 ^ m)ᴴ * ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) := by
    calc
      _ = (((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ * ((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))) *
            orderMatterMarginal ctx W X 0 *
            (((ctx.LA 1 ^ m) ⊗ₖ (1 : QMat))ᴴ * ((ctx.LA 0 ^ m) ⊗ₖ (1 : QMat))) := by
            simp only [Matrix.mul_assoc]
      _ = orderMatterMarginal ctx W X 0 * (((ctx.LA 1 ^ m)ᴴ * ctx.LA 0 ^ m) ⊗ₖ (1 : QMat)) := by
            rw [hKUnit 1, Matrix.one_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hLHS, hRHS] at hMul
  exact hMul.symm

/-- **Separate Site-B Clock Power Commutant Law:** symmetric statement for `D_B ∈ ctx.G`. -/
theorem orderMatterMarginal_commute_clockB_pow (ctx : QuantumContext B)
    (hDB : clockOpB (B := B) ctx.LB ∈ ctx.G)
    {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (n : ℕ) :
    Commute (orderMatterMarginal ctx W X 0)
      ((1 : QMat) ⊗ₖ (((ctx.LB 1) ^ n)ᴴ * (ctx.LB 0) ^ n)) := by
  have hMem : (clockOpB (B := B) ctx.LB) ^ n * W ∈ ctx.G :=
    ctx.hG_mul _ (pow_mem_G ctx hDB n) _ hW
  have hAnnM := (ctx.hAnn _ hMem X hX).1
  rw [clockOpB_pow, partialTraceRight_clockOpB_conj,
    orderMatterMarginal_one_eq_neg_zero ctx hW hX] at hAnnM
  have hEq : ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n)) * orderMatterMarginal ctx W X 0 *
      ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))ᴴ =
      ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n)) * orderMatterMarginal ctx W X 0 *
      ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ := by
    have hNeg : ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n)) * (-orderMatterMarginal ctx W X 0) *
        ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ =
        -(((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n)) * orderMatterMarginal ctx W X 0 *
        ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ) := by simp
    rw [hNeg] at hAnnM
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hAnnM)
  have hKUnit : ∀ c : Qubit,
      ((1 : QMat) ⊗ₖ (ctx.LB c ^ n))ᴴ * ((1 : QMat) ⊗ₖ (ctx.LB c ^ n)) = 1 := by
    intro c
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      (pow_unitary (ctx.hLB_unit c) n).1, Matrix.mul_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hMul := congrArg (fun M => ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ * M *
      ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))) hEq
  dsimp only at hMul
  have hLHS : ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ *
      (((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n)) * orderMatterMarginal ctx W X 0 *
        ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))ᴴ) * ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n)) =
      ((1 : QMat) ⊗ₖ ((ctx.LB 1 ^ n)ᴴ * ctx.LB 0 ^ n)) * orderMatterMarginal ctx W X 0 := by
    calc
      _ = (((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ * ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))) *
            orderMatterMarginal ctx W X 0 *
            (((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))ᴴ * ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))) := by
            simp only [Matrix.mul_assoc]
      _ = ((1 : QMat) ⊗ₖ ((ctx.LB 1 ^ n)ᴴ * ctx.LB 0 ^ n)) * orderMatterMarginal ctx W X 0 := by
            rw [hKUnit 0, Matrix.mul_one, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hRHS : ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ *
      (((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n)) * orderMatterMarginal ctx W X 0 *
        ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ) * ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n)) =
      orderMatterMarginal ctx W X 0 * ((1 : QMat) ⊗ₖ ((ctx.LB 1 ^ n)ᴴ * ctx.LB 0 ^ n)) := by
    calc
      _ = (((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ * ((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))) *
            orderMatterMarginal ctx W X 0 *
            (((1 : QMat) ⊗ₖ (ctx.LB 1 ^ n))ᴴ * ((1 : QMat) ⊗ₖ (ctx.LB 0 ^ n))) := by
            simp only [Matrix.mul_assoc]
      _ = orderMatterMarginal ctx W X 0 * ((1 : QMat) ⊗ₖ ((ctx.LB 1 ^ n)ᴴ * ctx.LB 0 ^ n)) := by
            rw [hKUnit 1, Matrix.one_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hLHS, hRHS] at hMul
  exact hMul.symm

/-- Powers of the relative clock `((LA 1)ᴴ * LA 0)^m ⊗ 1` and `1 ⊗ ((LB 1)ᴴ * LB 0)^n` also commute
with `R_0` for EVERY `m, n : ℕ`. -/
theorem orderMatterMarginal_commute_relClockA_pow (ctx : QuantumContext B)
    (hDA : clockOpA (B := B) ctx.LA ∈ ctx.G)
    {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (m : ℕ) :
    Commute (orderMatterMarginal ctx W X 0)
      ((((ctx.LA 1)ᴴ * ctx.LA 0) ^ m) ⊗ₖ (1 : QMat)) := by
  have h1 := orderMatterMarginal_commute_clockA_pow ctx hDA hW hX 1
  simp only [pow_one] at h1
  have hPow : ((((ctx.LA 1)ᴴ * ctx.LA 0) ^ m) ⊗ₖ (1 : QMat)) =
      ((((ctx.LA 1)ᴴ * ctx.LA 0) ⊗ₖ (1 : QMat)) ^ m) := by
    induction m with
    | zero =>
      simp only [pow_zero]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hPow]
  exact h1.pow_right m

theorem orderMatterMarginal_commute_relClockB_pow (ctx : QuantumContext B)
    (hDB : clockOpB (B := B) ctx.LB ∈ ctx.G)
    {W : Gate B} (hW : W ∈ ctx.G)
    {X : BusMat B} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (n : ℕ) :
    Commute (orderMatterMarginal ctx W X 0)
      ((1 : QMat) ⊗ₖ (((ctx.LB 1)ᴴ * ctx.LB 0) ^ n)) := by
  have h1 := orderMatterMarginal_commute_clockB_pow ctx hDB hW hX 1
  simp only [pow_one] at h1
  have hPow : ((1 : QMat) ⊗ₖ (((ctx.LB 1)ᴴ * ctx.LB 0) ^ n)) =
      (((1 : QMat) ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0)) ^ n) := by
    induction n with
    | zero =>
      simp only [pow_zero]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hPow]
  exact h1.pow_right n

/-- **2 × 2 Unitary Adjugate Fuglede Identity:**
For any `2 × 2` unitary `R`, `Rᴴ` is an explicit linear combination `α • 1 + β • R`. -/
theorem unitary_twoByTwo_conjTranspose_linear_in_self (R : QMat)
    (hU : Rᴴ * R = 1 ∧ R * Rᴴ = 1) :
    ∃ α β : ℂ, Rᴴ = α • (1 : QMat) + β • R := by
  let detR : ℂ := R 0 0 * R 1 1 - R 0 1 * R 1 0
  let trR : ℂ := R 0 0 + R 1 1
  have hCayley : (trR • (1 : QMat) - R) * R = detR • (1 : QMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trR, detR, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two] <;> ring
  have hDetNe : detR ≠ 0 := by
    intro h0
    have hZ : (trR • (1 : QMat) - R) * R = 0 := by rw [hCayley, h0, zero_smul]
    have hMul := congrArg (fun M => M * Rᴴ) hZ
    dsimp only at hMul
    rw [Matrix.mul_assoc, hU.2, Matrix.mul_one, Matrix.zero_mul] at hMul
    have hRtr : R = trR • (1 : QMat) := (sub_eq_zero.mp hMul).symm
    have h00 : R 0 0 = trR := by simpa using congrFun (congrFun hRtr 0) 0
    have h11 : R 1 1 = trR := by simpa using congrFun (congrFun hRtr 1) 1
    have h01 : R 0 1 = 0 := by simpa using congrFun (congrFun hRtr 0) 1
    have h10 : R 1 0 = 0 := by simpa using congrFun (congrFun hRtr 1) 0
    have hTr0 : trR = 0 := by
      have : detR = trR * trR := by simp [detR, h00, h11, h01, h10]
      rw [this] at h0
      exact mul_self_eq_zero.mp h0
    have hR0 : R = 0 := by rw [hRtr, hTr0, zero_smul]
    have h10' := congrFun (congrFun hU.1 0) 0
    rw [hR0, Matrix.mul_zero] at h10'
    simp at h10'
  have hAdj : detR • Rᴴ = trR • (1 : QMat) - R := by
    have hM := congrArg (fun M => M * Rᴴ) hCayley
    dsimp only at hM
    rw [Matrix.mul_assoc, hU.2, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at hM
    exact hM.symm
  refine ⟨detR⁻¹ * trR, -detR⁻¹, ?_⟩
  have hScale := congrArg (fun M => detR⁻¹ • M) hAdj
  dsimp only at hScale
  rw [smul_smul, inv_mul_cancel₀ hDetNe, one_smul] at hScale
  rw [hScale]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Any non-scalar `2 × 2` matrix `R` admits a fixed unitary `U` and non-scalar Hermitian linear
combination `c₁ • R + c₂ • Rᴴ` such that `Uᴴ * (c₁ • R + c₂ • Rᴴ) * U = diag(e₀, e₁)` with `e₀ ≠ e₁`. -/
theorem unitary_twoByTwo_nonScalar_hermitian_basis (R : QMat)
    (hNotScalar : ∀ μ : ℂ, R ≠ μ • (1 : QMat)) :
    ∃ (U : QMat) (e : Qubit → ℝ) (c₁ c₂ : ℂ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ e 0 ≠ e 1 ∧
      Uᴴ * (c₁ • R + c₂ • Rᴴ) * U = Matrix.diagonal (fun a => (e a : ℂ)) := by
  let A : QMat := ((2 : ℂ)⁻¹) • (R + Rᴴ)
  let C : QMat := (-(Complex.I / 2)) • (R - Rᴴ)
  have hAH : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hCH : C.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [C, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hDecomp : R = A + Complex.I • C := by
    ext i j
    simp only [A, C, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  have hNonScalarChoice : (∀ μ : ℂ, A ≠ μ • (1 : QMat)) ∨ (∀ μ : ℂ, C ≠ μ • (1 : QMat)) := by
    by_contra hBoth
    push_neg at hBoth
    obtain ⟨⟨μ₁, hAeq⟩, ⟨μ₂, hCeq⟩⟩ := hBoth
    apply hNotScalar (μ₁ + Complex.I * μ₂)
    rw [hDecomp, hAeq, hCeq, smul_smul, ← add_smul]
  have hFromHerm : ∀ (M : QMat) (hMH : M.IsHermitian) (hMNS : ∀ μ : ℂ, M ≠ μ • (1 : QMat)),
      ∃ (U : QMat) (e : Qubit → ℝ), (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ e 0 ≠ e 1 ∧
        Uᴴ * M * U = Matrix.diagonal (fun a => (e a : ℂ)) := by
    intro M hMH hMNS
    let U : QMat := hMH.eigenvectorUnitary
    let e : Qubit → ℝ := hMH.eigenvalues
    have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
    have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMH.eigenvectorUnitary
    have hSpec : M = U * Matrix.diagonal (fun a => (e a : ℂ)) * Uᴴ := by
      simpa only [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hMH.spectral_theorem
    have hDiag : Uᴴ * M * U = Matrix.diagonal (fun a => (e a : ℂ)) := by
      calc
        Uᴴ * M * U = Uᴴ * (U * Matrix.diagonal (fun a => (e a : ℂ)) * Uᴴ) * U := by
          conv_lhs => rw [hSpec]
        _ = (Uᴴ * U) * Matrix.diagonal (fun a => (e a : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a => (e a : ℂ)) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    have hNe : e 0 ≠ e 1 := by
      intro hEq
      apply hMNS (e 0 : ℂ)
      have hD : Matrix.diagonal (fun a : Qubit => (e a : ℂ)) = (e 0 : ℂ) • (1 : QMat) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [hEq]
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
    exact ⟨U, e, ⟨hUl, hUr⟩, hNe, hDiag⟩
  rcases hNonScalarChoice with hANS | hCNS
  · obtain ⟨U, e, hU', hNe, hD⟩ := hFromHerm A hAH hANS
    refine ⟨U, e, (2 : ℂ)⁻¹, (2 : ℂ)⁻¹, hU', hNe, ?_⟩
    simpa [A, smul_add] using hD
  · obtain ⟨U, e, hU', hNe, hD⟩ := hFromHerm C hCH hCNS
    refine ⟨U, e, -(Complex.I / 2), Complex.I / 2, hU', hNe, ?_⟩
    have hCeq : C = (-(Complex.I / 2)) • R + (Complex.I / 2) • Rᴴ := by
      simp only [C, smul_sub, sub_eq_add_neg, neg_smul, neg_neg]
    rwa [← hCeq]

/-- **Unconditional Product-Diagonal Commutant Confinement Theorem (Codex `D_A^m D_B^n` Law):**
From separate `D_A, D_B ∈ ctx.G` and `ctx.hTO_not_prop` ALONE (over every finite nonempty bus `B`,
with ZERO `ω`-invertibility assumptions), there exist fixed clock-determined unitaries `UA, UB`
such that for EVERY `W ∈ ctx.G` and EVERY strict-kernel probe `X ∈ InQuantumShadowKernel`,
the physical-order matter marginal `R_0 = orderMatterMarginal ctx W X 0` lies in the 3-dimensional
trace-zero product-diagonal algebra:
`R_0 = (UA ⊗ₖ UB) * Matrix.diagonal d * (UA ⊗ₖ UB)ᴴ` with `∑ p, d p = 0`! -/
theorem orderMatterMarginal_product_diagonal_confinement (ctx : QuantumContext B)
    (hDA : clockOpA (B := B) ctx.LA ∈ ctx.G)
    (hDB : clockOpB (B := B) ctx.LB ∈ ctx.G) :
    ∃ UA UB : QMat, (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      ∀ (W : Gate B), W ∈ ctx.G →
      ∀ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        ∃ d : Path → ℂ, (∑ p : Path, d p = 0) ∧
          orderMatterMarginal ctx W X 0 =
            (UA ⊗ₖ UB) * Matrix.diagonal d * (UA ⊗ₖ UB)ᴴ := by
  let RA : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  let RB : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hRAU : RAᴴ * RA = 1 ∧ RA * RAᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · calc
        RAᴴ * RA = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
          simp only [RA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
    · calc
        RA * RAᴴ = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
          simp only [RA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
  have hRBU : RBᴴ * RB = 1 ∧ RB * RBᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · calc
        RBᴴ * RB = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
          simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
    · calc
        RB * RBᴴ = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by
          simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hRANS : ∀ μ : ℂ, RA ≠ μ • (1 : QMat) := by
    intro μ hEq
    apply ctx.hTO_not_prop.1 μ
    have hM := congrArg (fun M => ctx.LA 1 * M) hEq
    simpa [RA, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.mul_smul, Matrix.mul_one] using hM
  have hRBNS : ∀ μ : ℂ, RB ≠ μ • (1 : QMat) := by
    intro μ hEq
    apply ctx.hTO_not_prop.2 μ
    have hM := congrArg (fun M => ctx.LB 1 * M) hEq
    simpa [RB, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.mul_smul, Matrix.mul_one] using hM
  obtain ⟨αA, βA, hRAadj⟩ := unitary_twoByTwo_conjTranspose_linear_in_self RA hRAU
  obtain ⟨αB, βB, hRBadj⟩ := unitary_twoByTwo_conjTranspose_linear_in_self RB hRBU
  obtain ⟨UA, eA, cA1, cA2, hUA, heANe, hDiagA⟩ :=
    unitary_twoByTwo_nonScalar_hermitian_basis RA hRANS
  obtain ⟨UB, eB, cB1, cB2, hUB, heBNe, hDiagB⟩ :=
    unitary_twoByTwo_nonScalar_hermitian_basis RB hRBNS
  refine ⟨UA, UB, hUA, hUB, ?_⟩
  intro W hW X hX
  let R₀ : Matter := orderMatterMarginal ctx W X 0
  have hCommRA : Commute R₀ (RA ⊗ₖ (1 : QMat)) := by
    simpa only [RA, pow_one] using orderMatterMarginal_commute_clockA_pow ctx hDA hW hX 1
  have hCommRB : Commute R₀ ((1 : QMat) ⊗ₖ RB) := by
    simpa only [RB, pow_one] using orderMatterMarginal_commute_clockB_pow ctx hDB hW hX 1
  have hOnePath : ((1 : QMat) ⊗ₖ (1 : QMat)) = (1 : Matter) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hCommMA : Commute R₀ ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) := by
    have hLin : (cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat) =
        (cA2 * αA) • (1 : Matter) + (cA1 + cA2 * βA) • (RA ⊗ₖ (1 : QMat)) := by
      rw [hRAadj]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.mk.injEq, smul_eq_mul]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb] <;> ring
    rw [hLin]
    exact (Commute.smul_right (Commute.one_right R₀) _).add_right (hCommRA.smul_right _)
  have hCommMB : Commute R₀ ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) := by
    have hLin : (1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ) =
        (cB2 * αB) • (1 : Matter) + (cB1 + cB2 * βB) • ((1 : QMat) ⊗ₖ RB) := by
      rw [hRBadj]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.mk.injEq, smul_eq_mul]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb] <;> ring
    rw [hLin]
    exact (Commute.smul_right (Commute.one_right R₀) _).add_right (hCommRB.smul_right _)
  let U : Matter := UA ⊗ₖ UB
  have hUr : U * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2, hOnePath]
  let R' : Matter := Uᴴ * R₀ * U
  have hCommDA : Commute R' (Matrix.diagonal (fun a => (eA a : ℂ)) ⊗ₖ (1 : QMat)) := by
    have hConj : Uᴴ * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * U =
        Matrix.diagonal (fun a => (eA a : ℂ)) ⊗ₖ (1 : QMat) := by
      simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUB.1, hDiagA]
    rw [Commute, SemiconjBy, ← hConj]
    calc
      R' * (Uᴴ * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * U)
        = Uᴴ * R₀ * (U * Uᴴ) * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * U := by
          simp only [R', Matrix.mul_assoc]
      _ = Uᴴ * (R₀ * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat))) * U := by
          rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * R₀) * U := by rw [hCommMA.eq]
      _ = Uᴴ * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * (U * Uᴴ) * R₀ * U := by
          rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * ((cA1 • RA + cA2 • RAᴴ) ⊗ₖ (1 : QMat)) * U) * R' := by
          simp only [R', Matrix.mul_assoc]
  have hCommDB : Commute R' ((1 : QMat) ⊗ₖ Matrix.diagonal (fun b => (eB b : ℂ))) := by
    have hConj : Uᴴ * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * U =
        (1 : QMat) ⊗ₖ Matrix.diagonal (fun b => (eB b : ℂ)) := by
      simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUA.1, hDiagB]
    rw [Commute, SemiconjBy, ← hConj]
    calc
      R' * (Uᴴ * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * U)
        = Uᴴ * R₀ * (U * Uᴴ) * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * U := by
          simp only [R', Matrix.mul_assoc]
      _ = Uᴴ * (R₀ * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ))) * U := by
          rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * R₀) * U := by rw [hCommMB.eq]
      _ = Uᴴ * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * (U * Uᴴ) * R₀ * U := by
          rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * ((1 : QMat) ⊗ₖ (cB1 • RB + cB2 • RBᴴ)) * U) * R' := by
          simp only [R', Matrix.mul_assoc]
  have hDiagR' : R' = Matrix.diagonal (fun p : Path => R' p p) := by
    have hDA_eq : Matrix.diagonal (fun a => (eA a : ℂ)) ⊗ₖ (1 : QMat) =
        Matrix.diagonal (fun p : Path => (eA p.1 : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    have hDB_eq : (1 : QMat) ⊗ₖ Matrix.diagonal (fun b => (eB b : ℂ)) =
        Matrix.diagonal (fun p : Path => (eB p.2 : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [hDA_eq] at hCommDA
    rw [hDB_eq] at hCommDB
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hb : b₁ = b₂
      · subst hb; simp
      · simp only [true_and, hb, ↓reduceIte]
        have hE := congrFun (congrFun hCommDB.eq (a₁, b₁)) (a₁, b₂)
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
        have hSub : ((eB b₂ : ℂ) - (eB b₁ : ℂ)) * R' (a₁, b₁) (a₁, b₂) = 0 := by
          linear_combination hE
        have hDiff : (eB b₂ : ℂ) - (eB b₁ : ℂ) ≠ 0 := by
          intro h0
          have hRe : eB b₂ = eB b₁ := by
            exact_mod_cast sub_eq_zero.mp h0
          fin_cases b₁ <;> fin_cases b₂
          · exact hb rfl
          · exact heBNe hRe.symm
          · exact heBNe hRe
          · exact hb rfl
        exact (mul_eq_zero.mp hSub).resolve_left hDiff
    · simp only [ha, false_and, ↓reduceIte]
      have hE := congrFun (congrFun hCommDA.eq (a₁, b₁)) (a₂, b₂)
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
      have hSub : ((eA a₂ : ℂ) - (eA a₁ : ℂ)) * R' (a₁, b₁) (a₂, b₂) = 0 := by
        linear_combination hE
      have hDiff : (eA a₂ : ℂ) - (eA a₁ : ℂ) ≠ 0 := by
        intro h0
        have hRe : eA a₂ = eA a₁ := by
          exact_mod_cast sub_eq_zero.mp h0
        fin_cases a₁ <;> fin_cases a₂
        · exact ha rfl
        · exact heANe hRe.symm
        · exact heANe hRe
        · exact ha rfl
      exact (mul_eq_zero.mp hSub).resolve_left hDiff
  refine ⟨fun p => R' p p, ?_, ?_⟩
  · have hTr : (Matrix.diagonal (fun p : Path => R' p p)).trace = R₀.trace := by
      rw [← hDiagR']
      simp only [R']
      rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]
    rw [Matrix.trace_diagonal] at hTr
    rw [hTr]
    exact orderMatterMarginal_trace_zero ctx hW hX 0
  · calc
      R₀ = (U * Uᴴ) * R₀ * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * R' * Uᴴ := by simp only [R', Matrix.mul_assoc]
      _ = (UA ⊗ₖ UB) * Matrix.diagonal (fun p : Path => R' p p) * (UA ⊗ₖ UB)ᴴ := by
        conv_lhs => rw [hDiagR']

omit [Nonempty B] in
/-- **Pre-`T` Separate-Clock Crossed Source Law (`D_A^m D_B^n`):**
For ANY product preparation `ω_A ⊗ ω_B`, ANY exponents `m, n : ℕ`, and ANY mediator matrix unit
`Matrix.single i j 1`, conjugating by `D_A^m * D_B^n` applies independent exponents `m` on A and
`n` on B with the SAME exponent on both ends of each factor:
`((LA i.1)^m * ω_A * ((LA j.1)^m)ᴴ) ⊗ ((LB i.1)^n * ω_B * ((LB j.1)^n)ᴴ) ⊗ E_{ij}`! -/
theorem separate_clock_powers_crossed_source (LA LB : Qubit → QMat) (ωA ωB : QMat)
    (i j : Label B) (m n : ℕ) :
    ((clockOpA (B := B) LA) ^ m * (clockOpB (B := B) LB) ^ n) *
      ((ωA ⊗ₖ ωB) ⊗ₖ Matrix.single i j (1 : ℂ)) *
      ((clockOpA (B := B) LA) ^ m * (clockOpB (B := B) LB) ^ n)ᴴ =
    (((LA i.1 ^ m) * ωA * (LA j.1 ^ m)ᴴ) ⊗ₖ ((LB i.1 ^ n) * ωB * (LB j.1 ^ n)ᴴ)) ⊗ₖ
      Matrix.single i j (1 : ℂ) := by
  rw [clockOpA_pow, clockOpB_pow, clockOpA_mul_clockOpB_eq_sharedTemporalOp]
  let W : Gate B := sharedTemporalOp (B := B) (fun c => LA c ^ m) (fun c => LB c ^ n)
  have hOrdL : ∀ c : Qubit, orderProj (B := B) c * Matrix.single i j (1 : ℂ) =
      if i.1 = c then Matrix.single i j (1 : ℂ) else 0 := by
    intro c
    by_cases hic : i.1 = c
    · simp only [hic, ↓reduceIte]
      ext r s
      simp only [orderProj, Matrix.diagonal_mul, Matrix.single_apply]
      by_cases hri : i = r <;> by_cases hsj : j = s
      · subst hri; subst hsj; simp [hic]
      · simp [hri, hsj]
      · simp [hri, hsj]
      · simp [hri, hsj]
    · simp only [hic, ↓reduceIte]
      ext r s
      simp only [orderProj, Matrix.diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
      by_cases hri : i = r <;> by_cases hsj : j = s
      · subst hri; subst hsj; simp [hic]
      · simp [hri, hsj]
      · simp [hri, hsj]
      · simp [hri, hsj]
  have hOrdR : ∀ d : Qubit, Matrix.single i j (1 : ℂ) * (orderProj (B := B) d)ᴴ =
      if j.1 = d then Matrix.single i j (1 : ℂ) else 0 := by
    intro d
    have hSelf : (orderProj (B := B) d)ᴴ = orderProj (B := B) d := by
      ext r s
      simp only [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrs : s = r
      · subst hrs; by_cases h : s.1 = d <;> simp [h]
      · simp [hrs, Ne.symm hrs]
    rw [hSelf]
    by_cases hjd : j.1 = d
    · simp only [hjd, ↓reduceIte]
      ext r s
      simp only [orderProj, Matrix.mul_diagonal, Matrix.single_apply]
      by_cases hri : i = r <;> by_cases hsj : j = s
      · subst hri; subst hsj; simp [hjd]
      · simp [hri, hsj]
      · simp [hri, hsj]
      · simp [hri, hsj]
    · simp only [hjd, ↓reduceIte]
      ext r s
      simp only [orderProj, Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply]
      by_cases hri : i = r <;> by_cases hsj : j = s
      · subst hri; subst hsj; simp [hjd]
      · simp [hri, hsj]
      · simp [hri, hsj]
      · simp [hri, hsj]
  have hLeft : W * ((ωA ⊗ₖ ωB) ⊗ₖ Matrix.single i j (1 : ℂ)) =
      (((LA i.1 ^ m) * ωA) ⊗ₖ ((LB i.1 ^ n) * ωB)) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    simp only [W, sharedTemporalOp, Finset.sum_mul]
    rw [Finset.sum_eq_single i.1]
    · rw [← Matrix.mul_kronecker_mul, hOrdL, if_pos rfl, ← Matrix.mul_kronecker_mul]
    · intro c _ hc
      rw [← Matrix.mul_kronecker_mul, hOrdL, if_neg (Ne.symm hc), Matrix.kronecker_zero]
    · intro h; exact (h (Finset.mem_univ i.1)).elim
  change W * ((ωA ⊗ₖ ωB) ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ = _
  rw [hLeft]
  simp only [W, sharedTemporalOp, Matrix.conjTranspose_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single j.1]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hOrdR, if_pos rfl,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  · intro d _ hd
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hOrdR, if_neg (Ne.symm hd),
      Matrix.kronecker_zero]
  · intro h; exact (h (Finset.mem_univ j.1)).elim

/-- **Sector-Supported Weighted Comparison Insertion (on `supp(ω)`):**
For any input label `i` in sign sector `f i = s` and any output label `k` of physical order `k.1`,
the reached comparison identity inserts `(1/2)(1 + sgn(k.1) * s • K)` at the source on `supp(ω)`
(ZERO `ω`-invertibility required)! -/
theorem reached_comparison_sector_order_insertion (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (k i : Label B) (hi : f i = s) :
    matterBlock ctx.T k i * ctx.ω.matrix =
      matterBlock ctx.T k i *
        (((1 / 2 : ℂ) • ((1 : Matter) +
          ((if k.1 = 0 then (1 : ℂ) else -1) * s) • K)) * ctx.ω.matrix) := by
  have hBlk := ctx_reached_comparison_terminal_block ctx K f hCompare k i
  rw [hi] at hBlk
  let cSign : ℂ := if k.1 = 0 then (1 : ℂ) else -1
  have hcSq : cSign * cSign = 1 := by
    dsimp only [cSign]
    by_cases h0 : k.1 = 0 <;> simp [h0]
  have hStep : matterBlock ctx.T k i * ctx.ω.matrix =
      (cSign * s) • (matterBlock ctx.T k i * (K * ctx.ω.matrix)) := by
    have hM := congrArg (fun M => cSign • M) hBlk
    simpa only [cSign, smul_smul, hcSq, one_smul] using hM
  have hRHS : matterBlock ctx.T k i *
      (((1 / 2 : ℂ) • ((1 : Matter) + (cSign * s) • K)) * ctx.ω.matrix) =
      (1 / 2 : ℂ) • (matterBlock ctx.T k i * ctx.ω.matrix +
        (cSign * s) • (matterBlock ctx.T k i * (K * ctx.ω.matrix))) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul]
  rw [hRHS, ← hStep]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-! ## Section 3: Unified All-Bus & Literal Model-Level Master Returns (Discharging Module #125) -/

/-- **All-Bus Separate-Clock Boundary Shifted-PPT Master Return (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Combines Section 1 (Dual Cone Boundary Equivalence `X_{λ, t_*} ↔ closedBudgetCone`) with Module #125
(`quantum_strict_b2_r1_all_bus_not_gie_of_positive_cone_budget`) to discharge
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across EVERY finite
nonempty bus `B`, BOTH `1C` and BOTH `1B` orientations, with ZERO `ω`-invertibility assumptions! -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_sepClock_boundary_ppt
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
    (hBoundary :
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
            ∀ lam : {i : Label (Fin rest) // f i = s} → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
              (terminalPT ctx (sectorBoundaryInput H f s lam 1
                  (boundaryParam (posBudgetSet ctx S H f s) lam)) +
                ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
              (terminalPT ctx (sectorBoundaryInput H f s lam (-1)
                  (boundaryParam (negBudgetSet ctx S H f s) lam)) +
                ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_all_bus_not_gie_of_positive_cone_budget
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk ρ hOut ?_
  dsimp only
  intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs v hv
  let S : Set (Gate (Fin rest)) :=
    {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
      W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
  have hTmemS : ctx.T ∈ S := Or.inr (Or.inr (Or.inl rfl))
  have hSec := hBoundary f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  exact diag_budget_of_sector_boundary_shifted_pt ctx S hTmemS H hH hd hn hk f s
    hSec.1 (fun hne lam hlam hSum => (hSec.2 hne lam hlam hSum).1)
    (fun hne lam hlam hSum => (hSec.2 hne lam hlam hSum).2) v hv

/-- **Unified Model-Level Separate-Clock Boundary Shifted-PPT Master Return
(`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Directly discharges Module #125 (`quantum_strict_b2_r1_model_not_gie_of_positive_cone_budget`)
using the dual cone boundary shifted-PPT family `X_{λ, t_*(λ, σ)}` across EVERY finite nonempty
bus `B`, BOTH `1C` and BOTH `1B` orientations, with ZERO `ω`-invertibility assumptions! -/
theorem quantum_strict_b2_r1_model_not_gie_of_sepClock_boundary_ppt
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
                ∀ lam : {i : Label (Fin rest) // f i = s} → ℝ,
                  (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
                  (terminalPT ctx (sectorBoundaryInput H f s lam 1
                      (boundaryParam (posBudgetSet ctx S H f s) lam)) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
                  (terminalPT ctx (sectorBoundaryInput H f s lam (-1)
                      (boundaryParam (negBudgetSet ctx S H f s) lam)) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hBoundary⟩ :=
    hStrict rest hrest e ctx wordLetters temporalLetters
      hOrder hω hWordMem hTempMem hWordEq hTempEq hT
  exact quantum_strict_b2_r1_all_bus_not_gie_of_sepClock_boundary_ppt
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm hBoundary

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1SepClockBoundary
