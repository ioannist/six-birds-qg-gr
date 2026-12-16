import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinitePartition

/-!
# Cell-1 (`II_C1_SCALAR_K_ONE_SIGN_H`) Structural Anatomy, `LocalLetter` Order-Split Laws,
and Machine-Checked Exact `ℚ(i)` Countermodel Refuting All `⟨T, D⟩`-Only Cell-1 Closures

**Wave:** `WAVE-20261203A-II-CELL1-SCALAR-K-ONESIGN-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.II` | **Route:** `ROUTE-II-REACHED-ORDER-SCHUR`
**Frozen Partition:** `II_SPECTRAL_SECTOR_3CELL_V1` (`HeadlineShadowGQuantumB2NativeR2IIFinitePartition.lean`)

Strictly additive thin child module importing ONLY frozen
`HeadlineShadowGQuantumB2NativeR2IIFinitePartition.lean` with ZERO edits to any frozen file
and ZERO extra axioms (`propext`, `Classical.choice`, `Quot.sound` only).

## Mathematical Summary (Arbitrary Finite Nonempty `B` + Exact `Fin 2` Countermodel)

1. **Section 1 — Arbitrary-`|B|` Cell-1 Spectral-Sector Anatomy (`ii_cell1_forced_structure`):**
   For EVERY `(ctx : QuantumContext B, d : StrictIIContextData ctx)` in
   `IICell_C1_SCALAR_K_ONE_SIGN_H ctx d`:
   - `d.H` is supported exclusively in a unique sign sector `σ₀ ∈ {1, -1}` (`∀ i j, d.H i j ≠ 0 → d.f i = σ₀ ∧ d.f j = σ₀`).
   - With `q_match : Qubit` uniquely determined by `physicalSign q_match = ε * σ₀`, BOTH
     `A_match := {r | r.1 = q_match ∧ d.f r = σ₀}` AND `B_match := {r | r.1 = q_match ∧ d.f r = -σ₀}`
     are strictly nonempty (forcing `∃ b₁ b₂ : B, b₁ ≠ b₂`, i.e., `|B| ≥ 2`).
   - Every `r₁ ∈ B_match` and `r₀ ≠ r₁` satisfies `Matrix.single r₁ r₀ 1 ∈ InQuantumShadowKernel`,
     giving `∀ W ∈ ctx.G, Φ_W(E_{r₁, r₀}) = 0 ∧ ∀ i, D_i(W)_{r₀, r₁} = 0`.

2. **Section 2 — Universal Local-Letter Order-Split Annihilation & Sitewise Clock-Arm Commutant:**
   - **`localLiftA_order_split_annihilation_of_product_omega` (and `localLiftB` dual):**
     For ANY finite nonempty `B`, ANY product preparation `ω = ρA ⊗ₖ ρB` (`ρA ⪰ 0`, `ρB ⪰ 0`,
     `Tr ρA = Tr ρB = 1`), ANY `siteA` letter `localLiftA U ∈ ctx.G` (resp. `localLiftB V ∈ ctx.G`),
     and ANY `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, combines `ctx.hAnn L_A` and
     `ctx.hAnn (D * L_A)` with `ctx.hTO_not_same_ray_B` (`LB 0 ρB LB 0ᴴ ≠ LB 1 ρB LB 1ᴴ`) to prove
     order-resolved vanishing `orderSliceA U ρA X 0 = 0 ∧ orderSliceA U ρA X 1 = 0` (and dual)!
   - **`ctx_sitewise_clock_arms_commutant`:** whenever `DA = sharedTemporalOp ctx.LA (fun _ => 1) ∈ ctx.G`
     and `DB = sharedTemporalOp (fun _ => 1) ctx.LB ∈ ctx.G`, proves that for EVERY `W ∈ ctx.G` and
     `X ∈ Ker_T`, `[relativeClockA ctx ⊗ₖ 1, orderResolvedReadoutII ctx W X 0] = 0` and
     `[1 ⊗ₖ relativeClockB ctx, orderResolvedReadoutII ctx W X 0] = 0`.

3. **Section 3 — Machine-Checked Exact `ℚ(i)` Countermodel (`MIRACLE_ENTANGLED_I_PHASE_T`):**
   Constructs an explicit `miracleCtx : QuantumContext (Fin 2)` and `miracleData : StrictIIContextData miracleCtx`
   with `G = {1, miracleT, miracleD, miracleT * miracleD}` (`miracleTᴴ = miracleT`, `miracleT² = 1`,
   `miracleT * miracleD = miracleD * miracleT`) and proves:
   - `IICell_C1_SCALAR_K_ONE_SIGN_H miracleCtx miracleData` holds literally,
   - On `z₀ = Pi.single (0, 0) 1` (`ρ_bus = |0⟩⟨0|`), `terminalMatter miracleCtx (z₀ z₀ᴴ) = |ψ_out⟩⟨ψ_out|`
     with `|ψ_out⟩ = (-1/5, -2i/5, +2i/5, +4/5)`,
   - **`¬ (Classification.partialTranspose (terminalMatter miracleCtx (z₀ z₀ᴴ))).PosSemidef`** (`¬ IsPPT`),
   - **`¬ (reachedOrderSchurForm miracleCtx miracleData.Ktilde miracleData.hKh 1 z₀).PosSemidef`**
     (literal `η = 11/1000` Schur form fails!),
   - **`(1 / 100 : ℝ) + 1 / 1000 < negativity (Classification.partialTranspose (terminalMatter miracleCtx (z₀ z₀ᴴ)))`**
     (proved via `8 / 25 ≤ negativity` from exact negative PT eigenvector `w = (4, 5i, 5i, 4)`!).
   - **`ii_cell1_no_td_only_close`:** formally refutes EVERY `⟨T, D⟩`-only closure statement on
     `II_C1_SCALAR_K_ONE_SIGN_H`, proving a literal Row-1 Information Obstruction (`FS13`) on the
     `QuantumContext`-only interface!
   - **`ii_cell1_miracle_killed_by_DA`:** proves that extending `miracleCtx.G` by the sitewise
     clock arm `DA = sharedTemporalOp miracleCtx.LA (fun _ => 1)` immediately yields `False`
     (via `D_{(1,1)}(miracleT * DA)_{(0,1), (0,0)} = -96/425 ≠ 0` on `E_{(0,0),(0,1)} ∈ Ker_T`),
     certifying that `LocalLetter` / sitewise clock-arm structure resolves the `⟨T, D⟩` obstruction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell1Obstruction

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose
open HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

/-! ### Private Algebraic Helpers (Hoisted to Top Level) -/

private lemma qubit_eq_zero_or_one_c1 (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma physicalSign_zero_c1 : physicalSign 0 = 1 := by
  simp [physicalSign]

private lemma physicalSign_one_c1 : physicalSign 1 = -1 := by
  simp [physicalSign]

private lemma exists_qubit_physicalSign_eq (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∃ q : Qubit, physicalSign q = s := by
  rcases hs with rfl | rfl
  · exact ⟨0, physicalSign_zero_c1⟩
  · exact ⟨1, physicalSign_one_c1⟩

private lemma kronecker_eq_implies_zero_of_ne_trace_one
    (A0 A1 B0 B1 : QMat)
    (hTr0 : B0.trace = 1) (hTr1 : B1.trace = 1) (hNe : B0 ≠ B1)
    (hEq : A0 ⊗ₖ B0 = A1 ⊗ₖ B1) :
    A0 = 0 ∧ A1 = 0 := by
  have hAeq : A0 = A1 := by
    ext a1 a2
    have hSum : ∑ b : Qubit, (A0 ⊗ₖ B0) (a1, b) (a2, b) =
        ∑ b : Qubit, (A1 ⊗ₖ B1) (a1, b) (a2, b) :=
      Finset.sum_congr rfl fun b _ => congrFun (congrFun hEq (a1, b)) (a2, b)
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum] at hSum
    have hT0 : (∑ b : Qubit, B0 b b) = 1 := hTr0
    have hT1 : (∑ b : Qubit, B1 b b) = 1 := hTr1
    rw [hT0, hT1, mul_one, mul_one] at hSum
    exact hSum
  subst hAeq
  have hDiff : A0 ⊗ₖ (B0 - B1) = 0 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hE := congrFun (congrFun hEq (a1, b1)) (a2, b2)
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.zero_apply] at hE ⊢
    rw [mul_sub, hE, sub_self]
  have hBne : B0 - B1 ≠ 0 := sub_ne_zero.mpr hNe
  have hA0 : A0 = 0 := by
    by_contra hAne
    obtain ⟨a1, a2, ha⟩ : ∃ a1 a2 : Qubit, A0 a1 a2 ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hAne (by ext x y; exact hall x y)
    apply hBne
    ext b1 b2
    have hE := congrFun (congrFun hDiff (a1, b1)) (a2, b2)
    simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at hE
    exact (mul_eq_zero.mp hE).resolve_left ha
  exact ⟨hA0, hA0⟩

/-- Spectral Rayleigh-quotient lower bound on negativity: for ANY Hermitian trace-1 matrix `A`
and ANY nonzero vector `w`, `-(star w ⬝ᵥ (A *ᵥ w)).re / ∑ i, normSq (w i) ≤ negativity A`. -/
theorem neg_rayleigh_le_negativity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.IsHermitian) (hTr : A.trace = 1)
    (w : ι → ℂ) (hw : ∑ i : ι, Complex.normSq (w i) ≠ 0) :
    -(star w ⬝ᵥ (A *ᵥ w)).re / (∑ i : ι, Complex.normSq (w i)) ≤ negativity A := by
  rw [negativity_eq_sum_negative A hA hTr]
  let U : CMatrix ι ι := hA.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hSpec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  let c : ι → ℂ := Uᴴ *ᵥ w
  have hcNorm : ∑ i : ι, Complex.normSq (c i) = ∑ i : ι, Complex.normSq (w i) := by
    have hDot : star c ⬝ᵥ c = star w ⬝ᵥ w := by
      calc star (Uᴴ *ᵥ w) ⬝ᵥ (Uᴴ *ᵥ w)
          = star w ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ w)) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => by ring
        _ = star w ⬝ᵥ ((U * Uᴴ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ w := by
            have hUr : U * Uᴴ = 1 := by
              simpa only [U, Matrix.star_eq_conjTranspose] using
                Unitary.coe_mul_star_self hA.eigenvectorUnitary
            rw [hUr, Matrix.one_mulVec]
    have hL : (star c ⬝ᵥ c).re = ∑ i : ι, Complex.normSq (c i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hR : (star w ⬝ᵥ w).re = ∑ i : ι, Complex.normSq (w i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [← hL, ← hR, hDot]
  have hQuad : (star w ⬝ᵥ (A *ᵥ w)).re = ∑ i : ι, hA.eigenvalues i * Complex.normSq (c i) := by
    have hAdjDot (z : ι → ℂ) : star w ⬝ᵥ (U *ᵥ z) = star (Uᴴ *ᵥ w) ⬝ᵥ z := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hEq : star w ⬝ᵥ (A *ᵥ w) =
        star c ⬝ᵥ (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ c) := by
      conv_lhs => rw [hSpec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
    rw [hEq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star (c i) * ((hA.eigenvalues i : ℂ) * c i) =
        ((hA.eigenvalues i * Complex.normSq (c i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      have hcs : c i * star (c i) = (Complex.normSq (c i) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [← hcs]; ring
    rw [h1, Complex.ofReal_re]
  have hNormPos : 0 < ∑ i : ι, Complex.normSq (w i) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) hw.symm
  rw [div_le_iff₀ hNormPos]
  have hNeg : -(star w ⬝ᵥ (A *ᵥ w)).re =
      ∑ i : ι, (-hA.eigenvalues i) * Complex.normSq (c i) := by
    rw [hQuad, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hNeg, ← hcNorm]
  calc ∑ i : ι, (-hA.eigenvalues i) * Complex.normSq (c i)
      ≤ ∑ i : ι, max 0 (-hA.eigenvalues i) * Complex.normSq (c i) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (le_max_right 0 _) (Complex.normSq_nonneg _)
    _ ≤ ∑ i : ι, (∑ j : ι, max 0 (-hA.eigenvalues j)) * Complex.normSq (c i) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (-hA.eigenvalues j))
              (Finset.mem_univ i))
            (Complex.normSq_nonneg _)
    _ = (∑ j : ι, max 0 (-hA.eigenvalues j)) * ∑ i : ι, Complex.normSq (c i) := by
        rw [← Finset.mul_sum]

/-! ## Section 1: Arbitrary-`|B|` Cell-1 Spectral-Sector Anatomy -/

section Cell1Anatomy

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Arbitrary-`|B|` Cell-1 Spectral-Sector Anatomy (`ii_cell1_forced_structure`):**
Every admitted `(ctx, d)` in `IICell_C1_SCALAR_K_ONE_SIGN_H ctx d` has:
1. a unique scalar sign `ε ∈ {1, -1}` (`d.Ktilde * ω = ε • ω`) and unique active sector sign
   `σ₀ ∈ {1, -1}` (`∀ i j, d.H i j ≠ 0 → d.f i = σ₀ ∧ d.f j = σ₀`),
2. a unique matched output order `q_match : Qubit` with `physicalSign q_match = ε * σ₀`,
3. strictly nonempty `A_match := {r | r.1 = q_match ∧ d.f r = σ₀}` AND strictly nonempty
   `B_match := {r | r.1 = q_match ∧ d.f r = -σ₀}` (forcing `∃ b₁ b₂ : B, b₁ ≠ b₂`, i.e., `|B| ≥ 2`),
4. for EVERY `r₁` with `r₁.1 = q_match ∧ d.f r₁ = -σ₀` and EVERY `r₀ ≠ r₁`,
   `Matrix.single r₁ r₀ 1 ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, hence
   `∀ W ∈ ctx.G, partialTraceRight (W * (ω ⊗ₖ E_{r₁,r₀}) * Wᴴ) = 0 ∧ ∀ i, compressedEffect ω W i r₀ r₁ = 0`. -/
theorem ii_cell1_forced_structure
    (ctx : QuantumContext B) (d : StrictIIContextData ctx)
    (hC1 : IICell_C1_SCALAR_K_ONE_SIGN_H ctx d) :
    ∃ (ε σ₀ : ℂ) (q_match : Qubit),
      (ε = 1 ∨ ε = -1) ∧
      (σ₀ = 1 ∨ σ₀ = -1) ∧
      d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix ∧
      physicalSign q_match = ε * σ₀ ∧
      (∀ i j : Label B, d.H i j ≠ 0 → d.f i = σ₀ ∧ d.f j = σ₀) ∧
      (∃ rA : Label B, rA.1 = q_match ∧ d.f rA = σ₀) ∧
      (∃ rB : Label B, rB.1 = q_match ∧ d.f rB = -σ₀) ∧
      (∃ b₁ b₂ : B, b₁ ≠ b₂) ∧
      (∀ r₁ r₀ : Label B, r₁.1 = q_match → d.f r₁ = -σ₀ → r₀ ≠ r₁ →
        InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single r₁ r₀ (1 : ℂ)) ∧
        ∀ W ∈ ctx.G,
          partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single r₁ r₀ (1 : ℂ)) * Wᴴ) = 0 ∧
          ∀ i : Label B, compressedEffect ctx.ω.matrix W i r₀ r₁ = 0) := by
  obtain ⟨⟨ε, hε, hKsc⟩, hNotTwo⟩ := hC1
  have hDecouple : ∀ i j : Label B, d.f i ≠ d.f j → d.H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx d.H d.hH d.hk d.f d.hf
      d.Ktilde d.hKh d.hKsq d.hComm d.hCompare
  -- Single active sign `σ₀`
  have hOneSector : sectorH d.H d.f 1 = 0 ∨ sectorH d.H d.f (-1) = 0 := by
    by_contra hBoth; push_neg at hBoth; exact hNotTwo hBoth
  obtain ⟨σ₀, hσ₀, hHsupp⟩ :
      ∃ σ₀ : ℂ, (σ₀ = 1 ∨ σ₀ = -1) ∧ ∀ i j : Label B, d.H i j ≠ 0 → d.f i = σ₀ ∧ d.f j = σ₀ := by
    rcases hOneSector with h0 | h0
    · refine ⟨-1, Or.inr rfl, fun i j hij => ?_⟩
      have hfi : d.f i = -1 := by
        rcases d.hf i with hi | hi
        · exfalso
          have hj : d.f j = 1 := by
            by_contra hne; exact hij (hDecouple i j (by rw [hi]; exact Ne.symm hne))
          have hE := congrFun (congrFun h0 ⟨i, hi⟩) ⟨j, hj⟩
          exact hij hE
        · exact hi
      have hfj : d.f j = -1 := by
        by_contra hne; exact hij (hDecouple i j (by rw [hfi]; exact Ne.symm hne))
      exact ⟨hfi, hfj⟩
    · refine ⟨1, Or.inl rfl, fun i j hij => ?_⟩
      have hfi : d.f i = 1 := by
        rcases d.hf i with hi | hi
        · exact hi
        · exfalso
          have hj : d.f j = -1 := by
            by_contra hne; exact hij (hDecouple i j (by rw [hi]; exact Ne.symm hne))
          have hE := congrFun (congrFun h0 ⟨i, hi⟩) ⟨j, hj⟩
          exact hij hE
      have hfj : d.f j = 1 := by
        by_contra hne; exact hij (hDecouple i j (by rw [hfi]; exact Ne.symm hne))
      exact ⟨hfi, hfj⟩
  have hProdSign : ε * σ₀ = 1 ∨ ε * σ₀ = -1 := by
    rcases hε with rfl | rfl <;> rcases hσ₀ with rfl | rfl <;> norm_num
  obtain ⟨q_match, hq_match⟩ := exists_qubit_physicalSign_eq (ε * σ₀) hProdSign
  -- By frozen Module #198, same-sign cross-order coarrival exists!
  obtain ⟨r_co, i_co, j_co, hi0, hj1, hfij, hDr_i, hDr_j, _, _⟩ :=
    ctx_exists_sameSign_crossOrder_coarrival_of_scalarK_II ctx d.H d.hH d.hd d.hn d.hk
      d.f d.hf d.hOppBus d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hKsc
  --Wait: i_co and j_co have f i_co = f j_co = s_co, with i_co.1 = 0, j_co.1 = 1!
  -- Either s_co = σ₀ or s_co = -σ₀; by hOppBus, flipping the order qubit flips f!
  -- Specifically, for ANY b ∈ B, {f (0, b), f (1, b)} = {σ₀, -σ₀}.
  -- Since i_co = (0, i_co.2) and j_co = (1, j_co.2) have f i_co = f j_co:
  have hbNe : i_co.2 ≠ j_co.2 := by
    intro hEq
    have h1 : d.f (0, i_co.2) = d.f i_co := by
      rcases i_co with ⟨qi, bi⟩; simp only at hi0 hEq ⊢; subst hi0; rfl
    have h2 : d.f (1, i_co.2) = d.f j_co := by
      rcases j_co with ⟨qj, bj⟩; simp only at hj1 hEq ⊢; subst hj1; rw [hEq]
    have hOpp := d.hOppBus i_co.2
    rw [h1, h2, hfij] at hOpp
    rcases d.hf j_co with hj | hj <;> rw [hj] at hOpp <;> norm_num at hOpp
  -- Build rA and rB directly from (q_match, i_co.2) and (q_match, j_co.2)!
  have hfPairOpp : d.f (q_match, i_co.2) = -d.f (q_match, j_co.2) := by
    have h1 : d.f (0, i_co.2) = d.f i_co := by
      rcases i_co with ⟨qi, bi⟩; simp only at hi0 ⊢; subst hi0; rfl
    have h2 : d.f (1, j_co.2) = d.f j_co := by
      rcases j_co with ⟨qj, bj⟩; simp only at hj1 ⊢; subst hj1; rfl
    rcases qubit_eq_zero_or_one_c1 q_match with rfl | rfl
    · rw [h1, hfij, ← h2, d.hOppBus j_co.2, neg_neg]
    · have h0j := d.hOppBus i_co.2
      rw [h1, hfij, ← h2] at h0j
      have h1i : d.f (1, i_co.2) = -d.f (1, j_co.2) := by
        have := congrArg Neg.neg h0j
        simpa using this.symm
      exact h1i
  have hAB : (∃ rA : Label B, rA.1 = q_match ∧ d.f rA = σ₀) ∧
      (∃ rB : Label B, rB.1 = q_match ∧ d.f rB = -σ₀) := by
    rcases d.hf (q_match, i_co.2) with hfi | hfi <;> rcases hσ₀ with rfl | rfl
    · exact ⟨⟨(q_match, i_co.2), rfl, hfi⟩,
        ⟨(q_match, j_co.2), rfl, by
          have := congrArg Neg.neg hfPairOpp; rw [hfi] at this; simpa using this.symm⟩⟩
    · exact ⟨⟨(q_match, j_co.2), rfl, by
          have := congrArg Neg.neg hfPairOpp; rw [hfi] at this; simpa using this.symm⟩,
        ⟨(q_match, i_co.2), rfl, by rw [hfi]; norm_num⟩⟩
    · exact ⟨⟨(q_match, j_co.2), rfl, by
          have := congrArg Neg.neg hfPairOpp; rw [hfi] at this; simpa using this.symm⟩,
        ⟨(q_match, i_co.2), rfl, hfi⟩⟩
    · exact ⟨⟨(q_match, i_co.2), rfl, hfi⟩,
        ⟨(q_match, j_co.2), rfl, by
          have := congrArg Neg.neg hfPairOpp; rw [hfi] at this; simpa using this.symm⟩⟩
  refine ⟨ε, σ₀, q_match, hε, hσ₀, hKsc, hq_match, hHsupp, hAB.1, hAB.2, ⟨i_co.2, j_co.2, hbNe⟩, ?_⟩
  intro r₁ r₀ _ hfr₁ hne
  have hHr01 : d.H r₀ r₁ = 0 := by
    by_contra hNz
    have h1 := (hHsupp r₀ r₁ hNz).2
    rw [hfr₁] at h1
    rcases hσ₀ with rfl | rfl <;> norm_num at h1
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single r₁ r₀ (1 : ℂ)) := by
    rw [d.hk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h1 : r₁ = i ∧ r₀ = i
      · exact (hne (h1.2.trans h1.1.symm)).elim
      · simp [h1]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single r₀]
      · rw [Finset.sum_eq_single r₁]
        · simp [hHr01]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ r₁)).elim
      · intro k _ hk
        exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
  refine ⟨hKer, fun W hW => ?_⟩
  have hAnn := ctx.hAnn W hW _ hKer
  refine ⟨hAnn.1, fun i => ?_⟩
  have hTr := hAnn.2 i
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply] at hTr
  rw [Finset.sum_eq_single r₀] at hTr
  · rw [Finset.sum_eq_single r₁] at hTr
    · simpa using hTr
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ r₁)).elim
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

end Cell1Anatomy

/-! ## Section 2: Universal Local-Letter Order-Split Annihilation & Sitewise Clock-Arm Commutant -/

section LocalLetterOrderSplit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Order-`c` partial-trace slice of a `siteA` unitary `U` acting on `ρA ⊗ₖ X`. -/
def orderSliceA (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρA : QMat)
    (X : BusMat B) (c : Qubit) : QMat :=
  ∑ b : B, Matrix.of fun a1 a2 =>
    (U * (ρA ⊗ₖ X) * Uᴴ) (a1, (c, b)) (a2, (c, b))

/-- Order-`c` partial-trace slice of a `siteB` unitary `V` acting on `ρB ⊗ₖ X`. -/
def orderSliceB (V : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρB : QMat)
    (X : BusMat B) (c : Qubit) : QMat :=
  ∑ b : B, Matrix.of fun b1 b2 =>
    (V * (ρB ⊗ₖ X) * Vᴴ) (b1, (c, b)) (b2, (c, b))

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_localLiftA_eq_sum_orderSliceA
    (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρA ρB : QMat) (X : BusMat B) :
    partialTraceRight (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ X) * (localLiftA U)ᴴ) =
      (orderSliceA U ρA X 0 + orderSliceA U ρA X 1) ⊗ₖ ρB := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.add_apply, orderSliceA,
    Matrix.sum_apply, Matrix.of_apply, add_mul, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hSlice (c : Qubit) :
      (∑ b : B, (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ X) * (localLiftA U)ᴴ) ((a1, b1), (c, b)) ((a2, b2), (c, b))) =
      ∑ b : B, (U * (ρA ⊗ₖ X) * Uᴴ) (a1, (c, b)) (a2, (c, b)) * ρB b1 b2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b2]
    · simp only [localLiftA_apply, ite_true, one_mul]
      have hIn (xa : Qubit) (xm : Label B) :
          (∑ y : Whole (Label B),
            localLiftA U ((a1, b1), (c, b)) y * ((ρA y.1.1 xa * ρB y.1.2 b2) * X y.2 xm)) =
          (∑ ya : Qubit, ∑ ym : Label B, U (a1, (c, b)) (ya, ym) * (ρA ya xa * X ym xm)) * ρB b1 b2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single b1]
        · simp only [localLiftA_apply, ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro yb _ hyb
          exact Finset.sum_eq_zero fun ya _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftA_apply, Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xm _ => ?_
      rw [hIn xa xm, Fintype.sum_prod_type]; ring
    · intro xb _ hxb
      exact Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftA_apply, Ne.symm hxb]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  rw [hSlice 0, hSlice 1]

omit [Nonempty B] in
private lemma partialTraceRight_D_mul_localLiftA_eq
    (LA LB : Qubit → QMat)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρA ρB : QMat) (X : BusMat B) :
    partialTraceRight
      ((sharedTemporalOp LA LB * localLiftA U) * ((ρA ⊗ₖ ρB) ⊗ₖ X) *
        (sharedTemporalOp LA LB * localLiftA U)ᴴ) =
      (LA 0 * orderSliceA U ρA X 0 * (LA 0)ᴴ) ⊗ₖ (LB 0 * ρB * (LB 0)ᴴ) +
      (LA 1 * orderSliceA U ρA X 1 * (LA 1)ᴴ) ⊗ₖ (LB 1 * ρB * (LB 1)ᴴ) := by
  have hD : sharedTemporalOp (B := B) LA LB =
      busControlledLocal (fun r => LA r.1) (fun r => LB r.1) := by
    ext ⟨p1, r1⟩ ⟨p2, r2⟩
    simp only [sharedTemporalOp, busControlledLocal_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
    rw [Fin.sum_univ_two]
    by_cases hr : r1 = r2
    · subst hr
      rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0]
    · simp [hr]
  have hAssoc :
      (sharedTemporalOp LA LB * localLiftA U) * ((ρA ⊗ₖ ρB) ⊗ₖ X) *
        (sharedTemporalOp LA LB * localLiftA U)ᴴ =
      busControlledLocal (fun r => LA r.1) (fun r => LB r.1) *
        (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ X) * (localLiftA U)ᴴ) *
        (busControlledLocal (fun r => LA r.1) (fun r => LB r.1))ᴴ := by
    rw [hD, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hAssoc, partialTraceRight_busControlledLocal_conj]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hBlock (c : Qubit) (b : B) :
      matterBlock (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ X) * (localLiftA U)ᴴ) (c, b) (c, b) =
      (Matrix.of fun a1 a2 => (U * (ρA ⊗ₖ X) * Uᴴ) (a1, (c, b)) (a2, (c, b))) ⊗ₖ ρB := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b2]
    · simp only [localLiftA_apply, ite_true, one_mul]
      have hIn (xa : Qubit) (xm : Label B) :
          (∑ y : Whole (Label B),
            localLiftA U ((a1, b1), (c, b)) y * ((ρA y.1.1 xa * ρB y.1.2 b2) * X y.2 xm)) =
          (∑ ya : Qubit, ∑ ym : Label B, U (a1, (c, b)) (ya, ym) * (ρA ya xa * X ym xm)) * ρB b1 b2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single b1]
        · simp only [localLiftA_apply, ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro yb _ hyb
          exact Finset.sum_eq_zero fun ya _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftA_apply, Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xm _ => ?_
      rw [hIn xa xm, Fintype.sum_prod_type]; ring
    · intro xb _ hxb
      exact Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftA_apply, Ne.symm hxb]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  have hSide (c : Qubit) :
      (∑ b : B, (LA c ⊗ₖ LB c) *
        matterBlock (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ X) * (localLiftA U)ᴴ) (c, b) (c, b) *
        (LA c ⊗ₖ LB c)ᴴ) =
      (LA c * orderSliceA U ρA X c * (LA c)ᴴ) ⊗ₖ (LB c * ρB * (LB c)ᴴ) := by
    simp_rw [hBlock c, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    unfold orderSliceA
    rw [Matrix.mul_sum, Matrix.sum_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hSide 0, hSide 1]

/-- Product-state Site-B clock-arm non-invariance directly from `ctx.hTO_not_same_ray_B`:
if `ω = ρA ⊗ₖ ρB` (`ρA ⪰ 0`, `ρB ⪰ 0`, `Tr ρB = 1`), then `LB 0 * ρB * (LB 0)ᴴ ≠ LB 1 * ρB * (LB 1)ᴴ`. -/
theorem product_omega_LB_conj_ne (ctx : QuantumContext B)
    (ρA ρB : QMat) (_hρA : ρA.PosSemidef) (_hρB : ρB.PosSemidef)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB) :
    ctx.LB 0 * ρB * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * ρB * (ctx.LB 1)ᴴ := by
  intro hEq
  let RB : QMat := relativeClockB ctx
  have hCommB : RB * ρB = ρB * RB := by
    calc RB * ρB = (ctx.LB 1)ᴴ * (ctx.LB 0 * ρB * (ctx.LB 0)ᴴ) * ctx.LB 0 := by
            calc ((ctx.LB 1)ᴴ * ctx.LB 0) * ρB
                = (ctx.LB 1)ᴴ * ctx.LB 0 * ρB * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
                    rw [(ctx.hLB_unit 0).1, Matrix.mul_one]
              _ = (ctx.LB 1)ᴴ * (ctx.LB 0 * ρB * (ctx.LB 0)ᴴ) * ctx.LB 0 := by
                    simp only [Matrix.mul_assoc]
      _ = (ctx.LB 1)ᴴ * (ctx.LB 1 * ρB * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [hEq]
      _ = ρB * RB := by
            calc (ctx.LB 1)ᴴ * (ctx.LB 1 * ρB * (ctx.LB 1)ᴴ) * ctx.LB 0
                = ((ctx.LB 1)ᴴ * ctx.LB 1) * ρB * ((ctx.LB 1)ᴴ * ctx.LB 0) := by
                    simp only [Matrix.mul_assoc]
              _ = ρB * RB := by rw [(ctx.hLB_unit 1).1, Matrix.one_mul]; rfl
  have hCommFull : RB ∈ siteBCommutant ctx.ω.matrix := by
    change ((1 : QMat) ⊗ₖ RB) * ctx.ω.matrix = ctx.ω.matrix * ((1 : QMat) ⊗ₖ RB)
    rw [hω, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hCommB]
  have hRB_ns : ∀ μ : ℂ, RB ≠ μ • (1 : QMat) := by
    intro μ hμ
    apply ctx.hTO_not_prop.2 μ
    calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
          rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * RB := by simp only [RB, relativeClockB, Matrix.mul_assoc]
      _ = μ • ctx.LB 1 := by rw [hμ, Matrix.mul_smul, Matrix.mul_one]
  exact ctx_false_of_relativeClock_commutant_B ctx RB hRB_ns rfl hCommFull

/-- **UNIVERSAL LOCAL-LETTER ORDER-SPLIT ANNIHILATION (`localLiftA_order_split_annihilation_of_product_omega`):**
For ANY finite nonempty `B`, ANY product preparation `ω = ρA ⊗ₖ ρB` (`ρA ⪰ 0, ρB ⪰ 0, Tr ρB = 1`),
ANY `siteA` letter `localLiftA U ∈ ctx.G`, and ANY `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`,
BOTH order-resolved slices vanish identically: `orderSliceA U ρA X 0 = 0 ∧ orderSliceA U ρA X 1 = 0`! -/
theorem localLiftA_order_split_annihilation_of_product_omega
    (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA : ρA.PosSemidef) (hρB : ρB.PosSemidef) (hTrB : ρB.trace = 1)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (hU_mem : localLiftA U ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderSliceA U ρA X 0 = 0 ∧ orderSliceA U ρA X 1 = 0 := by
  have hAnn1 := (ctx.hAnn (localLiftA U) hU_mem X hX).1
  rw [hω, partialTraceRight_localLiftA_eq_sum_orderSliceA] at hAnn1
  have hSumZero : orderSliceA U ρA X 0 + orderSliceA U ρA X 1 = 0 := by
    have hρBne : ρB ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at hTrB; exact zero_ne_one hTrB
    by_contra hAne
    obtain ⟨a1, a2, ha⟩ : ∃ a1 a2 : Qubit, (orderSliceA U ρA X 0 + orderSliceA U ρA X 1) a1 a2 ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hAne (by ext x y; exact hall x y)
    apply hρBne
    ext b1 b2
    have hE := congrFun (congrFun hAnn1 (a1, b1)) (a2, b2)
    simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at hE
    exact (mul_eq_zero.mp hE).resolve_left ha
  have hNeg : orderSliceA U ρA X 1 = -orderSliceA U ρA X 0 := eq_neg_of_add_eq_zero_right hSumZero
  have hDL_mem : sharedTemporalOp ctx.LA ctx.LB * localLiftA U ∈ ctx.G :=
    ctx.hG_mul _ ctx.hD_mem _ hU_mem
  have hAnn2 := (ctx.hAnn _ hDL_mem X hX).1
  have hNegKron (M N : QMat) : (-M) ⊗ₖ N = -(M ⊗ₖ N) := by
    ext p q; simp [Matrix.kroneckerMap_apply]
  rw [hω, partialTraceRight_D_mul_localLiftA_eq, hNeg, Matrix.mul_neg, Matrix.neg_mul,
    hNegKron, add_eq_zero_iff_eq_neg, neg_neg] at hAnn2
  have hTr0 : (ctx.LB 0 * ρB * (ctx.LB 0)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, (ctx.hLB_unit 0).1, Matrix.one_mul, hTrB]
  have hTr1 : (ctx.LB 1 * ρB * (ctx.LB 1)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, (ctx.hLB_unit 1).1, Matrix.one_mul, hTrB]
  have hNe : ctx.LB 0 * ρB * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * ρB * (ctx.LB 1)ᴴ :=
    product_omega_LB_conj_ne ctx ρA ρB hρA hρB hω
  have hZeroA0 := (kronecker_eq_implies_zero_of_ne_trace_one _ _ _ _ hTr0 hTr1 hNe hAnn2).1
  have hM0 : orderSliceA U ρA X 0 = 0 := by
    calc orderSliceA U ρA X 0
        = (ctx.LA 0)ᴴ * (ctx.LA 0 * orderSliceA U ρA X 0 * (ctx.LA 0)ᴴ) * ctx.LA 0 := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by rw [hZeroA0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hM0, by rw [hNeg, hM0, neg_zero]⟩

/-- **DUAL UNIVERSAL LOCAL-LETTER ORDER-SPLIT ANNIHILATION (`localLiftB_order_split_annihilation_of_product_omega`):**
Exact `A ↔ B` dual for ANY `siteB` letter `localLiftB V ∈ ctx.G` on ANY product `ω = ρA ⊗ₖ ρB`. -/
theorem localLiftB_order_split_annihilation_of_product_omega
    (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA : ρA.PosSemidef) (hρB : ρB.PosSemidef) (hTrA : ρA.trace = 1)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B)) (hV_mem : localLiftB V ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderSliceB V ρB X 0 = 0 ∧ orderSliceB V ρB X 1 = 0 := by
  let ctxS := ctx.swap
  have hωS : ctxS.ω.matrix = ρB ⊗ₖ ρA := by
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    change ctx.ω.matrix (a1, b1) (a2, b2) = ρB b1 b2 * ρA a1 a2
    rw [hω, Matrix.kroneckerMap_apply, mul_comm]
  have hV_memS : localLiftA V ∈ ctxS.G := by
    change swapWholeMatrix (localLiftA V) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA V) = localLiftB V := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]
    rw [hEq]
    exact hV_mem
  have hXS : InQuantumShadowKernel ctxS.ω.matrix ctxS.T X := by
    refine ⟨fun j => ?_, hX.2⟩
    have hSwapDiag :
        Matrix.trace (compressedEffect ctxS.ω.matrix ctxS.T j * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix ctx.T j * X) := by
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hInner : ctxS.T * (ctxS.ω.matrix ⊗ₖ X) * ctxS.Tᴴ =
          swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
        change swapWholeMatrix ctx.T * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ X) *
            (swapWholeMatrix ctx.T)ᴴ = _
        rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
        rfl
      rw [hInner]
      simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
        Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply]
      exact (Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun p => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (p, j) (p, j)))
    rw [hSwapDiag]
    exact hX.1 j
  exact localLiftA_order_split_annihilation_of_product_omega ctxS ρB ρA hρB hρA hTrA hωS V hV_memS X hXS

/-- **Sitewise Clock-Arm (`DA, DB ∈ ctx.G`) Order-Contrast Commutant Law:**
Whenever `DA = sharedTemporalOp ctx.LA (fun _ => 1) ∈ ctx.G` and
`DB = sharedTemporalOp (fun _ => 1) ctx.LB ∈ ctx.G`, EVERY `W ∈ ctx.G` and `X ∈ Ker_T` satisfies
BOTH sitewise commutants `[relativeClockA ctx ⊗ₖ 1, orderResolvedReadoutII ctx W X 0] = 0` AND
`[1 ⊗ₖ relativeClockB ctx, orderResolvedReadoutII ctx W X 0] = 0`! -/
theorem ctx_sitewise_clock_arms_commutant
    (ctx : QuantumContext B)
    (hDA : sharedTemporalOp (B := B) ctx.LA (fun _ => 1) ∈ ctx.G)
    (hDB : sharedTemporalOp (B := B) (fun _ => 1) ctx.LB ∈ ctx.G)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ((relativeClockA ctx ⊗ₖ (1 : QMat)) * orderResolvedReadoutII ctx W X 0 =
      orderResolvedReadoutII ctx W X 0 * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∧
    (((1 : QMat) ⊗ₖ relativeClockB ctx) * orderResolvedReadoutII ctx W X 0 =
      orderResolvedReadoutII ctx W X 0 * ((1 : QMat) ⊗ₖ relativeClockB ctx)) := by
  have hOrderEq (c : Qubit) :
      orderResolvedReadoutII ctx W X c =
        ∑ b : B, matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (c, b) (c, b) := by
    ext p q
    simp only [orderResolvedReadoutII, Matrix.sum_apply, matterBlock, Matrix.submatrix_apply]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; exact Finset.sum_eq_zero fun b _ => by simp [hc']
    · intro h; exact (h (Finset.mem_univ c)).elim
  have hSumZero : orderResolvedReadoutII ctx W X 0 + orderResolvedReadoutII ctx W X 1 = 0 := by
    have h1 := (ctx.hAnn W hW X hX).1
    have hEq : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
        orderResolvedReadoutII ctx W X 0 + orderResolvedReadoutII ctx W X 1 := by
      rw [hOrderEq 0, hOrderEq 1]
      ext p q
      simp only [partialTraceRight, Matrix.add_apply, Matrix.sum_apply,
        matterBlock, Matrix.submatrix_apply]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hEq] at h1; exact h1
  have hNeg : orderResolvedReadoutII ctx W X 1 = -orderResolvedReadoutII ctx W X 0 :=
    eq_neg_of_add_eq_zero_right hSumZero
  have hConjStep (FA FB : Qubit → QMat)
      (hFA : ∀ c, (FA c)ᴴ * FA c = 1 ∧ FA c * (FA c)ᴴ = 1)
      (hFB : ∀ c, (FB c)ᴴ * FB c = 1 ∧ FB c * (FB c)ᴴ = 1)
      (hMem : sharedTemporalOp (B := B) FA FB ∈ ctx.G) :
      (((FA 1)ᴴ * FA 0) ⊗ₖ ((FB 1)ᴴ * FB 0)) * orderResolvedReadoutII ctx W X 0 =
        orderResolvedReadoutII ctx W X 0 * (((FA 1)ᴴ * FA 0) ⊗ₖ ((FB 1)ᴴ * FB 0)) := by
    have hAnn := (ctx.hAnn _ (ctx.hG_mul _ hMem _ hW) X hX).1
    have hD : sharedTemporalOp (B := B) FA FB =
        busControlledLocal (fun r => FA r.1) (fun r => FB r.1) := by
      ext ⟨p1, r1⟩ ⟨p2, r2⟩
      simp only [sharedTemporalOp, busControlledLocal_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
      rw [Fin.sum_univ_two]
      by_cases hr : r1 = r2
      · subst hr; rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0]
      · simp [hr]
    have hAssoc : (sharedTemporalOp FA FB * W) * (ctx.ω.matrix ⊗ₖ X) * (sharedTemporalOp FA FB * W)ᴴ =
        busControlledLocal (fun r => FA r.1) (fun r => FB r.1) *
          (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) *
          (busControlledLocal (fun r => FA r.1) (fun r => FB r.1))ᴴ := by
      rw [hD, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hAssoc, partialTraceRight_busControlledLocal_conj, Fintype.sum_prod_type, Fin.sum_univ_two] at hAnn
    have hPull (c : Qubit) :
        (∑ b : B, (FA c ⊗ₖ FB c) * matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (c, b) (c, b) *
          (FA c ⊗ₖ FB c)ᴴ) =
        (FA c ⊗ₖ FB c) * orderResolvedReadoutII ctx W X c * (FA c ⊗ₖ FB c)ᴴ := by
      rw [hOrderEq c, Matrix.mul_sum, Matrix.sum_mul]
    rw [hPull 0, hPull 1, hNeg, Matrix.mul_neg, Matrix.neg_mul, add_eq_zero_iff_eq_neg, neg_neg] at hAnn
    let U0 := FA 0 ⊗ₖ FB 0
    let U1 := FA 1 ⊗ₖ FB 1
    have hU0l : U0ᴴ * U0 = 1 := by
      simp [U0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (hFA 0).1, (hFB 0).1]
    have hU1l : U1ᴴ * U1 = 1 := by
      simp [U1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (hFA 1).1, (hFB 1).1]
    have hRelEq : U1ᴴ * U0 = ((FA 1)ᴴ * FA 0) ⊗ₖ ((FB 1)ᴴ * FB 0) := by
      simp [U0, U1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [← hRelEq]
    have h1 := congrArg (fun M => U1ᴴ * M * U0) hAnn
    dsimp only at h1
    have hL : U1ᴴ * (U0 * orderResolvedReadoutII ctx W X 0 * U0ᴴ) * U0 =
        (U1ᴴ * U0) * orderResolvedReadoutII ctx W X 0 := by
      calc U1ᴴ * (U0 * orderResolvedReadoutII ctx W X 0 * U0ᴴ) * U0
          = (U1ᴴ * U0) * orderResolvedReadoutII ctx W X 0 * (U0ᴴ * U0) := by simp [Matrix.mul_assoc]
        _ = (U1ᴴ * U0) * orderResolvedReadoutII ctx W X 0 := by rw [hU0l, Matrix.mul_one]
    have hR : U1ᴴ * (U1 * orderResolvedReadoutII ctx W X 0 * U1ᴴ) * U0 =
        orderResolvedReadoutII ctx W X 0 * (U1ᴴ * U0) := by
      calc U1ᴴ * (U1 * orderResolvedReadoutII ctx W X 0 * U1ᴴ) * U0
          = (U1ᴴ * U1) * orderResolvedReadoutII ctx W X 0 * (U1ᴴ * U0) := by simp [Matrix.mul_assoc]
        _ = orderResolvedReadoutII ctx W X 0 * (U1ᴴ * U0) := by rw [hU1l, Matrix.one_mul]
    rw [hL, hR] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · have hA := hConjStep ctx.LA (fun _ => 1) ctx.hLA_unit (fun _ => ⟨by simp, by simp⟩) hDA
    simpa [relativeClockA] using hA
  · have hB := hConjStep (fun _ => 1) ctx.LB (fun _ => ⟨by simp, by simp⟩) ctx.hLB_unit hDB
    simpa [relativeClockB] using hB

end LocalLetterOrderSplit

/-! ## Section 3: Machine-Checked Exact `ℚ(i)` Countermodel (`MIRACLE_ENTANGLED_I_PHASE_T`)
Refuting ALL `⟨T, D⟩`-Only Cell-1 Closure Routes & Proving `DA` Breaks It! -/

section MiracleCountermodel

private abbrev Bus2 := Label (Fin 2)
private abbrev W2 := Whole Bus2

/-- Symmetric rational unitary `U345 = [[3/5, 4/5], [4/5, -3/5]]`. -/
private def mU345 : QMat :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (3 / 5 : ℂ)
    | 0, 1 => (4 / 5 : ℂ)
    | 1, 0 => (4 / 5 : ℂ)
    | 1, 1 => (-3 / 5 : ℂ)

private def mZ : QMat :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

private def mL (c : Qubit) : QMat :=
  match c with
  | 0 => mZ
  | 1 => mU345 * mZ * mU345ᴴ

private lemma mU345_herm : mU345ᴴ = mU345 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mU345, Matrix.conjTranspose_apply]

private lemma mU345_sq : mU345 * mU345 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mU345, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma mU345_unit : mU345ᴴ * mU345 = 1 ∧ mU345 * mU345ᴴ = 1 := by
  rw [mU345_herm]; exact ⟨mU345_sq, mU345_sq⟩

private lemma mZ_herm : mZᴴ = mZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mZ, Matrix.conjTranspose_apply]

private lemma mZ_sq : mZ * mZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mL_herm (c : Qubit) : (mL c)ᴴ = mL c := by
  fin_cases c
  · exact mZ_herm
  · simp only [mL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mZ_herm,
      Matrix.mul_assoc]

private lemma mL_sq (c : Qubit) : mL c * mL c = 1 := by
  fin_cases c
  · exact mZ_sq
  · simp only [mL]
    calc mU345 * mZ * mU345ᴴ * (mU345 * mZ * mU345ᴴ)
        = mU345 * mZ * (mU345ᴴ * mU345) * mZ * mU345ᴴ := by simp only [Matrix.mul_assoc]
      _ = mU345 * (mZ * mZ) * mU345ᴴ := by rw [mU345_unit.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mZ_sq, Matrix.mul_one, mU345_unit.2]

private lemma mL_unit (c : Qubit) : (mL c)ᴴ * mL c = 1 ∧ mL c * (mL c)ᴴ = 1 := by
  rw [mL_herm c]; exact ⟨mL_sq c, mL_sq c⟩

private lemma mL_one_entries :
    mL 1 = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (-7 / 25 : ℂ)
      | 0, 1 => (24 / 25 : ℂ)
      | 1, 0 => (24 / 25 : ℂ)
      | 1, 1 => (7 / 25 : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mL, mU345, mZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      map_ofNat] <;>
    norm_num

private lemma mL_not_prop : ∀ μ : ℂ, mL 0 ≠ μ • mL 1 := by
  intro μ hEq
  have h01 := congrFun (congrFun hEq 0) 1
  have h00 := congrFun (congrFun hEq 0) 0
  rw [mL_one_entries] at h01 h00
  simp [mL, mZ] at h01 h00
  have hμ0 : μ = 0 := h01
  rw [hμ0, zero_mul] at h00
  exact one_ne_zero h00

/-- Normalized `+1` eigenvector `v_+ = (2/√5, 1/√5)` of `mU345`. -/
private def mVp : Qubit → ℂ
  | 0 => (2 : ℂ) / (Real.sqrt 5 : ℂ)
  | 1 => (1 : ℂ) / (Real.sqrt 5 : ℂ)

private lemma mSqrt5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma mSqrt5_sq : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = 5 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma mSqrt5_pow2 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  rw [sq, mSqrt5_sq]

private lemma mSqrt17_ne : (Real.sqrt 17 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma mSqrt17_sq : (Real.sqrt 17 : ℂ) * (Real.sqrt 17 : ℂ) = 17 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma mSqrt17_pow2 : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
  rw [sq, mSqrt17_sq]

private lemma mSqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma mSqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma mSqrt2_pow2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq, mSqrt2_sq]

private lemma mU345_mulVec_vp : mU345 *ᵥ mVp = mVp := by
  ext i; fin_cases i <;>
    simp [mU345, mVp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact rank-1 projection `P_vp = |v_+⟩⟨v_+| = [[4/5, 2/5], [2/5, 1/5]]`. -/
private def mPvp : QMat := Matrix.vecMulVec mVp (star mVp)

private lemma mPvp_entries :
    mPvp = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (4 / 5 : ℂ)
      | 0, 1 => (2 / 5 : ℂ)
      | 1, 0 => (2 / 5 : ℂ)
      | 1, 1 => (1 / 5 : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mPvp, Matrix.vecMulVec_apply, Pi.star_apply, mVp, Matrix.of_apply,
      star_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat, map_one]
  · field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]; norm_num
  · field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]
  · field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]
  · field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]

/-- Pure separable preparation `|v_+ v_+⟩` and density `miracleOmega = |v_+ v_+⟩⟨v_+ v_+|`. -/
private def mPsi : Path → ℂ := fun p => mVp p.1 * mVp p.2

private lemma mPsi_entries :
    mPsi (0, 0) = (4 / 5 : ℂ) ∧ mPsi (0, 1) = (2 / 5 : ℂ) ∧
    mPsi (1, 0) = (2 / 5 : ℂ) ∧ mPsi (1, 1) = (1 / 5 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mPsi, mVp]; field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]; norm_num
  · simp only [mPsi, mVp]; field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]
  · simp only [mPsi, mVp]; field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]
  · simp only [mPsi, mVp]; field_simp [mSqrt5_ne]; rw [mSqrt5_pow2]

private lemma mOmegaMat_eq_kron :
    Matrix.vecMulVec mPsi (star mPsi) = mPvp ⊗ₖ mPvp := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, mPsi, mPvp, Matrix.kroneckerMap_apply, star_mul']
  ring

private def miracleOmega : Density Path where
  matrix := Matrix.vecMulVec mPsi (star mPsi)
  positive := by
    let col : CMatrix Path (Fin 1) := Matrix.of fun p _ => mPsi p
    have hEq : Matrix.vecMulVec mPsi (star mPsi) = col * (1 : CMatrix (Fin 1) (Fin 1)) * colᴴ := by
      ext p q; simp [col, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same col
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [mPsi_entries.1, mPsi_entries.2.1, mPsi_entries.2.2.1, mPsi_entries.2.2.2]
    norm_num

private lemma miracleOmega_sep : Classification.SeparableMatrix miracleOmega.matrix := by
  refine ⟨1, fun _ => 1, fun _ => ⟨mPvp, ?_, ?_⟩, fun _ => ⟨mPvp, ?_, ?_⟩,
    fun _ => zero_le_one, by simp, ?_⟩
  · let col : CMatrix Qubit (Fin 1) := Matrix.of fun a _ => mVp a
    have hEq : mPvp = col * (1 : CMatrix (Fin 1) (Fin 1)) * colᴴ := by
      ext a b; simp [mPvp, col, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same col
  · rw [mPvp_entries]; simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  · let col : CMatrix Qubit (Fin 1) := Matrix.of fun a _ => mVp a
    have hEq : mPvp = col * (1 : CMatrix (Fin 1) (Fin 1)) * colᴴ := by
      ext a b; simp [mPvp, col, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same col
  · rw [mPvp_entries]; simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  · change Matrix.vecMulVec mPsi (star mPsi) = _
    rw [mOmegaMat_eq_kron]
    simp

/-- Helper: if `mPvp` is written as a nonnegative sum of rank-1 projections whose rays are all
fixed by `mL 0` vs `mL 1`, contradiction since `mL 0 *ᵥ mVp ∦ mL 1 *ᵥ mVp`! -/
private lemma miracle_not_same_ray_core (u : Qubit → Qubit → ℂ) (τ : Qubit → QMat)
    (hτ : ∀ i, (τ i).PosSemidef)
    (hω : miracleOmega.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i)
    (hSame : ∀ i, ∃ μ : ℂ, mL 0 *ᵥ u i = μ • (mL 1 *ᵥ u i)) :
    False := by
  -- Take `Tr_B` of `hω`: `mPvp = ∑ i, (Tr (τ i)) • |u i⟩⟨u i|`!
  have hTrB : mPvp = ∑ i : Qubit, (τ i).trace • Matrix.vecMulVec (u i) (star (u i)) := by
    ext a1 a2
    have hSum : ∑ b : Qubit, miracleOmega.matrix (a1, b) (a2, b) =
        ∑ b : Qubit, (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i) (a1, b) (a2, b) :=
      Finset.sum_congr rfl fun b _ => congrFun (congrFun hω (a1, b)) (a2, b)
    have hL : ∑ b : Qubit, miracleOmega.matrix (a1, b) (a2, b) = mPvp a1 a2 := by
      change ∑ b : Qubit, (Matrix.vecMulVec mPsi (star mPsi)) (a1, b) (a2, b) = mPvp a1 a2
      rw [mOmegaMat_eq_kron]
      simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
      have hT : (∑ b : Qubit, mPvp b b) = 1 := by
        rw [mPvp_entries]; simp [Fin.sum_univ_two]; norm_num
      rw [hT, mul_one]
    have hR : ∑ b : Qubit, (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i) (a1, b) (a2, b) =
        (∑ i : Qubit, (τ i).trace • Matrix.vecMulVec (u i) (star (u i))) a1 a2 := by
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_comm]
    rw [hL, hR] at hSum
    exact hSum
  -- Evaluate against `v_- = (1, -2)` (orthogonal to `mVp`!):
  -- `v_-ᴴ mPvp v_- = 0`, so every term with `Tr(τ i) > 0` has `v_-ᴴ u i = 0`, i.e., `u i ∥ mVp`!
  let vm : Qubit → ℂ := fun a => match a with | 0 => 1 | 1 => -2
  have hQuad0 : star vm ⬝ᵥ (mPvp *ᵥ vm) = 0 := by
    rw [mPvp_entries]
    simp [vm, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hTrPos (i : Qubit) : 0 ≤ (τ i).trace.re ∧ (τ i).trace.im = 0 := by
    have hRe : 0 ≤ (τ i).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun b _ => ?_
      have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hτ i)).2 (Pi.single b 1)
      have hEq : star (Pi.single b (1 : ℂ)) ⬝ᵥ (τ i *ᵥ Pi.single b 1) = τ i b b := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hEq] at hb
      exact (Complex.le_def.mp hb).1
    have hIm : (τ i).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hτ i)).2 (Pi.single b 1)
      have hEq : star (Pi.single b (1 : ℂ)) ⬝ᵥ (τ i *ᵥ Pi.single b 1) = τ i b b := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hEq] at hb
      exact (Complex.le_def.mp hb).2.symm
    exact ⟨hRe, hIm⟩
  -- Some `i₀` must have `(τ i₀).trace.re > 0 ∧ u i₀ ≠ 0` (since `mPvp ≠ 0`)!
  obtain ⟨i₀, hTrNz, huNz⟩ : ∃ i₀ : Qubit, 0 < (τ i₀).trace.re ∧ u i₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    have hZero : mPvp = 0 := by
      rw [hTrB]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hT : (τ i).trace.re = 0
      · have hTc : (τ i).trace = 0 := Complex.ext hT (hTrPos i).2
        rw [hTc, zero_smul]
      · have hPos : 0 < (τ i).trace.re := lt_of_le_of_ne (hTrPos i).1 (Ne.symm hT)
        rw [hall i hPos]; ext a b; simp
    have h00 := congrFun (congrFun hZero 0) 0
    rw [mPvp_entries] at h00; norm_num at h00
  -- From `star vm ⬝ᵥ (mPvp *ᵥ vm) = 0`, `(τ i₀).trace.re * normSq (star vm ⬝ᵥ u i₀) = 0`!
  have hOrth : star vm ⬝ᵥ u i₀ = 0 := by
    have hSum : (∑ i : Qubit, (τ i).trace.re * Complex.normSq (star vm ⬝ᵥ u i)) = 0 := by
      have hEq : (star vm ⬝ᵥ (mPvp *ᵥ vm)).re =
          ∑ i : Qubit, (τ i).trace.re * Complex.normSq (star vm ⬝ᵥ u i) := by
        rw [hTrB]
        simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hV : star vm ⬝ᵥ (Matrix.vecMulVec (u i) (star (u i)) *ᵥ vm) =
            (Complex.normSq (star vm ⬝ᵥ u i) : ℂ) := by
          have h1 : Matrix.vecMulVec (u i) (star (u i)) *ᵥ vm = (star (u i) ⬝ᵥ vm) • u i := by
            ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
              Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
          have h2 : star (u i) ⬝ᵥ vm = star (star vm ⬝ᵥ u i) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun b _ => mul_comm _ _
          rw [h1, dotProduct_smul, smul_eq_mul, h2, mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hV, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [← hEq, hQuad0, Complex.zero_re]
    have hTerm0 : (τ i₀).trace.re * Complex.normSq (star vm ⬝ᵥ u i₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hTrPos i).1 (Complex.normSq_nonneg _)).mp hSum i₀ (Finset.mem_univ i₀)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hTerm0).resolve_left hTrNz.ne')
  -- `star vm ⬝ᵥ u i₀ = u i₀ 0 - 2 * u i₀ 1 = 0`, so `u i₀ 0 = 2 * u i₀ 1` and `u i₀ 1 ≠ 0`!
  have hu0Eq : u i₀ 0 = 2 * u i₀ 1 := by
    simp [vm, dotProduct, Fin.sum_univ_two, map_ofNat] at hOrth
    linear_combination hOrth
  have hu1Ne : u i₀ 1 ≠ 0 := by
    intro h1
    apply huNz; ext a; fin_cases a
    · change u i₀ 0 = 0; rw [hu0Eq, h1, mul_zero]
    · exact h1
  obtain ⟨μ, hμ⟩ := hSame i₀
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  rw [mL_one_entries] at h0 h1
  simp [mL, mZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0Eq] at h0 h1
  -- `h0 : 2 * u i₀ 1 = μ * (10 / 25 * u i₀ 1)` and `h1 : -u i₀ 1 = μ * (55 / 25 * u i₀ 1)`!
  have hA : (2 : ℂ) = μ * (10 / 25 : ℂ) := by
    apply mul_right_cancel₀ hu1Ne
    linear_combination h0
  have hB : (-1 : ℂ) = μ * (55 / 25 : ℂ) := by
    apply mul_right_cancel₀ hu1Ne
    linear_combination h1
  -- `μ = 5` from `hA`, yet `5 * 55 / 25 = 11 ≠ -1`!
  have hContr : (-12 : ℂ) = 0 := by linear_combination hB - (11 / 2 : ℂ) * hA
  norm_num at hContr

/-- Four orthonormal matter basis vectors in `E_+(Z⊗Z)` and `E_-(Z⊗Z)` (with phase `i` on `u_m`!). -/
private def mP0p : Path → ℂ
  | (0, 0) => (4 : ℂ) / (Real.sqrt 17 : ℂ)
  | (0, 1) => 0
  | (1, 0) => 0
  | (1, 1) => (1 : ℂ) / (Real.sqrt 17 : ℂ)

private def mUp : Path → ℂ
  | (0, 0) => (-1 : ℂ) / (Real.sqrt 17 : ℂ)
  | (0, 1) => 0
  | (1, 0) => 0
  | (1, 1) => (4 : ℂ) / (Real.sqrt 17 : ℂ)

private def mP0m : Path → ℂ
  | (0, 0) => 0
  | (0, 1) => (1 : ℂ) / (Real.sqrt 2 : ℂ)
  | (1, 0) => (1 : ℂ) / (Real.sqrt 2 : ℂ)
  | (1, 1) => 0

private def mUm : Path → ℂ
  | (0, 0) => 0
  | (0, 1) => (-Complex.I) / (Real.sqrt 2 : ℂ)
  | (1, 0) => Complex.I / (Real.sqrt 2 : ℂ)
  | (1, 1) => 0

private def mVV : Matter := mU345 ⊗ₖ mU345

private lemma mVV_herm : mVVᴴ = mVV := by
  simp [mVV, Matrix.conjTranspose_kronecker, mU345_herm]

private lemma mVV_sq : mVV * mVV = 1 := by
  simp [mVV, ← Matrix.mul_kronecker_mul, mU345_sq]

private lemma mVV_mulVec_psi : mVV *ᵥ mPsi = mPsi := by
  ext ⟨a, b⟩
  have h1 : (mVV *ᵥ mPsi) (a, b) = (mU345 *ᵥ mVp) a * (mU345 *ᵥ mVp) b := by
    simp only [mVV, mPsi, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, mU345_mulVec_vp]; rfl

private lemma mDot_mVV_preserve (x y : Path → ℂ) :
    star (mVV *ᵥ x) ⬝ᵥ (mVV *ᵥ y) = star x ⬝ᵥ y := by
  calc star (mVV *ᵥ x) ⬝ᵥ (mVV *ᵥ y)
      = star x ⬝ᵥ (mVVᴴ *ᵥ (mVV *ᵥ y)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
    _ = star x ⬝ᵥ ((mVVᴴ * mVV) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = star x ⬝ᵥ y := by rw [mVV_herm, mVV_sq, Matrix.one_mulVec]

private lemma mMatterBasis_orthonorm :
    (star mP0p ⬝ᵥ mP0p = 1) ∧ (star mUp ⬝ᵥ mUp = 1) ∧
    (star mP0m ⬝ᵥ mP0m = 1) ∧ (star mUm ⬝ᵥ mUm = 1) ∧
    (star mP0p ⬝ᵥ mUp = 0) ∧ (star mP0p ⬝ᵥ mP0m = 0) ∧ (star mP0p ⬝ᵥ mUm = 0) ∧
    (star mUp ⬝ᵥ mP0m = 0) ∧ (star mUp ⬝ᵥ mUm = 0) ∧ (star mP0m ⬝ᵥ mUm = 0) := by
  have hs17 : star (Real.sqrt 17 : ℂ) = (Real.sqrt 17 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hst4 : star (4 : ℂ) = 4 := by rw [Complex.star_def, map_ofNat]
  have hstI : star (Complex.I) = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mP0p,
      star_div₀, hs17, hst4, star_one, star_zero, mul_zero, add_zero, zero_add]
    field_simp [mSqrt17_ne]; rw [mSqrt17_pow2]; norm_num
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mUp,
      star_div₀, hs17, hst4, star_neg, star_one, star_zero, mul_zero, add_zero, zero_add]
    field_simp [mSqrt17_ne]; rw [mSqrt17_pow2]; norm_num
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mP0m,
      star_div₀, hs2, star_one, star_zero, mul_zero, add_zero, zero_add]
    field_simp [mSqrt2_ne]; rw [mSqrt2_pow2]; norm_num
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mUm,
      star_div₀, hs2, star_neg, hstI, star_zero, mul_zero, add_zero, zero_add]
    field_simp [mSqrt2_ne]; rw [mSqrt2_pow2, show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mP0p, mUp,
      star_div₀, hs17, hst4, star_one, star_zero, mul_zero, add_zero, zero_add]
    ring
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mP0p, mP0m]
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mP0p, mUm]
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mUp, mP0m]
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mUp, mUm]
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mP0m, mUm,
      star_div₀, hs2, star_one, star_zero, mul_zero, add_zero, zero_add]
    ring

private def mP1p : Path → ℂ := mVV *ᵥ mP0p
private def mU1p : Path → ℂ := mVV *ᵥ mUp
private def mP1m : Path → ℂ := mVV *ᵥ mP0m
private def mU1m : Path → ℂ := mVV *ᵥ mUm

/-- Exact `D` eigenspace properties of the 8 matter vectors. -/
private lemma mMatter_D_eigs :
    ((mZ ⊗ₖ mZ) *ᵥ mP0p = mP0p) ∧ ((mZ ⊗ₖ mZ) *ᵥ mUp = mUp) ∧
    ((mZ ⊗ₖ mZ) *ᵥ mP0m = -mP0m) ∧ ((mZ ⊗ₖ mZ) *ᵥ mUm = -mUm) ∧
    ((mL 1 ⊗ₖ mL 1) *ᵥ mP1p = mP1p) ∧ ((mL 1 ⊗ₖ mL 1) *ᵥ mU1p = mU1p) ∧
    ((mL 1 ⊗ₖ mL 1) *ᵥ mP1m = -mP1m) ∧ ((mL 1 ⊗ₖ mL 1) *ᵥ mU1m = -mU1m) := by
  have h00 : (mZ ⊗ₖ mZ) *ᵥ mP0p = mP0p := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [mZ, mP0p, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h01 : (mZ ⊗ₖ mZ) *ᵥ mUp = mUp := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [mZ, mUp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h02 : (mZ ⊗ₖ mZ) *ᵥ mP0m = -mP0m := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [mZ, mP0m, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h03 : (mZ ⊗ₖ mZ) *ᵥ mUm = -mUm := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [mZ, mUm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hConj : (mL 1 ⊗ₖ mL 1) * mVV = mVV * (mZ ⊗ₖ mZ) := by
    simp only [mL, mVV, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, mU345_unit.1, Matrix.mul_one]
  have hLift (v : Path → ℂ) (s : ℂ) (hv : (mZ ⊗ₖ mZ) *ᵥ v = s • v) :
      (mL 1 ⊗ₖ mL 1) *ᵥ (mVV *ᵥ v) = s • (mVV *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hConj, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  refine ⟨h00, h01, h02, h03, ?_, ?_, ?_, ?_⟩
  · simpa [mP1p] using hLift mP0p 1 (by simpa using h00)
  · simpa [mU1p] using hLift mUp 1 (by simpa using h01)
  · simpa [mP1m] using hLift mP0m (-1) (by simpa using h02)
  · simpa [mU1m] using hLift mUm (-1) (by simpa using h03)

/-- Bus vectors `e_0, e_1, e_2, e_3` and rotated `b0_out, b3_out` on `Bus2 = Qubit × Fin 2`. -/
private def mE (m : Bus2) : Bus2 → ℂ := fun x => if x = m then 1 else 0

private def mB0 : Bus2 → ℂ := fun x =>
  if x = (0, 0) then (3 / 5 : ℂ) else if x = (0, 1) then (4 / 5 : ℂ) else 0

private def mB3 : Bus2 → ℂ := fun x =>
  if x = (0, 0) then (-4 / 5 : ℂ) else if x = (0, 1) then (3 / 5 : ℂ) else 0

private def mTens (a : Path → ℂ) (b : Bus2 → ℂ) : W2 → ℂ := fun x => a x.1 * b x.2

private lemma mTens_dot (a1 a2 : Path → ℂ) (b1 b2 : Bus2 → ℂ) :
    star (mTens a1 b1) ⬝ᵥ mTens a2 b2 = (star a1 ⬝ᵥ a2) * (star b1 ⬝ᵥ b2) := by
  simp only [dotProduct, Pi.star_apply, mTens, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma mBus_orthonorm :
    (star mB0 ⬝ᵥ mB0 = 1) ∧ (star mB3 ⬝ᵥ mB3 = 1) ∧
    (star (mE (1, 0)) ⬝ᵥ mE (1, 0) = 1) ∧ (star (mE (1, 1)) ⬝ᵥ mE (1, 1) = 1) ∧
    (star mB0 ⬝ᵥ mB3 = 0) ∧ (star mB0 ⬝ᵥ mE (1, 0) = 0) ∧ (star mB0 ⬝ᵥ mE (1, 1) = 0) ∧
    (star mB3 ⬝ᵥ mE (1, 0) = 0) ∧ (star mB3 ⬝ᵥ mE (1, 1) = 0) ∧
    (star (mE (1, 0)) ⬝ᵥ mE (1, 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, mB0, mB3, mE,
      map_ofNat] <;> norm_num

/-- The 8 swap pairs `(miracleU k, miracleV k)` generating `miracleT`! -/
private def miracleU : Fin 8 → (W2 → ℂ)
  | 0 => mTens mP0p (mE (0, 0))
  | 1 => mTens mP1p (mE (1, 1))
  | 2 => mTens mP0p (mE (0, 1))
  | 3 => mTens mP1p (mE (1, 0))
  | 4 => mTens mP0m (mE (0, 0))
  | 5 => mTens mP1m (mE (1, 1))
  | 6 => mTens mP0m (mE (0, 1))
  | 7 => mTens mP1m (mE (1, 0))

private def miracleV : Fin 8 → (W2 → ℂ)
  | 0 => mTens mUp mB0
  | 1 => mTens mUp mB3
  | 2 => mTens mU1p (mE (1, 0))
  | 3 => mTens mU1p (mE (1, 1))
  | 4 => mTens mUm mB0
  | 5 => mTens mUm mB3
  | 6 => mTens mU1m (mE (1, 0))
  | 7 => mTens mU1m (mE (1, 1))

private lemma mDot_symm_zero {α : Type*} [Fintype α] {x y : α → ℂ} (h : star x ⬝ᵥ y = 0) :
    star y ⬝ᵥ x = 0 := by
  have h1 : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← h1, h, star_zero]

private lemma mBusE_dot (a b : Bus2) : star (mE a) ⬝ᵥ mE b = if a = b then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, mE]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ a)).elim

private lemma miracleUV_orthonorm :
    (∀ i j : Fin 8, star (miracleU i) ⬝ᵥ miracleU j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 8, star (miracleV i) ⬝ᵥ miracleV j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 8, star (miracleU i) ⬝ᵥ miracleV j = 0) ∧
    (∀ i j : Fin 8, star (miracleV i) ⬝ᵥ miracleU j = 0) := by
  obtain ⟨hp0, hup, hpm, hum, h01, h02, h03, h12, h13, h23⟩ := mMatterBasis_orthonorm
  obtain ⟨hb0, hb3, he2, he3, hb03, hb02, hb0e3, hb32, hb3e3, he23⟩ := mBus_orthonorm
  have h10 := mDot_symm_zero h01
  have h20 := mDot_symm_zero h02
  have h30 := mDot_symm_zero h03
  have h21 := mDot_symm_zero h12
  have h31 := mDot_symm_zero h13
  have h32 := mDot_symm_zero h23
  have hP1 : star mP1p ⬝ᵥ mP1p = 1 := by simp [mP1p, mDot_mVV_preserve, hp0]
  have hP1m : star mP1m ⬝ᵥ mP1m = 1 := by simp [mP1m, mDot_mVV_preserve, hpm]
  have hU1 : star mU1p ⬝ᵥ mU1p = 1 := by simp [mU1p, mDot_mVV_preserve, hup]
  have hU1m : star mU1m ⬝ᵥ mU1m = 1 := by simp [mU1m, mDot_mVV_preserve, hum]
  have hP1_P1m : star mP1p ⬝ᵥ mP1m = 0 := by simp [mP1p, mP1m, mDot_mVV_preserve, h02]
  have hP1m_P1 : star mP1m ⬝ᵥ mP1p = 0 := mDot_symm_zero hP1_P1m
  have hP1_U1 : star mP1p ⬝ᵥ mU1p = 0 := by simp [mP1p, mU1p, mDot_mVV_preserve, h01]
  have hP1_U1m : star mP1p ⬝ᵥ mU1m = 0 := by simp [mP1p, mU1m, mDot_mVV_preserve, h03]
  have hP1m_U1 : star mP1m ⬝ᵥ mU1p = 0 := by simp [mP1m, mU1p, mDot_mVV_preserve, h21]
  have hP1m_U1m : star mP1m ⬝ᵥ mU1m = 0 := by simp [mP1m, mU1m, mDot_mVV_preserve, h23]
  have hU1_U1m : star mU1p ⬝ᵥ mU1m = 0 := by simp [mU1p, mU1m, mDot_mVV_preserve, h13]
  have hU1m_U1 : star mU1m ⬝ᵥ mU1p = 0 := mDot_symm_zero hU1_U1m
  have hb30 := mDot_symm_zero hb03
  have he2b0 := mDot_symm_zero hb02
  have he3b0 := mDot_symm_zero hb0e3
  have he2b3 := mDot_symm_zero hb32
  have he3b3 := mDot_symm_zero hb3e3
  have he32 := mDot_symm_zero he23
  have hE10_b0 : star (mE (1, 0)) ⬝ᵥ mB0 = 0 := he2b0
  have hE11_b0 : star (mE (1, 1)) ⬝ᵥ mB0 = 0 := he3b0
  have hE10_b3 : star (mE (1, 0)) ⬝ᵥ mB3 = 0 := he2b3
  have hE11_b3 : star (mE (1, 1)) ⬝ᵥ mB3 = 0 := he3b3
  have hUU : ∀ i j : Fin 8, star (miracleU i) ⬝ᵥ miracleU j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [miracleU, mTens_dot, mBusE_dot, hp0, hpm, hP1, hP1m, h02, h20, hP1_P1m, hP1m_P1]
  have hVV : ∀ i j : Fin 8, star (miracleV i) ⬝ᵥ miracleV j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [miracleV, mTens_dot, hb0, hb3, he2, he3, hb03, hb30, hb02, hb0e3, hb32, hb3e3,
        he2b0, he3b0, he2b3, he3b3, he23, he32, hup, hum, hU1, hU1m, h13, h31, hU1_U1m, hU1m_U1]
  have hUV : ∀ i j : Fin 8, star (miracleU i) ⬝ᵥ miracleV j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [miracleU, miracleV, mTens_dot, mBusE_dot, h01, h03, h21, h23,
        hP1_U1, hP1_U1m, hP1m_U1, hP1m_U1m, hE10_b0, hE11_b0, hE10_b3, hE11_b3]
  exact ⟨hUU, hVV, hUV, fun i j => mDot_symm_zero (hUV j i)⟩

/-- **Exact `ℚ(i)` Entangling Cell-1 Hermitian Involution (`miracleT`):**
`miracleT := 1 - ∑ k : Fin 8, (u_k - v_k) (u_k - v_k)ᴴ`. -/
def miracleT : Gate (Fin 2) :=
  1 - ∑ k : Fin 8, Matrix.vecMulVec (miracleU k - miracleV k) (star (miracleU k - miracleV k))

def miracleD : Gate (Fin 2) :=
  sharedTemporalOp (B := Fin 2) mL mL

private lemma miracleT_herm : miracleTᴴ = miracleT := by
  unfold miracleT
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ext x y; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_mul_vecMulVec {α : Type*} [Fintype α] (a b c d : α → ℂ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma miracleT_sq : miracleT * miracleT = 1 := by
  obtain ⟨hUU, hVV, hUV, hVU⟩ := miracleUV_orthonorm
  let w : Fin 8 → (W2 → ℂ) := fun k => miracleU k - miracleV k
  have hwDot (i j : Fin 8) : star (w i) ⬝ᵥ w j = if i = j then 2 else 0 := by
    simp only [w, star_sub, dotProduct_sub, sub_dotProduct, hUU, hVV, hUV, hVU]
    by_cases h : i = j
    · simp [h]; norm_num
    · simp [h]
  let S : Gate (Fin 2) := ∑ i : Fin 8, Matrix.vecMulVec (w i) (star (w i))
  have hS : S * S = (2 : ℂ) • S := by
    dsimp only [S]
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, vecMulVec_mul_vecMulVec, hwDot]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  change (1 - S) * (1 - S) = 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hS]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma miracleT_mulVec_U (j : Fin 8) : miracleT *ᵥ miracleU j = miracleV j := by
  obtain ⟨hUU, _, _, hVU⟩ := miracleUV_orthonorm
  have hTerm (k : Fin 8) :
      Matrix.vecMulVec (miracleU k - miracleV k) (star (miracleU k - miracleV k)) *ᵥ miracleU j =
      (if k = j then (1 : ℂ) else 0) • (miracleU k - miracleV k) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul]
    have hPull : (∑ y : W2, (miracleU k - miracleV k) x * star ((miracleU k - miracleV k) y) * miracleU j y) =
        (star (miracleU k - miracleV k) ⬝ᵥ miracleU j) * (miracleU k - miracleV k) x := by
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hPull, star_sub, sub_dotProduct, hUU k j, hVU k j, sub_zero]
  unfold miracleT
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  simp_rw [hTerm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma miracleT_mulVec_V (j : Fin 8) : miracleT *ᵥ miracleV j = miracleU j := by
  calc miracleT *ᵥ miracleV j = miracleT *ᵥ (miracleT *ᵥ miracleU j) := by rw [miracleT_mulVec_U]
    _ = (miracleT * miracleT) *ᵥ miracleU j := by rw [Matrix.mulVec_mulVec]
    _ = miracleU j := by rw [miracleT_sq, Matrix.one_mulVec]

private lemma miracleD_herm : miracleDᴴ = miracleD := by
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  simp only [miracleD, Matrix.conjTranspose_apply, sharedTemporalOp, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hM (c : Qubit) (a b : Qubit) : star (mL c b a) = mL c a b := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (mL_herm c) a) b
  by_cases h : r1 = r2
  · subst h; rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0, hM]
  · simp [h, Ne.symm h]

private lemma miracleD_sq : miracleD * miracleD = 1 := by
  have hD : miracleD = busControlledLocal (fun r => mL r.1) (fun r => mL r.1) := by
    ext ⟨p1, r1⟩ ⟨p2, r2⟩
    simp only [miracleD, sharedTemporalOp, busControlledLocal_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
    rw [Fin.sum_univ_two]
    by_cases hr : r1 = r2
    · subst hr; rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0]
    · simp [hr]
  rw [hD, busControlledLocal_mul]
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  simp only [busControlledLocal_apply, mL_sq, Matrix.one_kronecker_one, Matrix.one_apply]
  by_cases hr : r1 = r2
  · subst hr; by_cases hp : p1 = p2 <;> simp [hp]
  · simp [hr]

private lemma miracleD_mulVec_tens (a : Path → ℂ) (b : Bus2 → ℂ) (c : Qubit)
    (hb : ∀ m : Bus2, m.1 ≠ c → b m = 0) :
    miracleD *ᵥ mTens a b = mTens ((mL c ⊗ₖ mL c) *ᵥ a) b := by
  ext ⟨p, r⟩
  simp only [miracleD, Matrix.mulVec, dotProduct, sharedTemporalOp, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, mTens]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single r]
  · conv_lhs => arg 2; ext x; rw [Fin.sum_univ_two]
    by_cases hrc : r.1 = c
    · rcases qubit_eq_zero_or_one_c1 c with rfl | rfl
      · simp only [hrc, ite_true, mul_one, zero_ne_one, ite_false, mul_zero, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      · simp only [hrc, ite_true, mul_one, one_ne_zero, ite_false, mul_zero, zero_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    · rw [hb r hrc, mul_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [hb r hrc]
  · intro m _ hmr
    exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hmr]
  · intro h; exact (h (Finset.mem_univ r)).elim

private lemma miracleT_comm_D : miracleT * miracleD = miracleD * miracleT := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ := mMatter_D_eigs
  let sg : Fin 8 → ℂ := fun k => if k.val < 4 then 1 else -1
  have hDU (k : Fin 8) : miracleD *ᵥ miracleU k = sg k • miracleU k := by
    have hE00 : ∀ m : Bus2, m.1 ≠ 0 → mE (0, 0) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    have hE01 : ∀ m : Bus2, m.1 ≠ 0 → mE (0, 1) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    have hE10 : ∀ m : Bus2, m.1 ≠ 1 → mE (1, 0) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    have hE11 : ∀ m : Bus2, m.1 ≠ 1 → mE (1, 1) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    fin_cases k
    · change miracleD *ᵥ mTens mP0p (mE (0, 0)) = (1 : ℂ) • mTens mP0p (mE (0, 0))
      rw [miracleD_mulVec_tens _ _ 0 hE00]; simp [mL, h00]
    · change miracleD *ᵥ mTens mP1p (mE (1, 1)) = (1 : ℂ) • mTens mP1p (mE (1, 1))
      rw [miracleD_mulVec_tens _ _ 1 hE11]; simp [h10]
    · change miracleD *ᵥ mTens mP0p (mE (0, 1)) = (1 : ℂ) • mTens mP0p (mE (0, 1))
      rw [miracleD_mulVec_tens _ _ 0 hE01]; simp [mL, h00]
    · change miracleD *ᵥ mTens mP1p (mE (1, 0)) = (1 : ℂ) • mTens mP1p (mE (1, 0))
      rw [miracleD_mulVec_tens _ _ 1 hE10]; simp [h10]
    · change miracleD *ᵥ mTens mP0m (mE (0, 0)) = (-1 : ℂ) • mTens mP0m (mE (0, 0))
      rw [miracleD_mulVec_tens _ _ 0 hE00]; ext x; simp [mL, h02, mTens]
    · change miracleD *ᵥ mTens mP1m (mE (1, 1)) = (-1 : ℂ) • mTens mP1m (mE (1, 1))
      rw [miracleD_mulVec_tens _ _ 1 hE11]; ext x; simp [h12, mTens]
    · change miracleD *ᵥ mTens mP0m (mE (0, 1)) = (-1 : ℂ) • mTens mP0m (mE (0, 1))
      rw [miracleD_mulVec_tens _ _ 0 hE01]; ext x; simp [mL, h02, mTens]
    · change miracleD *ᵥ mTens mP1m (mE (1, 0)) = (-1 : ℂ) • mTens mP1m (mE (1, 0))
      rw [miracleD_mulVec_tens _ _ 1 hE10]; ext x; simp [h12, mTens]
  have hDV (k : Fin 8) : miracleD *ᵥ miracleV k = sg k • miracleV k := by
    have hB0s : ∀ m : Bus2, m.1 ≠ 0 → mB0 m = 0 := fun m hm => by
      simp only [mB0]
      rw [if_neg (fun h => hm (by rw [h])), if_neg (fun h => hm (by rw [h]))]
    have hB3s : ∀ m : Bus2, m.1 ≠ 0 → mB3 m = 0 := fun m hm => by
      simp only [mB3]
      rw [if_neg (fun h => hm (by rw [h])), if_neg (fun h => hm (by rw [h]))]
    have hE10 : ∀ m : Bus2, m.1 ≠ 1 → mE (1, 0) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    have hE11 : ∀ m : Bus2, m.1 ≠ 1 → mE (1, 1) m = 0 := fun m hm => by
      simp only [mE]; rw [if_neg]; intro h; exact hm (by rw [h])
    fin_cases k
    · change miracleD *ᵥ mTens mUp mB0 = (1 : ℂ) • mTens mUp mB0
      rw [miracleD_mulVec_tens _ _ 0 hB0s]; simp [mL, h01]
    · change miracleD *ᵥ mTens mUp mB3 = (1 : ℂ) • mTens mUp mB3
      rw [miracleD_mulVec_tens _ _ 0 hB3s]; simp [mL, h01]
    · change miracleD *ᵥ mTens mU1p (mE (1, 0)) = (1 : ℂ) • mTens mU1p (mE (1, 0))
      rw [miracleD_mulVec_tens _ _ 1 hE10]; simp [h11]
    · change miracleD *ᵥ mTens mU1p (mE (1, 1)) = (1 : ℂ) • mTens mU1p (mE (1, 1))
      rw [miracleD_mulVec_tens _ _ 1 hE11]; simp [h11]
    · change miracleD *ᵥ mTens mUm mB0 = (-1 : ℂ) • mTens mUm mB0
      rw [miracleD_mulVec_tens _ _ 0 hB0s]; ext x; simp [mL, h03, mTens]
    · change miracleD *ᵥ mTens mUm mB3 = (-1 : ℂ) • mTens mUm mB3
      rw [miracleD_mulVec_tens _ _ 0 hB3s]; ext x; simp [mL, h03, mTens]
    · change miracleD *ᵥ mTens mU1m (mE (1, 0)) = (-1 : ℂ) • mTens mU1m (mE (1, 0))
      rw [miracleD_mulVec_tens _ _ 1 hE10]; ext x; simp [h13, mTens]
    · change miracleD *ᵥ mTens mU1m (mE (1, 1)) = (-1 : ℂ) • mTens mU1m (mE (1, 1))
      rw [miracleD_mulVec_tens _ _ 1 hE11]; ext x; simp [h13, mTens]
  have hCommTerm (k : Fin 8) :
      Matrix.vecMulVec (miracleU k - miracleV k) (star (miracleU k - miracleV k)) * miracleD =
      miracleD * Matrix.vecMulVec (miracleU k - miracleV k) (star (miracleU k - miracleV k)) := by
    let w := miracleU k - miracleV k
    have hDw : miracleD *ᵥ w = sg k • w := by
      simp only [w, Matrix.mulVec_sub, hDU k, hDV k, smul_sub]
    have hStSg : star (sg k) = sg k := by
      dsimp only [sg]; split_ifs <;> simp
    have hR : miracleD * Matrix.vecMulVec w (star w) = sg k • Matrix.vecMulVec w (star w) := by
      ext x y
      have h1 : (miracleD * Matrix.vecMulVec w (star w)) x y = (miracleD *ᵥ w) x * star (w y) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [h1, hDw]; simp [Matrix.vecMulVec_apply, mul_assoc]
    have hL : Matrix.vecMulVec w (star w) * miracleD = sg k • Matrix.vecMulVec w (star w) := by
      have hT := congrArg Matrix.conjTranspose hR
      have hW : (Matrix.vecMulVec w (star w))ᴴ = Matrix.vecMulVec w (star w) := by
        ext x y; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, miracleD_herm, hW, hStSg] at hT
      exact hT
    rw [hL, hR]
  unfold miracleT
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hCommTerm k

/-- Explicit entangled output state `|ψ_out⟩ = (-1/5, -2i/5, +2i/5, +4/5)`! -/
private def mPsiOut : Path → ℂ
  | (0, 0) => (-1 / 5 : ℂ)
  | (0, 1) => (-2 * Complex.I / 5 : ℂ)
  | (1, 0) => (2 * Complex.I / 5 : ℂ)
  | (1, 1) => (4 / 5 : ℂ)

private def mPsiOut1 : Path → ℂ := mVV *ᵥ mPsiOut

private lemma mPsiOut_norm : star mPsiOut ⬝ᵥ mPsiOut = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mPsiOut,
    Complex.star_def, map_div₀, map_neg, map_mul, map_ofNat, map_one, Complex.conj_I]
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  norm_num

private lemma mPsiOut1_norm : star mPsiOut1 ⬝ᵥ mPsiOut1 = 1 := by
  rw [mPsiOut1, mDot_mVV_preserve, mPsiOut_norm]

private lemma mPsi_decomp_0 :
    mPsi = ((Real.sqrt 17 : ℂ) / 5) • mP0p + ((2 * (Real.sqrt 2 : ℂ)) / 5) • mP0m := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mP0p, mP0m,
      mPsi_entries.1, mPsi_entries.2.1, mPsi_entries.2.2.1, mPsi_entries.2.2.2]
  · field_simp [mSqrt17_ne]; ring
  · field_simp [mSqrt2_ne]; ring
  · field_simp [mSqrt2_ne]; ring
  · field_simp [mSqrt17_ne]; ring

private lemma mPsi_decomp_1 :
    mPsi = ((Real.sqrt 17 : ℂ) / 5) • mP1p + ((2 * (Real.sqrt 2 : ℂ)) / 5) • mP1m := by
  have h := congrArg (mVV *ᵥ ·) mPsi_decomp_0
  dsimp only at h
  rw [mVV_mulVec_psi, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h
  exact h

private lemma mPsiOut_decomp_0 :
    mPsiOut = ((Real.sqrt 17 : ℂ) / 5) • mUp + ((2 * (Real.sqrt 2 : ℂ)) / 5) • mUm := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mPsiOut, mUp, mUm]
  · field_simp [mSqrt17_ne]; ring
  · field_simp [mSqrt2_ne]; ring
  · field_simp [mSqrt2_ne]; ring
  · field_simp [mSqrt17_ne]; ring

private lemma mPsiOut1_decomp :
    mPsiOut1 = ((Real.sqrt 17 : ℂ) / 5) • mU1p + ((2 * (Real.sqrt 2 : ℂ)) / 5) • mU1m := by
  have h := congrArg (mVV *ᵥ ·) mPsiOut_decomp_0
  dsimp only at h
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h
  exact h

/-- Closed-form action of `miracleT` on `|v_+ v_+⟩ ⊗ e_m` for ALL 4 bus labels `m : Bus2`! -/
private def mOutMatter : Bus2 → (Path → ℂ)
  | (0, 0) => mPsiOut
  | (1, 1) => mPsiOut
  | (0, 1) => mPsiOut1
  | (1, 0) => mPsiOut1

private def mOutBus : Bus2 → (Bus2 → ℂ)
  | (0, 0) => mB0
  | (1, 1) => mB3
  | (0, 1) => mE (1, 0)
  | (1, 0) => mE (1, 1)

private lemma miracleT_mulVec_psi_e (m : Bus2) :
    miracleT *ᵥ mTens mPsi (mE m) = mTens (mOutMatter m) (mOutBus m) := by
  have hTensLin (c1 c2 : ℂ) (a1 a2 : Path → ℂ) (b : Bus2 → ℂ) :
      mTens (c1 • a1 + c2 • a2) b = c1 • mTens a1 b + c2 • mTens a2 b := by
    ext x; simp [mTens]; ring
  rcases m with ⟨q, b⟩
  fin_cases q <;> fin_cases b
  · rw [mPsi_decomp_0, hTensLin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change _ • (miracleT *ᵥ miracleU 0) + _ • (miracleT *ᵥ miracleU 4) = _
    rw [miracleT_mulVec_U 0, miracleT_mulVec_U 4]
    change _ • mTens mUp mB0 + _ • mTens mUm mB0 = mTens mPsiOut mB0
    rw [← hTensLin, ← mPsiOut_decomp_0]
  · rw [mPsi_decomp_0, hTensLin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change _ • (miracleT *ᵥ miracleU 2) + _ • (miracleT *ᵥ miracleU 6) = _
    rw [miracleT_mulVec_U 2, miracleT_mulVec_U 6]
    change _ • mTens mU1p (mE (1, 0)) + _ • mTens mU1m (mE (1, 0)) = mTens mPsiOut1 (mE (1, 0))
    rw [← hTensLin, ← mPsiOut1_decomp]
  · rw [mPsi_decomp_1, hTensLin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change _ • (miracleT *ᵥ miracleU 3) + _ • (miracleT *ᵥ miracleU 7) = _
    rw [miracleT_mulVec_U 3, miracleT_mulVec_U 7]
    change _ • mTens mU1p (mE (1, 1)) + _ • mTens mU1m (mE (1, 1)) = mTens mPsiOut1 (mE (1, 1))
    rw [← hTensLin, ← mPsiOut1_decomp]
  · rw [mPsi_decomp_1, hTensLin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change _ • (miracleT *ᵥ miracleU 1) + _ • (miracleT *ᵥ miracleU 5) = _
    rw [miracleT_mulVec_U 1, miracleT_mulVec_U 5]
    change _ • mTens mUp mB3 + _ • mTens mUm mB3 = mTens mPsiOut mB3
    rw [← hTensLin, ← mPsiOut_decomp_0]

/-- Exact formula for `matterBlock miracleT r i *ᵥ mPsi`! -/
private lemma miracleT_matterBlock_mulVec_psi (r i : Bus2) :
    matterBlock miracleT r i *ᵥ mPsi = mOutBus i r • mOutMatter i := by
  ext p
  have hE := congrFun (miracleT_mulVec_psi_e i) (p, r)
  have hL : (miracleT *ᵥ mTens mPsi (mE i)) (p, r) = (matterBlock miracleT r i *ᵥ mPsi) p := by
    simp only [Matrix.mulVec, dotProduct, mTens, mE, matterBlock, Matrix.submatrix_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hL] at hE
  simpa [mTens, mul_comm] using hE

private lemma mOutBus_dot (i j : Bus2) :
    star (mOutBus j) ⬝ᵥ mOutBus i = if i = j then 1 else 0 := by
  obtain ⟨hb0, hb3, he2, he3, hb03, hb02, hb0e3, hb32, hb3e3, he23⟩ := mBus_orthonorm
  rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
  fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
    simp [mOutBus, hb0, hb3, he2, he3, hb03, hb02, hb0e3, hb32, hb3e3, he23,
      mDot_symm_zero hb03, mDot_symm_zero hb02, mDot_symm_zero hb0e3,
      mDot_symm_zero hb32, mDot_symm_zero hb3e3, mDot_symm_zero he23]

private lemma miracleT_compressedEffect_entry (r a b : Bus2) :
    compressedEffect miracleOmega.matrix miracleT r a b =
      (star (mOutBus a r) * mOutBus b r) * (star (mOutMatter a) ⬝ᵥ mOutMatter b) := by
  have hTr : compressedEffect miracleOmega.matrix miracleT r a b =
      (matterBlock miracleT r b * miracleOmega.matrix * (matterBlock miracleT r a)ᴴ).trace := by
    have hInner (p q : Path) :
        (miracleTᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleT) (q, a) (p, b) =
          ∑ x : Path, star (miracleT (x, r) (q, a)) * miracleT (x, r) (p, b) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · intro y _ hy; exact Finset.sum_eq_zero fun m _ => by simp [hy]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · intro m _ hm
        have h0 : (∑ y : W2, star (miracleT y (q, a)) *
            ((if y.1 = x then (1 : ℂ) else 0) * if r = y.2 ∧ r = m then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun y _ => by
            have : ¬ (r = y.2 ∧ r = m) := fun h => hm h.2.symm
            rw [if_neg this, mul_zero, mul_zero]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ r)).elim
    simp only [compressedEffect]
    simp_rw [hInner, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      matterBlock, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hTr]
  have hMat : matterBlock miracleT r b * miracleOmega.matrix * (matterBlock miracleT r a)ᴴ =
      Matrix.vecMulVec (matterBlock miracleT r b *ᵥ mPsi)
        (star (matterBlock miracleT r a *ᵥ mPsi)) := by
    ext p q
    simp only [miracleOmega, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hMat, miracleT_matterBlock_mulVec_psi r b, miracleT_matterBlock_mulVec_psi r a]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, star_mul', dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private def miracleH : BusMat (Fin 2) :=
  Matrix.single (0, 0) (1, 1) (1 : ℂ) + Matrix.single (1, 1) (0, 0) (1 : ℂ)

private lemma miracleH_herm : miracleH.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [miracleH, Matrix.conjTranspose_apply]

private lemma miracleH_diag : ∀ i : Bus2, miracleH i i = 0 := by
  intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [miracleH]

private lemma miracleH_ne : miracleH ≠ 0 := by
  intro h0
  have hE := congrFun (congrFun h0 (0, 0)) (1, 1)
  simp [miracleH] at hE

/-- Exact kernel characterization of `miracleT`:
`InQuantumShadowKernel miracleOmega.matrix miracleT X ↔ (∀ i, X i i = 0) ∧ (miracleH * X).trace = 0`! -/
private lemma miracleT_kernel_iff (X : BusMat (Fin 2)) :
    InQuantumShadowKernel miracleOmega.matrix miracleT X ↔
      (∀ i : Bus2, X i i = 0) ∧ (miracleH * X).trace = 0 := by
  have hD0 : compressedEffect miracleOmega.matrix miracleT (0, 0) =
      Matrix.of fun a b =>
        if a = (0, 0) ∧ b = (0, 0) then (9 / 25 : ℂ)
        else if a = (1, 1) ∧ b = (1, 1) then (16 / 25 : ℂ)
        else if (a = (0, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 0)) then (-12 / 25 : ℂ)
        else 0 := by
    ext ⟨qa, ba⟩ ⟨qb, bb⟩
    rw [miracleT_compressedEffect_entry]
    fin_cases qa <;> fin_cases ba <;> fin_cases qb <;> fin_cases bb <;>
      simp [mOutBus, mOutMatter, mB0, mB3, mE, mPsiOut_norm, mPsiOut1_norm] <;> norm_num
  have hD1 : compressedEffect miracleOmega.matrix miracleT (0, 1) =
      Matrix.of fun a b =>
        if a = (0, 0) ∧ b = (0, 0) then (16 / 25 : ℂ)
        else if a = (1, 1) ∧ b = (1, 1) then (9 / 25 : ℂ)
        else if (a = (0, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 0)) then (12 / 25 : ℂ)
        else 0 := by
    ext ⟨qa, ba⟩ ⟨qb, bb⟩
    rw [miracleT_compressedEffect_entry]
    fin_cases qa <;> fin_cases ba <;> fin_cases qb <;> fin_cases bb <;>
      simp [mOutBus, mOutMatter, mB0, mB3, mE, mPsiOut_norm, mPsiOut1_norm] <;> norm_num
  have hD2 : compressedEffect miracleOmega.matrix miracleT (1, 0) =
      Matrix.single (0, 1) (0, 1) (1 : ℂ) := by
    ext ⟨qa, ba⟩ ⟨qb, bb⟩
    rw [miracleT_compressedEffect_entry]
    fin_cases qa <;> fin_cases ba <;> fin_cases qb <;> fin_cases bb <;>
      simp [mOutBus, mOutMatter, mB0, mB3, mE, mPsiOut_norm, mPsiOut1_norm]
  have hD3 : compressedEffect miracleOmega.matrix miracleT (1, 1) =
      Matrix.single (1, 0) (1, 0) (1 : ℂ) := by
    ext ⟨qa, ba⟩ ⟨qb, bb⟩
    rw [miracleT_compressedEffect_entry]
    fin_cases qa <;> fin_cases ba <;> fin_cases qb <;> fin_cases bb <;>
      simp [mOutBus, mOutMatter, mB0, mB3, mE, mPsiOut_norm, mPsiOut1_norm]
  have hTr0 : (compressedEffect miracleOmega.matrix miracleT (0, 0) * X).trace =
      (9 / 25 : ℂ) * X (0, 0) (0, 0) + (16 / 25 : ℂ) * X (1, 1) (1, 1) -
      (12 / 25 : ℂ) * (X (1, 1) (0, 0) + X (0, 0) (1, 1)) := by
    rw [hD0]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hTr1 : (compressedEffect miracleOmega.matrix miracleT (0, 1) * X).trace =
      (16 / 25 : ℂ) * X (0, 0) (0, 0) + (9 / 25 : ℂ) * X (1, 1) (1, 1) +
      (12 / 25 : ℂ) * (X (1, 1) (0, 0) + X (0, 0) (1, 1)) := by
    rw [hD1]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hTr2 : (compressedEffect miracleOmega.matrix miracleT (1, 0) * X).trace = X (0, 1) (0, 1) := by
    rw [hD2]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hTr3 : (compressedEffect miracleOmega.matrix miracleT (1, 1) * X).trace = X (1, 0) (1, 0) := by
    rw [hD3]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hO0 : (orderProj (B := Fin 2) 0 * X).trace = X (0, 0) (0, 0) + X (0, 1) (0, 1) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hO1 : (orderProj (B := Fin 2) 1 * X).trace = X (1, 0) (1, 0) + X (1, 1) (1, 1) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hTrH : (miracleH * X).trace = X (1, 1) (0, 0) + X (0, 0) (1, 1) := by
    simp [miracleH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  constructor
  · rintro ⟨hD, hO⟩
    have e0 := hD (0, 0); rw [hTr0] at e0
    have e1 := hD (0, 1); rw [hTr1] at e1
    have e2 := hD (1, 0); rw [hTr2] at e2
    have e3 := hD (1, 1); rw [hTr3] at e3
    have o0 := hO 0; rw [hO0] at o0
    have o1 := hO 1; rw [hO1] at o1
    have x00 : X (0, 0) (0, 0) = 0 := by linear_combination o0 - e2
    have x11 : X (1, 1) (1, 1) = 0 := by linear_combination o1 - e3
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b
      · exact x00
      · exact e2
      · exact e3
      · exact x11
    · rw [hTrH]
      linear_combination (25 / 12 : ℂ) * (e1 - (16 / 25 : ℂ) * x00 - (9 / 25 : ℂ) * x11)
  · rintro ⟨hDiag, hHX⟩
    rw [hTrH] at hHX
    have x00 := hDiag (0, 0); have x01 := hDiag (0, 1)
    have x10 := hDiag (1, 0); have x11 := hDiag (1, 1)
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hTr0, x00, x11, hHX]; ring
      · rw [hTr1, x00, x11, hHX]; ring
      · rw [hTr2, x01]
      · rw [hTr3, x10]
    · fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hO0, x00, x01, add_zero]
      · rw [hO1, x10, x11, add_zero]

/-- Exact 4-element abelian group `G = {1, miracleT, miracleD, miracleT * miracleD}`! -/
private def miracleG : Set (Gate (Fin 2)) :=
  {W | W = 1 ∨ W = miracleT ∨ W = miracleD ∨ W = miracleT * miracleD}

private lemma miracleT_conj_entry (X : BusMat (Fin 2)) (p q : Path) (r : Bus2) :
    (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) (p, r) (q, r) =
      ∑ i : Bus2, ∑ j : Bus2,
        X i j * (mOutBus i r * star (mOutBus j r)) * (mOutMatter i p * star (mOutMatter j q)) := by
  have hExpand : (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) (p, r) (q, r) =
      ∑ i : Bus2, ∑ j : Bus2,
        X i j * ((matterBlock miracleT r i *ᵥ mPsi) p * star ((matterBlock miracleT r j *ᵥ mPsi) q)) := by
    simp only [miracleOmega, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, matterBlock,
      Matrix.submatrix_apply, star_sum, star_mul']
    have hL :
        (∑ x : W2, (∑ y : W2, miracleT (p, r) y * (mPsi y.1 * star (mPsi x.1) * X y.2 x.2)) *
          star (miracleT (q, r) x)) =
        ∑ i : Bus2, ∑ j : Bus2, ∑ y : Path, ∑ x : Path,
          miracleT (p, r) (y, i) * (mPsi y * star (mPsi x) * X i j) * star (miracleT (q, r) (x, j)) := by
      rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext x; arg 2; ext j
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        arg 2; ext y; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
        arg 2; ext y; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hL]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hR :
        X i j * ((∑ y : Path, miracleT (p, r) (y, i) * mPsi y) *
          ∑ x : Path, star (miracleT (q, r) (x, j)) * star (mPsi x)) =
        ∑ y : Path, ∑ x : Path,
          X i j * (miracleT (p, r) (y, i) * mPsi y * (star (miracleT (q, r) (x, j)) * star (mPsi x))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hR]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hExpand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [miracleT_matterBlock_mulVec_psi r i, miracleT_matterBlock_mulVec_psi r j]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring

private lemma miracleT_ann (X : BusMat (Fin 2))
    (hX : InQuantumShadowKernel miracleOmega.matrix miracleT X) :
    partialTraceRight (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) = 0 ∧
      ∀ r : Bus2, (compressedEffect miracleOmega.matrix miracleT r * X).trace = 0 := by
  refine ⟨?_, hX.1⟩
  have hDiag : ∀ i : Bus2, X i i = 0 := ((miracleT_kernel_iff X).mp hX).1
  ext p q
  simp only [partialTraceRight, Matrix.zero_apply]
  simp_rw [miracleT_conj_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hFactor :
      (∑ r : Bus2, X i j * (mOutBus i r * star (mOutBus j r)) * (mOutMatter i p * star (mOutMatter j q))) =
      X i j * (star (mOutBus j) ⬝ᵥ mOutBus i) * (mOutMatter i p * star (mOutMatter j q)) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hFactor, mOutBus_dot i j]
  by_cases hij : i = j
  · subst hij; rw [hDiag i, zero_mul, zero_mul]
  · rw [if_neg hij, mul_zero, zero_mul]

private lemma miracleD_mul_T_ann (X : BusMat (Fin 2))
    (hX : InQuantumShadowKernel miracleOmega.matrix miracleT X) :
    partialTraceRight ((miracleT * miracleD) * (miracleOmega.matrix ⊗ₖ X) * (miracleT * miracleD)ᴴ) = 0 ∧
      ∀ r : Bus2, (compressedEffect miracleOmega.matrix (miracleT * miracleD) r * X).trace = 0 := by
  rw [miracleT_comm_D]
  have hD : miracleD = busControlledLocal (fun r => mL r.1) (fun r => mL r.1) := by
    ext ⟨p1, r1⟩ ⟨p2, r2⟩
    simp only [miracleD, sharedTemporalOp, busControlledLocal_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
    rw [Fin.sum_univ_two]
    by_cases hr : r1 = r2
    · subst hr; rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0]
    · simp [hr]
  have hDT_comp (r : Bus2) :
      compressedEffect miracleOmega.matrix (miracleD * miracleT) r =
        compressedEffect miracleOmega.matrix miracleT r := by
    ext a b
    simp only [compressedEffect]
    have hMid : (miracleD * miracleT)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * (miracleD * miracleT) =
        miracleTᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleT := by
      rw [Matrix.conjTranspose_mul]
      have hComm : miracleDᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleD =
          (1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ) := by
        rw [hD, busControlledLocal_conjTranspose]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
        · simp only [busControlledLocal_apply, ite_true]
          have hIn (x : Path) :
              (∑ z : W2, busControlledLocal (fun r => (mL r.1)ᴴ) (fun r => (mL r.1)ᴴ) (p1, m1) z *
                ((if z.1 = x then (1 : ℂ) else 0) * if r = z.2 ∧ r = m2 then 1 else 0)) =
              if r = m1 ∧ r = m2 then ((mL m1.1)ᴴ ⊗ₖ (mL m1.1)ᴴ) p1 x else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
            · simp only [busControlledLocal_apply, ite_true]
              by_cases hrm : r = m1 ∧ r = m2
              · simp only [hrm]
                rw [Finset.sum_eq_single x]
                · simp
                · intro y _ hy; simp [hy]
                · intro h; exact (h (Finset.mem_univ x)).elim
              · simp only [hrm, ite_false, mul_zero, Finset.sum_const_zero]
            · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [busControlledLocal_apply, Ne.symm hk]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          simp_rw [hIn]
          by_cases hrm : r = m1 ∧ r = m2
          · rcases hrm with ⟨rfl, rfl⟩
            simp only [and_self, ite_true, mul_one]
            have hK := congrFun (congrFun (Matrix.mul_kronecker_mul (mL r.1)ᴴ (mL r.1) (mL r.1)ᴴ (mL r.1)).symm p1) p2
            rw [(mL_unit r.1).1, Matrix.one_kronecker_one, Matrix.one_apply] at hK
            simpa only [Matrix.mul_apply] using hK
          · simp [hrm]
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [busControlledLocal_apply, hk]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      calc miracleTᴴ * miracleDᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * (miracleD * miracleT)
          = miracleTᴴ * (miracleDᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleD) * miracleT := by
              simp only [Matrix.mul_assoc]
        _ = miracleTᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleT := by rw [hComm]
    rw [hMid]
  refine ⟨?_, fun r => by rw [hDT_comp r]; exact hX.1 r⟩
  have hAssoc : (miracleD * miracleT) * (miracleOmega.matrix ⊗ₖ X) * (miracleD * miracleT)ᴴ =
      busControlledLocal (fun r => mL r.1) (fun r => mL r.1) *
        (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) *
        (busControlledLocal (fun r => mL r.1) (fun r => mL r.1))ᴴ := by
    rw [hD, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hAssoc, partialTraceRight_busControlledLocal_conj, Fintype.sum_prod_type, Fin.sum_univ_two]
  -- Both order-0 sum and order-1 sum of `miracleT * (ω ⊗ X) * miracleTᴴ` vanish individually!
  have hDiag : ∀ i : Bus2, X i i = 0 := ((miracleT_kernel_iff X).mp hX).1
  have hOrderZero (c : Qubit) :
      (∑ b : Fin 2, matterBlock (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) (c, b) (c, b)) = 0 := by
    ext p q
    simp only [Matrix.sum_apply, matterBlock, Matrix.submatrix_apply, Matrix.zero_apply]
    simp_rw [miracleT_conj_entry]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hDiag i]
    · have hSliceOrth : (∑ b : Fin 2, mOutBus i (c, b) * star (mOutBus j (c, b))) = 0 := by
        rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
        fin_cases c <;> fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
          first
          | exact (hij rfl).elim
          | (simp [Fin.sum_univ_two, mOutBus, mB0, mB3, mE, map_ofNat]; try norm_num)
      have hPull : (∑ b : Fin 2, X i j * (mOutBus i (c, b) * star (mOutBus j (c, b))) *
          (mOutMatter i p * star (mOutMatter j q))) =
          X i j * (∑ b : Fin 2, mOutBus i (c, b) * star (mOutBus j (c, b))) *
          (mOutMatter i p * star (mOutMatter j q)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      rw [hPull, hSliceOrth, mul_zero, zero_mul]
  have hSide (c : Qubit) :
      (∑ b : Fin 2, (mL c ⊗ₖ mL c) *
        matterBlock (miracleT * (miracleOmega.matrix ⊗ₖ X) * miracleTᴴ) (c, b) (c, b) *
        (mL c ⊗ₖ mL c)ᴴ) = 0 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hOrderZero c, Matrix.mul_zero, Matrix.zero_mul]
  rw [hSide 0, hSide 1, add_zero]

/-- **Complete, Machine-Checked `QuantumContext (Fin 2)` Inhabitant (`miracleCtx`)!** -/
def miracleCtx : QuantumContext (Fin 2) where
  ω := miracleOmega
  hSep := miracleOmega_sep
  LA := mL
  LB := mL
  hLA_unit := mL_unit
  hLB_unit := mL_unit
  hLA_sim := ⟨mU345, mU345_unit.1, mU345_unit.2, rfl⟩
  hLB_sim := ⟨mU345, mU345_unit.1, mU345_unit.2, rfl⟩
  hTO_not_prop := ⟨mL_not_prop, mL_not_prop⟩
  hTO_not_same_ray_A := miracle_not_same_ray_core
  hTO_not_same_ray_B := fun σ v hσ hω hSame => by
    -- Exact `A ↔ B` symmetry of `miracleOmega`:
    have hSwap : miracleOmega.matrix = ∑ i : Qubit, Matrix.vecMulVec (v i) (star (v i)) ⊗ₖ σ i := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have h1 := congrFun (congrFun hω (b1, a1)) (b2, a2)
      have hSymm : miracleOmega.matrix (b1, a1) (b2, a2) = miracleOmega.matrix (a1, b1) (a2, b2) := by
        change (Matrix.vecMulVec mPsi (star mPsi)) (b1, a1) (b2, a2) =
          (Matrix.vecMulVec mPsi (star mPsi)) (a1, b1) (a2, b2)
        rw [mOmegaMat_eq_kron]
        simp only [Matrix.kroneckerMap_apply]; ring
      rw [hSymm] at h1
      simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm] using h1
    exact miracle_not_same_ray_core v σ hσ hSwap hSame
  G := miracleG
  hG_unit := by
    rintro W (rfl | rfl | rfl | rfl)
    · simp
    · rw [miracleT_herm]; exact ⟨miracleT_sq, miracleT_sq⟩
    · rw [miracleD_herm]; exact ⟨miracleD_sq, miracleD_sq⟩
    · rw [Matrix.conjTranspose_mul, miracleD_herm, miracleT_herm]
      constructor
      · calc miracleD * miracleT * (miracleT * miracleD)
            = miracleD * (miracleT * miracleT) * miracleD := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [miracleT_sq, Matrix.mul_one, miracleD_sq]
      · calc miracleT * miracleD * (miracleD * miracleT)
            = miracleT * (miracleD * miracleD) * miracleT := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [miracleD_sq, Matrix.mul_one, miracleT_sq]
  hG_one := Or.inl rfl
  hG_mul := by
    rintro W1 (rfl | rfl | rfl | rfl) W2 (rfl | rfl | rfl | rfl)
    · exact Or.inl (Matrix.one_mul 1)
    · exact Or.inr (Or.inl (Matrix.one_mul _))
    · exact Or.inr (Or.inr (Or.inl (Matrix.one_mul _)))
    · exact Or.inr (Or.inr (Or.inr (Matrix.one_mul _)))
    · exact Or.inr (Or.inl (Matrix.mul_one _))
    · exact Or.inl miracleT_sq
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [← Matrix.mul_assoc, miracleT_sq, Matrix.one_mul])))
    · exact Or.inr (Or.inr (Or.inl (Matrix.mul_one _)))
    · exact Or.inr (Or.inr (Or.inr miracleT_comm_D.symm))
    · exact Or.inl miracleD_sq
    · exact Or.inr (Or.inl (by rw [← Matrix.mul_assoc, ← miracleT_comm_D, Matrix.mul_assoc, miracleD_sq, Matrix.mul_one]))
    · exact Or.inr (Or.inr (Or.inr (Matrix.mul_one _)))
    · exact Or.inr (Or.inr (Or.inl (by rw [Matrix.mul_assoc, ← miracleT_comm_D, ← Matrix.mul_assoc, miracleT_sq, Matrix.one_mul])))
    · exact Or.inr (Or.inl (by rw [Matrix.mul_assoc, miracleD_sq, Matrix.mul_one]))
    · exact Or.inl (by
        calc miracleT * miracleD * (miracleT * miracleD)
            = miracleT * (miracleD * miracleT) * miracleD := by simp only [Matrix.mul_assoc]
          _ = (miracleT * miracleT) * (miracleD * miracleD) := by rw [← miracleT_comm_D]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [miracleT_sq, miracleD_sq, Matrix.one_mul])
  hG_adj := by
    rintro W (rfl | rfl | rfl | rfl)
    · exact Or.inl Matrix.conjTranspose_one
    · exact Or.inr (Or.inl miracleT_herm)
    · exact Or.inr (Or.inr (Or.inl miracleD_herm))
    · exact Or.inr (Or.inr (Or.inr (by rw [Matrix.conjTranspose_mul, miracleD_herm, miracleT_herm, ← miracleT_comm_D])))
  hD_mem := Or.inr (Or.inr (Or.inl rfl))
  T := miracleT
  hT_mem := Or.inr (Or.inl rfl)
  hAnn := by
    rintro W (rfl | rfl | rfl | rfl) X hX
    · have hDiag : ∀ i : Bus2, X i i = 0 := ((miracleT_kernel_iff X).mp hX).1
      refine ⟨?_, fun r => ?_⟩
      · ext p q
        simp only [partialTraceRight, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Matrix.kroneckerMap_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun r _ => by rw [hDiag r, mul_zero]
      · have hC : compressedEffect miracleOmega.matrix (1 : Gate (Fin 2)) r =
            Matrix.single r r (1 : ℂ) := by
          ext a b
          simp only [compressedEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
          by_cases hr : r = a ∧ r = b
          · rcases hr with ⟨rfl, rfl⟩
            simp only [and_self, ite_true, mul_one]
            have h1 : (∑ p : Path, ∑ q : Path, miracleOmega.matrix p q * if q = p then (1 : ℂ) else 0) =
                miracleOmega.matrix.trace := by
              simp only [Matrix.trace, Matrix.diag_apply]
              refine Finset.sum_congr rfl fun p _ => by
                rw [Finset.sum_eq_single p]
                · simp
                · intro q _ hqp; simp [hqp]
                · intro h; exact (h (Finset.mem_univ p)).elim
            rw [h1, miracleOmega.trace_one]
          · simp only [hr, ite_false, mul_zero, Finset.sum_const_zero]
        rw [hC]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · simp [hDiag r]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ r)).elim
    · exact miracleT_ann X hX
    · have hDiag : ∀ i : Bus2, X i i = 0 := ((miracleT_kernel_iff X).mp hX).1
      have hD : miracleD = busControlledLocal (fun r => mL r.1) (fun r => mL r.1) := by
        ext ⟨p1, r1⟩ ⟨p2, r2⟩
        simp only [miracleD, sharedTemporalOp, busControlledLocal_apply, Matrix.sum_apply,
          Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
        rw [Fin.sum_univ_two]
        by_cases hr : r1 = r2
        · subst hr; rcases qubit_eq_zero_or_one_c1 r1.1 with h0 | h0 <;> simp [h0]
        · simp [hr]
      refine ⟨?_, fun r => ?_⟩
      · rw [hD, partialTraceRight_busControlledLocal_conj]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hBlk : matterBlock (miracleOmega.matrix ⊗ₖ X) r r = 0 := by
          ext p q; simp [matterBlock, Matrix.kroneckerMap_apply, hDiag r]
        rw [hBlk, Matrix.mul_zero, Matrix.zero_mul]
      · have hC : compressedEffect miracleOmega.matrix miracleD r = Matrix.single r r (1 : ℂ) := by
          ext a b
          have hComm : miracleDᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * miracleD =
              (1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ) := by
            rw [hD, busControlledLocal_conjTranspose]
            ext ⟨p1, m1⟩ ⟨p2, m2⟩
            simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
            · simp only [busControlledLocal_apply, ite_true]
              have hIn (x : Path) :
                  (∑ z : W2, busControlledLocal (fun r => (mL r.1)ᴴ) (fun r => (mL r.1)ᴴ) (p1, m1) z *
                    ((if z.1 = x then (1 : ℂ) else 0) * if r = z.2 ∧ r = m2 then 1 else 0)) =
                  if r = m1 ∧ r = m2 then ((mL m1.1)ᴴ ⊗ₖ (mL m1.1)ᴴ) p1 x else 0 := by
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
                · simp only [busControlledLocal_apply, ite_true]
                  by_cases hrm : r = m1 ∧ r = m2
                  · simp only [hrm]
                    rw [Finset.sum_eq_single x]
                    · simp
                    · intro y _ hy; simp [hy]
                    · intro h; exact (h (Finset.mem_univ x)).elim
                  · simp only [hrm, ite_false, mul_zero, Finset.sum_const_zero]
                · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [busControlledLocal_apply, Ne.symm hk]
                · intro h; exact (h (Finset.mem_univ m1)).elim
              simp_rw [hIn]
              by_cases hrm : r = m1 ∧ r = m2
              · rcases hrm with ⟨rfl, rfl⟩
                simp only [and_self, ite_true, mul_one]
                have hK := congrFun (congrFun (Matrix.mul_kronecker_mul (mL r.1)ᴴ (mL r.1) (mL r.1)ᴴ (mL r.1)).symm p1) p2
                rw [(mL_unit r.1).1, Matrix.one_kronecker_one, Matrix.one_apply] at hK
                simpa only [Matrix.mul_apply] using hK
              · simp [hrm]
            · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [busControlledLocal_apply, hk]
            · intro h; exact (h (Finset.mem_univ m2)).elim
          simp only [compressedEffect, hComm, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
          by_cases hr : r = a ∧ r = b
          · rcases hr with ⟨rfl, rfl⟩
            simp only [and_self, ite_true, mul_one]
            have h1 : (∑ p : Path, ∑ q : Path, miracleOmega.matrix p q * if q = p then (1 : ℂ) else 0) =
                miracleOmega.matrix.trace := by
              simp only [Matrix.trace, Matrix.diag_apply]
              refine Finset.sum_congr rfl fun p _ => by
                rw [Finset.sum_eq_single p]
                · simp
                · intro q _ hqp; simp [hqp]
                · intro h; exact (h (Finset.mem_univ p)).elim
            rw [h1, miracleOmega.trace_one]
          · simp only [hr, ite_false, mul_zero, Finset.sum_const_zero]
        rw [hC]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · simp [hDiag r]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ r)).elim
    · exact miracleD_mul_T_ann X hX

private def miracleF : Bus2 → ℂ
  | (0, 0) => 1
  | (0, 1) => -1
  | (1, 0) => -1
  | (1, 1) => 1

/-- Exact reached-comparison verification `reachedOrderReflection miracleCtx * (ω ⊗ 1) = ω ⊗ diag(f)`. -/
private lemma miracle_hCompare :
    reachedOrderReflection miracleCtx * (miracleCtx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      ((1 : Matter) * miracleCtx.ω.matrix) ⊗ₖ Matrix.diagonal miracleF := by
  have hZmul (m : Bus2) :
      outputOrderSign (M := Bus2) Prod.fst *ᵥ (miracleT *ᵥ mTens mPsi (mE m)) =
      miracleF m • (miracleT *ᵥ mTens mPsi (mE m)) := by
    rw [miracleT_mulVec_psi_e m]
    ext ⟨p, r⟩
    simp only [outputOrderSign, Matrix.mulVec_diagonal, mTens, Pi.smul_apply, smul_eq_mul]
    rcases m with ⟨qm, bm⟩; rcases r with ⟨qr, br⟩
    fin_cases qm <;> fin_cases bm <;> fin_cases qr <;> fin_cases br <;>
      simp [miracleF, mOutBus, mB0, mB3, mE]
  have hReflVec (m : Bus2) :
      reachedOrderReflection miracleCtx *ᵥ mTens mPsi (mE m) =
      miracleF m • mTens mPsi (mE m) := by
    change (miracleTᴴ * outputOrderSign (M := Bus2) Prod.fst * miracleT) *ᵥ mTens mPsi (mE m) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZmul m, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, miracleT_herm, miracleT_sq, Matrix.one_mulVec]
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  have hL : (reachedOrderReflection miracleCtx * (miracleCtx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))))
      (p1, r1) (p2, r2) =
      (reachedOrderReflection miracleCtx *ᵥ mTens mPsi (mE r2)) (p1, r1) * star (mPsi p2) := by
    simp only [Matrix.mul_apply, miracleCtx, miracleOmega, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, mTens, mE, Pi.star_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r2]
    · simp only [ite_true, mul_one]
      symm
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r2]
      · simp only [ite_true, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
      · intro h; exact (h (Finset.mem_univ r2)).elim
    · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
    · intro h; exact (h (Finset.mem_univ r2)).elim
  rw [hL, hReflVec r2]
  simp only [Pi.smul_apply, smul_eq_mul, mTens, mE, Matrix.one_mul, miracleCtx, miracleOmega,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Pi.star_apply]
  by_cases h : r1 = r2
  · subst h; simp; ring
  · simp [h]

/-- Complete `StrictIIContextData miracleCtx` inhabitant! -/
def miracleData : StrictIIContextData miracleCtx where
  H := miracleH
  hH := miracleH_herm
  hd := miracleH_diag
  hn := miracleH_ne
  hk := miracleT_kernel_iff
  f := miracleF
  hf := fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [miracleF]
  hOppBus := fun b => by fin_cases b <;> simp [miracleF]
  Ktilde := 1
  hKh := Matrix.isHermitian_one
  hKsq := Matrix.one_mul 1
  hComm := Commute.one_left _
  hCompare := miracle_hCompare

/-- `miracleCtx` and `miracleData` literally inhabit `IICell_C1_SCALAR_K_ONE_SIGN_H`! -/
theorem miracle_mem_cell1 : IICell_C1_SCALAR_K_ONE_SIGN_H miracleCtx miracleData := by
  refine ⟨⟨1, Or.inl rfl, by simp [miracleData]⟩, ?_⟩
  rintro ⟨_, hNeg⟩
  apply hNeg
  ext ⟨⟨q1, b1⟩, h1⟩ ⟨⟨q2, b2⟩, h2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [sectorH, miracleData, miracleH, miracleF] at h1 h2 ⊢ <;> norm_num at h1

/-- Concrete unit sector vector `z₀ = e_{(0,0)}` (supported in `f = +1` sector!). -/
def miracleZ0 : Bus2 → ℂ := mE (0, 0)

/-- Exact terminal matter output on `z₀ = e_{(0,0)}`: pure entangled `|ψ_out⟩⟨ψ_out|`! -/
theorem miracle_terminalMatter_z0 :
    terminalMatter miracleCtx (Matrix.vecMulVec miracleZ0 (star miracleZ0)) =
      Matrix.vecMulVec mPsiOut (star mPsiOut) := by
  ext p q
  simp only [terminalMatter, partialTraceRight, miracleCtx]
  have hTerm (r : Bus2) :
      (miracleT * (miracleOmega.matrix ⊗ₖ Matrix.vecMulVec miracleZ0 (star miracleZ0)) * miracleTᴴ) (p, r) (q, r) =
      (mB0 r * star (mB0 r)) * (mPsiOut p * star (mPsiOut q)) := by
    have hMat : (miracleT * (miracleOmega.matrix ⊗ₖ Matrix.vecMulVec miracleZ0 (star miracleZ0)) * miracleTᴴ) (p, r) (q, r) =
        (matterBlock miracleT r (0, 0) *ᵥ mPsi) p * star ((matterBlock miracleT r (0, 0) *ᵥ mPsi) q) := by
      simp only [miracleOmega, miracleZ0, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, mE, Matrix.mulVec,
        dotProduct, matterBlock, Matrix.submatrix_apply, star_sum, star_mul']
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (0, 0)]
      · simp only [ite_true, star_one, mul_one]
        have hIn (x : Path) :
            (∑ y : W2, miracleT (p, r) y * (mPsi y.1 * star (mPsi x) * if y.2 = (0, 0) then (1 : ℂ) else 0)) =
            (∑ y : Path, miracleT (p, r) (y, (0, 0)) * mPsi y) * star (mPsi x) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (0, 0)]
          · simp only [ite_true, mul_one, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
          · intro m _ hm; exact Finset.sum_eq_zero fun y _ => by simp [hm]
          · intro h; exact (h (Finset.mem_univ (0, 0))).elim
        simp_rw [hIn, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
      · intro h; exact (h (Finset.mem_univ (0, 0))).elim
    rw [hMat, miracleT_matterBlock_mulVec_psi r (0, 0)]
    simp only [mOutBus, mOutMatter, Pi.smul_apply, smul_eq_mul, star_mul']; ring
  simp_rw [hTerm, ← Finset.sum_mul]
  have hB0norm : (∑ r : Bus2, mB0 r * star (mB0 r)) = 1 := by
    have h1 := mBus_orthonorm.1
    simp only [dotProduct, Pi.star_apply] at h1
    calc (∑ r : Bus2, mB0 r * star (mB0 r)) = ∑ r : Bus2, star (mB0 r) * mB0 r :=
          Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = 1 := h1
  rw [hB0norm, one_mul]
  rfl

/-- Exact negative PT witness vector `w = (4, 5i, 5i, 4)` with Rayleigh quotient `-8/25`! -/
private def mNegVec : Path → ℂ
  | (0, 0) => 4
  | (0, 1) => 5 * Complex.I
  | (1, 0) => 5 * Complex.I
  | (1, 1) => 4

private lemma mNegVec_normSq : ∑ p : Path, Complex.normSq (mNegVec p) = 82 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mNegVec, Complex.normSq_ofNat, Complex.normSq_mul, Complex.normSq_I]
  norm_num

private lemma miracle_PT_rayleigh :
    star mNegVec ⬝ᵥ
      (Classification.partialTranspose (Matrix.vecMulVec mPsiOut (star mPsiOut)) *ᵥ mNegVec) =
      (-656 / 25 : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Classification.partialTranspose, Matrix.vecMulVec_apply,
    Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mNegVec, mPsiOut,
    Complex.star_def, map_div₀, map_neg, map_mul, map_ofNat, map_one, Complex.conj_I]
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  norm_num

/-- **MAIN OBSTRUCTION THEOREM (`exists_cell1_quantumContext_entangled_neg_schur_countermodel`):**
Exhibits an exact `ℚ(i)` inhabitant `(miracleCtx, miracleData, miracleZ0)` of
`IICell_C1_SCALAR_K_ONE_SIGN_H` whose terminal matter state on `z₀ = e_{(0,0)}` simultaneously:
1. FAILS `reachedOrderSchurForm.PosSemidef` at literal `η = 11/1000`,
2. FAILS `IsPPT` (`¬ (partialTranspose (terminalMatter ...)).PosSemidef`), AND
3. EXCEEDS the literal `1/100 + 1/1000` entanglement threshold (`1/100 + 1/1000 < negativity`,
   with proved `8/25 ≤ negativity`)! -/
theorem exists_cell1_quantumContext_entangled_neg_schur_countermodel :
    ∃ (ctx : QuantumContext (Fin 2)) (d : StrictIIContextData ctx) (z : Bus2 → ℂ),
      IICell_C1_SCALAR_K_ONE_SIGN_H ctx d ∧
      (∀ i : Bus2, d.f i ≠ 1 → z i = 0) ∧
      (∑ i : Bus2, star (z i) * z i = 1) ∧
      ¬ (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef ∧
      ¬ (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef ∧
      (1 / 100 : ℝ) + 1 / 1000 <
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) := by
  refine ⟨miracleCtx, miracleData, miracleZ0, miracle_mem_cell1, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨q, b⟩ hne; fin_cases q <;> fin_cases b <;> simp [miracleData, miracleF, miracleZ0, mE] at hne ⊢
  · simp [miracleZ0, mE]
  · -- `¬ reachedOrderSchurForm.PosSemidef` via exact single-`z` equivalence from Module #193!
    intro hSchur
    have hPSD := (terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm
      miracleCtx miracleData.f miracleData.hf miracleData.Ktilde miracleData.hKh miracleData.hKsq
      miracleData.hComm miracleData.hCompare 1 (Or.inl rfl) miracleZ0
      (fun ⟨q, b⟩ hne => by fin_cases q <;> fin_cases b <;> simp [miracleData, miracleF, miracleZ0, mE] at hne ⊢)).mpr hSchur
    have hNN := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 mNegVec)).1
    change (0 : ℝ) ≤ (star mNegVec ⬝ᵥ
      ((Classification.partialTranspose
          (terminalMatter miracleCtx (Matrix.vecMulVec miracleZ0 (star miracleZ0))) +
        (11 / 1000 : ℂ) • (1 : Matter)) *ᵥ mNegVec)).re at hNN
    have hDotW : star mNegVec ⬝ᵥ mNegVec = (82 : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mNegVec,
        Complex.star_def, map_mul, map_ofNat, Complex.conj_I]
      ring_nf
      rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
      norm_num
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hDotW, miracle_terminalMatter_z0,
      miracle_PT_rayleigh] at hNN
    norm_num at hNN
  · -- `¬ IsPPT`
    intro hPPT
    rw [miracle_terminalMatter_z0] at hPPT
    have hNN := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPPT).2 mNegVec)).1
    rw [miracle_PT_rayleigh] at hNN
    norm_num at hNN
  · -- `1/100 + 1/1000 < negativity`!
    rw [miracle_terminalMatter_z0]
    have hHerm : (Classification.partialTranspose (Matrix.vecMulVec mPsiOut (star mPsiOut))).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Classification.partialTranspose, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hTr : (Classification.partialTranspose (Matrix.vecMulVec mPsiOut (star mPsiOut))).trace = 1 := by
      rw [partialTranspose_trace]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have h1 := mPsiOut_norm
      simp only [dotProduct, Pi.star_apply] at h1
      calc (∑ p : Path, mPsiOut p * star (mPsiOut p)) = ∑ p : Path, star (mPsiOut p) * mPsiOut p :=
            Finset.sum_congr rfl fun p _ => mul_comm _ _
        _ = 1 := h1
    have hLow := neg_rayleigh_le_negativity _ hHerm hTr mNegVec (by rw [mNegVec_normSq]; norm_num)
    rw [miracle_PT_rayleigh, mNegVec_normSq] at hLow
    norm_num at hLow
    linarith

/-- **EXACT REPAIR WITNESS (`miracle_killed_by_DA`):**
Adding the sitewise clock arm `DA = sharedTemporalOp miracleCtx.LA (fun _ => 1)` to ANY
`QuantumContext (Fin 2)` carrying `(miracleOmega, mL, mL, miracleT)` IMMEDIATELY yields `False`!
(Witness: `D_{(1,1)}(miracleT * DA)_{(0,1), (0,0)} = -96/425 ≠ 0` on `E_{(0,0), (0,1)} ∈ Ker_T`!) -/
theorem miracle_killed_by_DA (ctx : QuantumContext (Fin 2))
    (hω : ctx.ω = miracleOmega) (hLA : ctx.LA = mL) (hT : ctx.T = miracleT)
    (hDA : sharedTemporalOp (B := Fin 2) ctx.LA (fun _ => 1) ∈ ctx.G) :
    False := by
  have hE01_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (0, 0) (0, 1) (1 : ℂ)) := by
    rw [hω, hT, miracleT_kernel_iff]
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b <;> simp
    · simp [miracleH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  let DA : Gate (Fin 2) := sharedTemporalOp (B := Fin 2) mL (fun _ => 1)
  have hTDA_mem : miracleT * DA ∈ ctx.G := by
    rw [← hT]
    have hDA' : DA ∈ ctx.G := by simpa [DA, hLA] using hDA
    exact ctx.hG_mul _ ctx.hT_mem _ hDA'
  have hPop := (ctx.hAnn (miracleT * DA) hTDA_mem _ hE01_ker).2 (1, 1)
  -- Simplify `Tr(D_{(1,1)}(T*DA) * E_{(0,0),(0,1)}) = D_{(1,1)}(T*DA)_{(0,1), (0,0)} = 0`!
  have hEntry0 : compressedEffect miracleOmega.matrix (miracleT * DA) (1, 1) (0, 1) (0, 0) = 0 := by
    rw [hω] at hPop
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply] at hPop
    rw [Finset.sum_eq_single (0, 1)] at hPop
    · rw [Finset.sum_eq_single (0, 0)] at hPop
      · simpa using hPop
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ (0, 0))).elim
    · intro k _ hk; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ (0, 1))).elim
  -- Now evaluate `D_{(1,1)}(T*DA)_{(0,1), (0,0)} = ⟨(T*DA)_{(1,1),(0,1)} ψ | (T*DA)_{(1,1),(0,0)} ψ⟩ = -96/425 ≠ 0`!
  let wDA : Path → ℂ := (mZ ⊗ₖ (1 : QMat)) *ᵥ mPsi
  have hwDA_entries :
      wDA (0, 0) = (4 / 5 : ℂ) ∧ wDA (0, 1) = (2 / 5 : ℂ) ∧
      wDA (1, 0) = (-2 / 5 : ℂ) ∧ wDA (1, 1) = (-1 / 5 : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [wDA, mZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        mPsi_entries.1, mPsi_entries.2.1, mPsi_entries.2.2.1, mPsi_entries.2.2.2]; try norm_num)
  have hwDA_decomp :
      wDA = (3 / (Real.sqrt 17 : ℂ)) • mP0p +
        ((-8 / 5 : ℂ) / (Real.sqrt 17 : ℂ)) • mUp +
        ((4 * Complex.I / 5 : ℂ) / (Real.sqrt 2 : ℂ)) • mUm := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mP0p, mUp, mUm,
        hwDA_entries.1, hwDA_entries.2.1, hwDA_entries.2.2.1, hwDA_entries.2.2.2]
    · field_simp [mSqrt17_ne]; rw [mSqrt17_pow2]; norm_num
    · field_simp [mSqrt2_ne]; rw [mSqrt2_pow2, show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    · field_simp [mSqrt2_ne]; rw [mSqrt2_pow2, show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    · field_simp [mSqrt17_ne]; rw [mSqrt17_pow2]; norm_num
  have hE0_b : mE (0, 0) = (3 / 5 : ℂ) • mB0 + (-4 / 5 : ℂ) • mB3 := by
    ext ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [mE, mB0, mB3] <;> norm_num
  have hE1_b : mE (0, 1) = (4 / 5 : ℂ) • mB0 + (3 / 5 : ℂ) • mB3 := by
    ext ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [mE, mB0, mB3] <;> norm_num
  have hTensL3 (c1 c2 c3 : ℂ) (a1 a2 a3 : Path → ℂ) (b : Bus2 → ℂ) :
      mTens (c1 • a1 + c2 • a2 + c3 • a3) b =
      c1 • mTens a1 b + c2 • mTens a2 b + c3 • mTens a3 b := by
    ext x; simp [mTens]; ring
  have hTensR2 (a : Path → ℂ) (c1 c2 : ℂ) (b1 b2 : Bus2 → ℂ) :
      mTens a (c1 • b1 + c2 • b2) = c1 • mTens a b1 + c2 • mTens a b2 := by
    ext x; simp [mTens]; ring
  have hDA_e (b : Fin 2) : DA *ᵥ mTens mPsi (mE (0, b)) = mTens wDA (mE (0, b)) := by
    ext ⟨p, r⟩
    simp only [DA, Matrix.mulVec, dotProduct, sharedTemporalOp, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, mTens, mE]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (0, b)]
    · by_cases hr : r = (0, b)
      · subst hr
        simp only [ite_true, mul_one, Fin.sum_univ_two, zero_ne_one, ite_false, mul_zero, add_zero]
        rfl
      · simp [hr]
    · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
    · intro h; exact (h (Finset.mem_univ (0, b))).elim
  have hT_e0 : miracleT *ᵥ mTens wDA (mE (0, 0)) =
      (3 / (Real.sqrt 17 : ℂ)) • mTens mUp mB0 +
      ((-8 / 5 : ℂ) / (Real.sqrt 17 : ℂ)) • ((3 / 5 : ℂ) • mTens mP0p (mE (0, 0)) + (-4 / 5 : ℂ) • mTens mP1p (mE (1, 1))) +
      ((4 * Complex.I / 5 : ℂ) / (Real.sqrt 2 : ℂ)) • ((3 / 5 : ℂ) • mTens mP0m (mE (0, 0)) + (-4 / 5 : ℂ) • mTens mP1m (mE (1, 1))) := by
    rw [hwDA_decomp, hTensL3, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h1 : miracleT *ᵥ mTens mP0p (mE (0, 0)) = mTens mUp mB0 := miracleT_mulVec_U 0
    have h2 : miracleT *ᵥ mTens mUp (mE (0, 0)) =
        (3 / 5 : ℂ) • mTens mP0p (mE (0, 0)) + (-4 / 5 : ℂ) • mTens mP1p (mE (1, 1)) := by
      conv_lhs => rw [hE0_b]
      rw [hTensR2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact congrArg₂ (· + ·) (congrArg _ (miracleT_mulVec_V 0)) (congrArg _ (miracleT_mulVec_V 1))
    have h3 : miracleT *ᵥ mTens mUm (mE (0, 0)) =
        (3 / 5 : ℂ) • mTens mP0m (mE (0, 0)) + (-4 / 5 : ℂ) • mTens mP1m (mE (1, 1)) := by
      conv_lhs => rw [hE0_b]
      rw [hTensR2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact congrArg₂ (· + ·) (congrArg _ (miracleT_mulVec_V 4)) (congrArg _ (miracleT_mulVec_V 5))
    rw [h1, h2, h3]
  have hT_e1 : miracleT *ᵥ mTens wDA (mE (0, 1)) =
      (3 / (Real.sqrt 17 : ℂ)) • mTens mU1p (mE (1, 0)) +
      ((-8 / 5 : ℂ) / (Real.sqrt 17 : ℂ)) • ((4 / 5 : ℂ) • mTens mP0p (mE (0, 0)) + (3 / 5 : ℂ) • mTens mP1p (mE (1, 1))) +
      ((4 * Complex.I / 5 : ℂ) / (Real.sqrt 2 : ℂ)) • ((4 / 5 : ℂ) • mTens mP0m (mE (0, 0)) + (3 / 5 : ℂ) • mTens mP1m (mE (1, 1))) := by
    rw [hwDA_decomp, hTensL3, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h1 : miracleT *ᵥ mTens mP0p (mE (0, 1)) = mTens mU1p (mE (1, 0)) := miracleT_mulVec_U 2
    have h2 : miracleT *ᵥ mTens mUp (mE (0, 1)) =
        (4 / 5 : ℂ) • mTens mP0p (mE (0, 0)) + (3 / 5 : ℂ) • mTens mP1p (mE (1, 1)) := by
      rw [hE1_b, hTensR2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact congrArg₂ (· + ·) (congrArg _ (miracleT_mulVec_V 0)) (congrArg _ (miracleT_mulVec_V 1))
    have h3 : miracleT *ᵥ mTens mUm (mE (0, 1)) =
        (4 / 5 : ℂ) • mTens mP0m (mE (0, 0)) + (3 / 5 : ℂ) • mTens mP1m (mE (1, 1)) := by
      rw [hE1_b, hTensR2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact congrArg₂ (· + ·) (congrArg _ (miracleT_mulVec_V 4)) (congrArg _ (miracleT_mulVec_V 5))
    rw [h1, h2, h3]
  -- Extract row `(1, 1)` of `(miracleT * DA) *ᵥ mTens mPsi (mE (0, b))`!
  let vCore : Path → ℂ :=
    ((-8 / 5 : ℂ) / (Real.sqrt 17 : ℂ)) • mP1p + ((4 * Complex.I / 5 : ℂ) / (Real.sqrt 2 : ℂ)) • mP1m
  have hRow0 : matterBlock (miracleT * DA) (1, 1) (0, 0) *ᵥ mPsi = (-4 / 5 : ℂ) • vCore := by
    ext p
    have h1 : (matterBlock (miracleT * DA) (1, 1) (0, 0) *ᵥ mPsi) p =
        ((miracleT * DA) *ᵥ mTens mPsi (mE (0, 0))) (p, (1, 1)) := by
      symm
      simp only [Matrix.mulVec, dotProduct, mTens, mE, matterBlock, Matrix.submatrix_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (0, 0)]
      · simp
      · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
      · intro h; exact (h (Finset.mem_univ (0, 0))).elim
    rw [h1, ← Matrix.mulVec_mulVec, hDA_e 0, hT_e0]
    simp [vCore, mTens, mB0, mE]; ring
  have hRow1 : matterBlock (miracleT * DA) (1, 1) (0, 1) *ᵥ mPsi = (3 / 5 : ℂ) • vCore := by
    ext p
    have h1 : (matterBlock (miracleT * DA) (1, 1) (0, 1) *ᵥ mPsi) p =
        ((miracleT * DA) *ᵥ mTens mPsi (mE (0, 1))) (p, (1, 1)) := by
      symm
      simp only [Matrix.mulVec, dotProduct, mTens, mE, matterBlock, Matrix.submatrix_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (0, 1)]
      · simp
      · intro m _ hm; exact Finset.sum_eq_zero fun x _ => by simp [hm]
      · intro h; exact (h (Finset.mem_univ (0, 1))).elim
    rw [h1, ← Matrix.mulVec_mulVec, hDA_e 1, hT_e1]
    simp [vCore, mTens, mE]; ring
  -- Evaluate `compressedEffect miracleOmega.matrix (miracleT * DA) (1, 1) (0, 1) (0, 0)`!
  have hEval : compressedEffect miracleOmega.matrix (miracleT * DA) (1, 1) (0, 1) (0, 0) =
      star (matterBlock (miracleT * DA) (1, 1) (0, 1) *ᵥ mPsi) ⬝ᵥ
        (matterBlock (miracleT * DA) (1, 1) (0, 0) *ᵥ mPsi) := by
    have hTr : compressedEffect miracleOmega.matrix (miracleT * DA) (1, 1) (0, 1) (0, 0) =
        (matterBlock (miracleT * DA) (1, 1) (0, 0) * miracleOmega.matrix *
          (matterBlock (miracleT * DA) (1, 1) (0, 1))ᴴ).trace := by
      let W : Gate (Fin 2) := miracleT * DA
      change compressedEffect miracleOmega.matrix W (1, 1) (0, 1) (0, 0) =
        (matterBlock W (1, 1) (0, 0) * miracleOmega.matrix * (matterBlock W (1, 1) (0, 1))ᴴ).trace
      have hInner (p q : Path) :
          (Wᴴ * ((1 : Matter) ⊗ₖ (Matrix.single ((1, 1) : Bus2) ((1, 1) : Bus2) (1 : ℂ) : BusMat (Fin 2))) *
              W) (q, (0, 1)) (p, (0, 0)) =
            ∑ x : Path, star (W (x, (1, 1)) (q, (0, 1))) * W (x, (1, 1)) (p, (0, 0)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.single_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (1, 1)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single (1, 1)]
            · simp
            · intro m _ hm; simp [Ne.symm hm]
            · intro h; exact (h (Finset.mem_univ (1, 1))).elim
          · intro y _ hy; exact Finset.sum_eq_zero fun m _ => by simp [hy]
          · intro h; exact (h (Finset.mem_univ x)).elim
        · intro m _ hm
          have h0 : (∑ y : W2, star (W y (q, (0, 1))) *
              ((if y.1 = x then (1 : ℂ) else 0) * if (1, 1) = y.2 ∧ (1, 1) = m then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun y _ => by
              have : ¬ ((1, 1) = y.2 ∧ (1, 1) = m) := fun h => hm h.2.symm
              rw [if_neg this, mul_zero, mul_zero]
          rw [h0, zero_mul]
        · intro h; exact (h (Finset.mem_univ (1, 1))).elim
      simp only [compressedEffect]
      simp_rw [hInner, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        matterBlock, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hTr]
    simp only [miracleOmega, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hEval, hRow0, hRow1] at hEntry0
  have hNormCore : star vCore ⬝ᵥ vCore = (200 / 425 : ℂ) := by
    obtain ⟨hp0, _, hpm, _, _, h02, _, _, _, _⟩ := mMatterBasis_orthonorm
    have hP1 : star mP1p ⬝ᵥ mP1p = 1 := by simp [mP1p, mDot_mVV_preserve, hp0]
    have hP1m : star mP1m ⬝ᵥ mP1m = 1 := by simp [mP1m, mDot_mVV_preserve, hpm]
    have hP1_P1m : star mP1p ⬝ᵥ mP1m = 0 := by simp [mP1p, mP1m, mDot_mVV_preserve, h02]
    have hP1m_P1 : star mP1m ⬝ᵥ mP1p = 0 := mDot_symm_zero hP1_P1m
    simp only [vCore, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hP1, hP1m, hP1_P1m, hP1m_P1, mul_zero, add_zero, zero_add,
      mul_one]
    have hs17 : star (Real.sqrt 17 : ℂ) = (Real.sqrt 17 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [star_div₀, hs17, hs2, star_mul', Complex.star_def, map_neg, map_ofNat,
      Complex.conj_I]
    field_simp [mSqrt17_ne, mSqrt2_ne]
    rw [mSqrt17_pow2, mSqrt2_pow2, show Complex.I ^ 2 = -1 from Complex.I_sq]
    norm_num
  have hDotEval : star ((3 / 5 : ℂ) • vCore) ⬝ᵥ ((-4 / 5 : ℂ) • vCore) = (-96 / 425 : ℂ) := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hNormCore]
    norm_num
  rw [hDotEval] at hEntry0
  norm_num at hEntry0

end MiracleCountermodel

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICell1Obstruction

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIFinitePartition
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock
open HeadlineShadowGQuantumB2NativeR2IICell1Obstruction

/-- **Short-Name Top-Level Export 1 (`ii_cell1_td_obstruction`):**
Machine-checked exact `ℚ(i)` countermodel proving that on the `QuantumContext` (`⟨T, D⟩`) interface
alone (without `wordLetters` / `temporalLetters`), `II_C1_SCALAR_K_ONE_SIGN_H` admits a valid
entangled state with `¬ reachedOrderSchurForm.PosSemidef`, `¬ IsPPT`, and `1/100 + 1/1000 < negativity`! -/
theorem ii_cell1_td_obstruction :
    ∃ (ctx : QuantumContext (Fin 2)) (d : StrictIIContextData ctx) (z : Qubit × Fin 2 → ℂ),
      IICell_C1_SCALAR_K_ONE_SIGN_H ctx d ∧
      (∀ i : Qubit × Fin 2, d.f i ≠ 1 → z i = 0) ∧
      (∑ i : Qubit × Fin 2, star (z i) * z i = 1) ∧
      ¬ (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef ∧
      ¬ (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef ∧
      (1 / 100 : ℝ) + 1 / 1000 <
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) :=
  exists_cell1_quantumContext_entangled_neg_schur_countermodel

/-- **Short-Name Top-Level Export 2 (`ii_cell1_no_td_only_close`):**
Formal refutation of ALL three `⟨T, D⟩`-only Cell-1 closure conjectures (`False`,
`reachedOrderSchurForm ⪰ 0`, and `negativity ≤ 1/100 + 1/1000`), proving a Row-1 Information
Obstruction (`FS13`) on the `QuantumContext`-only interface! -/
theorem ii_cell1_no_td_only_close :
    (¬ ∀ (ctx : QuantumContext (Fin 2)) (d : StrictIIContextData ctx),
        IICell_C1_SCALAR_K_ONE_SIGN_H ctx d → False) ∧
    (¬ ∀ (ctx : QuantumContext (Fin 2)) (d : StrictIIContextData ctx) (z : Qubit × Fin 2 → ℂ),
        IICell_C1_SCALAR_K_ONE_SIGN_H ctx d →
        (∀ i, d.f i ≠ 1 → z i = 0) →
        (∑ i, star (z i) * z i = 1) →
        (reachedOrderSchurForm ctx d.Ktilde d.hKh 1 z).PosSemidef) ∧
    (¬ ∀ (ctx : QuantumContext (Fin 2)) (d : StrictIIContextData ctx) (z : Qubit × Fin 2 → ℂ),
        IICell_C1_SCALAR_K_ONE_SIGN_H ctx d →
        (∀ i, d.f i ≠ 1 → z i = 0) →
        (∑ i, star (z i) * z i = 1) →
        negativity (Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec z (star z)))) ≤ (1 / 100 : ℝ) + 1 / 1000) := by
  obtain ⟨ctx, d, z, hC1, hSupp, hNorm, hNotSchur, _, hNegGt⟩ := ii_cell1_td_obstruction
  refine ⟨fun h => h ctx d hC1, fun h => hNotSchur (h ctx d z hC1 hSupp hNorm),
    fun h => not_le_of_gt hNegGt (h ctx d z hC1 hSupp hNorm)⟩

/-- **Short-Name Top-Level Export 3 (`ii_cell1_miracle_killed_by_DA`):**
Proves that adding the sitewise clock arm `DA` to `miracleCtx.G` immediately yields `False`,
certifying that `LocalLetter` / sitewise clock-arm structure resolves the `⟨T, D⟩` obstruction. -/
theorem ii_cell1_miracle_killed_by_DA (ctx : QuantumContext (Fin 2))
    (hω : ctx.ω = miracleCtx.ω) (hLA : ctx.LA = miracleCtx.LA) (hT : ctx.T = miracleCtx.T)
    (hDA : sharedTemporalOp (B := Fin 2) ctx.LA (fun _ => 1) ∈ ctx.G) :
    False :=
  miracle_killed_by_DA ctx hω hLA hT hDA

end SixBirdsQGGR.Verdict
