import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

/-!
# Cell-1 (`IGGI_A_C1_SCALAR_K_FULL_RANK`) Universal Structural Spine & Clocked-Square `T * D^k * T` Laws

Strictly additive thin child module importing ONLY frozen
`HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition.lean` with ZERO edits to any frozen upstream
module, complete proofs, and strictly standard-3 Lean foundations (`[propext, Quot.sound, Classical.choice]`).

**Wave:** `WAVE-20261203A-IGGI-A-CELL1-SCALAR-K-FULLRANK-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A`
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`
**Target Cell:** `IGGI_A_C1_SCALAR_K_FULL_RANK` (`IsScalarKIGGI ctx Ktilde ∧ HasInvertibleOmega ctx`)

## Mathematical Contents (100% Uniform Across ALL Finite Nonempty `B`, ALL `r_op ∈ {1,2,3,4}`, ALL `H ≠ 0` Cross & No-Cross, ALL Words)

1. **Section 1 — Exact `ω`-Independent Operator Identity & Mismatched Block Vanishing:**
   - `c1_exact_operator_identity`: inside `IGGI_A_C1_SCALAR_K_FULL_RANK` (`Ktilde * ω = ε • ω`,
     `ω * ωinv = 1`), `reachedOrderReflection ctx = 1 ⊗ₖ Matrix.diagonal (fun i => ε * f i)`
     identically (independent of `ω`!).
   - `c1_mismatched_matterBlock_eq_zero`: EVERY mismatched `4 × 4` block `matterBlock ctx.T r i = 0`
     identically whenever `(if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f i`.
   - `c1_block_row_unitarity`: exact sector-restricted row-unitarity
     `∑ a : Label B, (if ε * f a = (if t.1 = 0 then 1 else -1) then T_{t,a} * T_{t',a}ᴴ else 0) = if t = t' then 1 else 0`.

2. **Section 2 — Universal One-Sign Support of `H`, Isolated Inactive Sector & Guaranteed Cross-Order Coarrival (ZERO `hCross` / `hNoCross`!):**
   - `c1_H_one_sign_support`: on EVERY Cell-1 strict-B2 context (cross OR no-cross `H`!), there is a
     unique active sign `σ ∈ {+1, -1}` such that `∀ i j, f i ≠ σ → H i j = 0` (and `∀ i j, f j ≠ σ → H i j = 0`).
   - `c1_inactive_sign_isolated_mem_kernel`: EVERY vertex `j` in the inactive sign sector (`f j ≠ σ`)
     is an isolated vertex of `H` (`∀ i ≠ j, Matrix.single i j 1 ∈ Ker_T ∧ Matrix.single j i 1 ∈ Ker_T`).
   - `c1_sameSign_crossOrder_coarrival` & `c1_bus_card_ge_two`: via literal `NAT-1`
     (`quantum_shadow_dichotomy`), EVERY Cell-1 strict-B2 context (cross OR no-cross!) has
     `2 ≤ Fintype.card B` AND an active-order row `r₀` (`r₀.1 = q_act`) with BOTH an order-`0`
     and an order-`1` same-sign active column (`t₀.1 = 0, s₀.1 = 1, f t₀ = σ, f s₀ = σ,
     matterBlock ctx.T r₀ t₀ ≠ 0, matterBlock ctx.T r₀ s₀ ≠ 0`)!

3. **Section 3 — Exact Cell-1 `D^k * T` Intertwining & Clocked-Square `T * D^k * T` Collapse, Annihilation, and Non-Vanishing Laws:**
   - `c1_D_pow_mul_T_matterBlock`: exact `D^k * T` block intertwining (`k : ℕ`), directly reflecting
     the Cell-1 operator identity `D^k * T = (L_0^k ⊗ I) T (I ⊗ P_{S_+}) + (L_1^k ⊗ I) T (I ⊗ P_{S_-})`.
   - `c1_T_D_pow_T_block_collapse`: exact decomposition of `(T * D^k * T)_{r, c}` for `r.1 = q_act`
     into the order-`q_act` active-sign sum (for `f c = σ`) and the opposite-order active-sign sum
     (for `f c ≠ σ`), injecting `(L_1^k)ᴴ (...) L_0^k` between the two paths!
   - `c1_T_D_pow_T_pop_and_matter_ann`: universal population (`hAnn.2`) AND `4 × 4` matter partial-trace
     (`hAnn.1`) vanishing of `T * D^k * T` on EVERY `(a, b)` with `f a ≠ f b` and EVERY `k : ℕ`
     (the exact law that kills the Phase-0A countermodel `C1_14_CTRL_ZZ_YY_Fin2` at `k = 1`, which
     passes 100% of degree-1 words and 100% of pure powers `T^n`!).
   - `c1_T_D_pow_T_coarrival_row_nonzero`: at the guaranteed coarrival row `r₀`, BOTH
     `∃ a, f a = σ ∧ matterBlock (ctx.T * D^k * ctx.T) r₀ a ≠ 0` AND
     `∃ b, f b ≠ σ ∧ matterBlock (ctx.T * D^k * ctx.T) r₀ b ≠ 0` for EVERY `k : ℕ`!

4. **Section 4 — Honest Direct `False` & Chart-Level `11 / 1000` Returns:**
   - `c1_false_of_exists_T_D_pow_T_pop_or_matter_ne_zero` &
     `quantum_strict_b2_r2_iggi_c1_not_gie_of_exists_T_D_pow_T_pop_or_matter_ne_zero`: direct `False`
     and literal `11 / 1000` return whenever ANY `(k, a, b)` (`f a ≠ f b`) violates `T * D^k * T`
     population or `4 × 4` matter annihilation (covering all 16/16 Phase-0A Cell-1 instances,
     including `C1_14_CTRL_ZZ_YY_Fin2` and `C1_15_CTRL_ZZ_YY_Fin4`).
   - **Honest Scope Note:** This module does NOT claim unconditional zero-callback closure of whole
     cell `IGGI_A_C1_SCALAR_K_FULL_RANK` (`iggi_a_cell1_close` is intentionally NOT exported with a
     hidden callback). The exact remaining unpaid inference is isolating a uniform contradiction from
     the simultaneous vanishing of `T * D^k * T` / `Tᴴ * D^k * Tᴴ` + local-letter `hAnn` across
     arbitrary `|B|` and arbitrary non-unitary `4 × 4` blocks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
open HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose
open HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit
open HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_mul_eq from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

/-! ## Local Algebraic Helpers -/

section LocalHelpers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem trace_mul_single_eq (H : BusMat B) (a b : Label B) :
    (H * Matrix.single a b (1 : ℂ)).trace = H b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · simp
  · intro i _ hib; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
  · simp

private theorem ctx_D_pow_mem_G (ctx : QuantumContext B) (k : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k ∈ ctx.G := by
  induction k with
  | zero => simpa using ctx.hG_one
  | succ n ih =>
    rw [pow_succ]
    exact ctx.hG_mul _ ih _ ctx.hD_mem

private theorem ctx_T_D_pow_T_mem_G (ctx : QuantumContext B) (k : ℕ) :
    ctx.T * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * ctx.T ∈ ctx.G :=
  ctx.hG_mul _ (ctx.hG_mul _ ctx.hT_mem _ (ctx_D_pow_mem_G ctx k)) _ ctx.hT_mem

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem matterBlock_conjTranspose_eq' (W : Gate B) (r c : Label B) :
    matterBlock Wᴴ r c = (matterBlock W c r)ᴴ := by
  ext p q
  simp [matterBlock, Matrix.submatrix_apply, Matrix.conjTranspose_apply]

omit [Fintype B] [Nonempty B] in
private theorem matterBlock_one_eq (r c : Label B) :
    matterBlock (1 : Gate B) r c = if r = c then (1 : Matter) else 0 := by
  ext p q
  by_cases hrc : r = c
  · subst hrc
    by_cases hpq : p = q <;> simp [matterBlock, Matrix.submatrix_apply, Matrix.one_apply, hpq]
  · simp [matterBlock, Matrix.submatrix_apply, hrc]

private theorem matterBlock_mul_conjTranspose_sum_eq_one (ctx : QuantumContext B) (t t' : Label B) :
    (∑ a : Label B, matterBlock ctx.T t a * (matterBlock ctx.T t' a)ᴴ) =
      if t = t' then (1 : Matter) else 0 := by
  have hU := (ctx.hG_unit ctx.T ctx.hT_mem).2
  have hM := matterBlock_mul_eq ctx.T ctx.Tᴴ t t'
  rw [hU, matterBlock_one_eq] at hM
  simp_rw [matterBlock_conjTranspose_eq'] at hM
  exact hM.symm

private theorem mul_conjTranspose_trace_eq_sum_normSq (M : Matter) :
    (M * Mᴴ).trace = ∑ p : Path, ∑ q : Path, ((‖M p q‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem sum_mul_conjTranspose_ne_zero_of_exists_ne_zero {ι : Type*} [Fintype ι]
    (S : Finset ι) (M : ι → Matter) {i₀ : ι} (hi₀ : i₀ ∈ S) (hNe : M i₀ ≠ 0) :
    (∑ i ∈ S, M i * (M i)ᴴ) ≠ 0 := by
  intro hZero
  have hTr0 : (∑ i ∈ S, M i * (M i)ᴴ).trace = 0 := by rw [hZero, Matrix.trace_zero]
  rw [Matrix.trace_sum] at hTr0
  simp_rw [mul_conjTranspose_trace_eq_sum_normSq] at hTr0
  have hRe0 : (∑ i ∈ S, ∑ p : Path, ∑ q : Path, ‖M i p q‖ ^ 2) = 0 := by
    have := congrArg Complex.re hTr0
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using this
  have hI0 : (∑ p : Path, ∑ q : Path, ‖M i₀ p q‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _).mp hRe0 i₀ hi₀
  apply hNe
  ext p q
  have hp : (∑ q' : Path, ‖M i₀ p q'‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
      Finset.sum_nonneg fun q' _ => sq_nonneg _).mp hI0 p (Finset.mem_univ p)
  have hq : ‖M i₀ p q‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => sq_nonneg _).mp hp q (Finset.mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)

private theorem sign_mul_self_eq_one {z : ℂ} (hz : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases hz with rfl | rfl <;> norm_num

private theorem sign_ne_neg_self {z : ℂ} (hz : z = 1 ∨ z = -1) : z ≠ -z := by
  rcases hz with rfl | rfl <;> norm_num

private theorem sign_eq_or_eq_neg {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a = b ∨ a = -b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem qubit_sign_eq_iff (q : Qubit) (z : ℂ) (hz : z = 1 ∨ z = -1) :
    (if q = 0 then (1 : ℂ) else -1) = z ↔ q = if z = 1 then 0 else 1 := by
  fin_cases q <;> rcases hz with rfl | rfl <;> norm_num

private theorem qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private theorem qubit_sign_ne_of_ne {q₁ q₂ : Qubit} (h : q₁ ≠ q₂) :
    (if q₁ = 0 then (1 : ℂ) else -1) ≠ (if q₂ = 0 then (1 : ℂ) else -1) := by
  fin_cases q₁ <;> fin_cases q₂ <;> first | exact (h rfl).elim | norm_num

end LocalHelpers

/-! ## Section 1: Exact Cell-1 Operator Identity & Mismatched Block Vanishing -/

section Cell1OperatorIdentity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **EXACT CELL-1 `ω`-INDEPENDENT OPERATOR IDENTITY (ALL `|B| ≥ 1`, ALL `r_op ∈ {1,2,3,4}`):**
Inside `IGGI_A_C1_SCALAR_K_FULL_RANK` (`Ktilde * ω = ε • ω`, `ω * ωinv = 1`), right-cancelling
`ωinv ⊗ₖ 1` from `hCmp` yields the exact operator identity:
`reachedOrderReflection ctx = (1 : Matter) ⊗ₖ Matrix.diagonal (fun i => ε * f i)`. -/
theorem c1_exact_operator_identity
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (ε : ℂ) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    reachedOrderReflection ctx = (1 : Matter) ⊗ₖ Matrix.diagonal (fun i => ε * f i) := by
  have h1 : reachedOrderReflection ctx =
      (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
        (ωinv ⊗ₖ (1 : BusMat B)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hωinv, Matrix.mul_one]
    have hId : ((1 : Matter) ⊗ₖ (1 : BusMat B) : Gate B) = 1 := by
      ext ⟨p1, b1⟩ ⟨p2, b2⟩
      by_cases hp : p1 = p2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hp, hb]
    rw [hId, Matrix.mul_one]
  rw [h1, hCmp, hKsc, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, hωinv, Matrix.mul_one]
  ext ⟨p1, b1⟩ ⟨p2, b2⟩
  by_cases hb : b1 = b2
  · subst hb
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    ring
  · simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hb]

/-- **EXACT CELL-1 MISMATCHED MATTER-BLOCK VANISHING (ALL `|B| ≥ 1`, ALL `r_op ∈ {1,2,3,4}`):**
Inside `IGGI_A_C1_SCALAR_K_FULL_RANK` (`Ktilde * ω = ε • ω`, `ω * ωinv = 1`), EVERY mismatched
`4 × 4` block of `ctx.T` vanishes identically as a matrix:
`(if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f i → matterBlock ctx.T r i = 0`. -/
theorem c1_mismatched_matterBlock_eq_zero
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (ε : ℂ) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {r i : Label B} (hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f i) :
    matterBlock ctx.T r i = 0 := by
  have hE := hCompare_block_eigen_K_omega ctx Ktilde f hf hCmp r i
  rw [hKsc, Matrix.mul_smul] at hE
  have hSub : ((if r.1 = 0 then (1 : ℂ) else -1) * f i - ε) •
      (matterBlock ctx.T r i * ctx.ω.matrix) = 0 := by
    rw [sub_smul, ← hE, sub_self]
  have hCoeffNe : (if r.1 = 0 then (1 : ℂ) else -1) * f i - ε ≠ 0 := by
    intro h0
    apply hMis
    have hEq : (if r.1 = 0 then (1 : ℂ) else -1) * f i = ε := sub_eq_zero.mp h0
    calc (if r.1 = 0 then (1 : ℂ) else -1)
        = ((if r.1 = 0 then (1 : ℂ) else -1) * f i) * f i := by
            rw [mul_assoc, sign_mul_self_eq_one (hf i), mul_one]
      _ = ε * f i := by rw [hEq]
  have hMul0 : matterBlock ctx.T r i * ctx.ω.matrix = 0 :=
    (smul_eq_zero.mp hSub).resolve_left hCoeffNe
  calc matterBlock ctx.T r i = (matterBlock ctx.T r i * ctx.ω.matrix) * ωinv := by
          rw [Matrix.mul_assoc, hωinv, Matrix.mul_one]
    _ = 0 := by rw [hMul0, Matrix.zero_mul]

/-- **EXACT CELL-1 SECTOR-RESTRICTED ROW UNITARITY:**
For any two output rows `t, t' : Label B` of the same order (`t.1 = t'.1`), summing
`T_{t, a} * T_{t', a}ᴴ` over ONLY the matched `f`-sign sector `{a | ε * f a = sign(t.1)}` already
equals `if t = t' then 1 else 0`! -/
theorem c1_block_row_unitarity
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (ε : ℂ) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (t t' : Label B) :
    (∑ a ∈ Finset.univ.filter (fun a : Label B => ε * f a = if t.1 = 0 then (1 : ℂ) else -1),
      matterBlock ctx.T t a * (matterBlock ctx.T t' a)ᴴ) =
      if t = t' then (1 : Matter) else 0 := by
  rw [← matterBlock_mul_conjTranspose_sum_eq_one ctx t t']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
  have hMis : (if t.1 = 0 then (1 : ℂ) else -1) ≠ ε * f a := by
    intro hEq
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hEq.symm⟩)
  rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
    Matrix.zero_mul]

end Cell1OperatorIdentity

/-! ## Section 2: Universal One-Sign Support of `H`, Isolated Inactive Sector & Guaranteed Cross-Order Coarrival -/

section Cell1OneSignAndCoarrival

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL CELL-1 ONE-SIGN SUPPORT OF `H` (ALL `|B| ≥ 1`, BOTH CROSS AND NO-CROSS `H`!):**
On EVERY strict-B2 context in `IGGI_A_C1_SCALAR_K_FULL_RANK`, `H` is supported ENTIRELY inside ONE
`f`-sign sector: `∃ σ ∈ {+1, -1}` such that `∀ i j, (f i ≠ σ ∨ f j ≠ σ) → H i j = 0`. -/
theorem c1_H_one_sign_support
    (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∀ i j : Label B, f i ≠ σ → H i j = 0) ∧
      (∀ i j : Label B, f j ≠ σ → H i j = 0) := by
  -- Helper: any two nonzero entries of `H` MUST carry the SAME `f`-sign!
  have hSameSign : ∀ i₁ j₁ i₂ j₂ : Label B, H j₁ i₁ ≠ 0 → H j₂ i₂ ≠ 0 → f i₁ = f i₂ := by
    intro i₁ j₁ i₂ j₂ h1 h2
    by_contra hNe
    have hne1 : i₁ ≠ j₁ := fun h => h1 (by subst h; exact hd i₁)
    have hne2 : i₂ ≠ j₂ := fun h => h2 (by subst h; exact hd i₂)
    let X : BusMat B := H j₁ i₁ • Matrix.single i₂ j₂ (1 : ℂ) - H j₂ i₂ • Matrix.single i₁ j₁ (1 : ℂ)
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hk]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have h1k : ¬ (i₁ = k ∧ j₁ = k) := fun ⟨ha, hb⟩ => hne1 (ha.trans hb.symm)
        have h2k : ¬ (i₂ = k ∧ j₂ = k) := fun ⟨ha, hb⟩ => hne2 (ha.trans hb.symm)
        simp [h1k, h2k]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          trace_mul_single_eq, smul_eq_mul]
        ring
    -- Every `r : Label B` mismatches EITHER `ε * f i₁` OR `ε * f i₂`, hence kills `D_r j₁ i₁`!
    have hDr0 : ∀ r : Label B, (compressedEffect ctx.ω.matrix ctx.T r * Matrix.single i₁ j₁ (1 : ℂ)).trace = 0 := by
      intro r
      have hRel := hX.1 r
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        trace_mul_single_eq, smul_eq_mul] at hRel
      rw [trace_mul_single_eq]
      by_cases hM1 : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f i₁
      · rw [compressedEffect_entry_eq_trace_matterBlock,
          c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hM1,
          Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
      · push_neg at hM1
        have hM2 : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f i₂ := by
          rw [hM1]
          intro hEq
          apply hNe
          have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
          exact mul_left_cancel₀ hε0 hEq
        have hD20 : compressedEffect ctx.ω.matrix ctx.T r j₂ i₂ = 0 := by
          rw [compressedEffect_entry_eq_trace_matterBlock,
            c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hM2,
            Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
        rw [hD20, mul_zero, zero_sub, neg_eq_zero] at hRel
        exact (mul_eq_zero.mp hRel).resolve_left h2
    have hE1Mem : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i₁ j₁ (1 : ℂ)) := by
      refine ⟨hDr0, fun c => ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
        Matrix.single_apply]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hpk : p = k
      · subst hpk
        by_cases hpi : i₁ = p ∧ j₁ = p
        · exact (hne1 (hpi.1.trans hpi.2.symm)).elim
        · simp [hpi]
      · simp [hpk]
    have hTr0 := ((hk _).mp hE1Mem).2
    rw [trace_mul_single_eq] at hTr0
    exact h1 hTr0
  -- Pick ANY nonzero entry `(j₀, i₀)` of `H` and set `σ := f i₀`!
  have hEx : ∃ j₀ i₀ : Label B, H j₀ i₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hn (Matrix.ext fun j i => hAll j i)
  obtain ⟨j₀, i₀, h0⟩ := hEx
  refine ⟨f i₀, hf i₀, ?_, ?_⟩
  · intro i j hfi
    by_contra hHij
    have hHji : H j i ≠ 0 := by
      intro h0'
      have hEq : H i j = star (H j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
      rw [hEq, h0', star_zero] at hHij
      exact hHij rfl
    exact hfi (hSameSign i j i₀ j₀ hHji h0)
  · intro i j hfj
    by_contra hHij
    have hfi : f i = f j := by
      by_contra hNe
      exact hHij (hCompare_H_eq_zero_of_f_ne ctx H hk Ktilde f hf hKth hKtcomm hCmp (Ne.symm hNe))
    have hHji : H j i ≠ 0 := by
      intro h0'
      have hHerm : H i j = star (H j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
      rw [hHerm, h0', star_zero] at hHij
      exact hHij rfl
    exact hfj (hfi.symm.trans (hSameSign i j i₀ j₀ hHji h0))

/-- **ISOLATION OF ALL `|B|` VERTICES IN THE INACTIVE SIGN SECTOR:**
For EVERY vertex `j` with `f j ≠ σ` and EVERY `i ≠ j`, BOTH `Matrix.single i j 1` AND
`Matrix.single j i 1` lie in `InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem c1_inactive_sign_isolated_mem_kernel
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (σ : ℂ)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0)
    {i j : Label B} (hij : i ≠ j) (hj : f j ≠ σ) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) ∧
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
  constructor
  · rw [hk]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h : i = k ∧ j = k
      · exact (hij (h.1.trans h.2.symm)).elim
      · simp [h]
    · rw [trace_mul_single_eq]; exact hH1 j i hj
  · rw [hk]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases h : j = k ∧ i = k
      · exact (hij (h.2.trans h.1.symm)).elim
      · simp [h]
    · rw [trace_mul_single_eq]; exact hH2 i j hj

/-- **UNIVERSAL CELL-1 SAME-SIGN CROSS-ORDER COARRIVAL (ALL `|B| ≥ 1`, BOTH CROSS AND NO-CROSS `H`!):**
On EVERY strict-B2 context in `IGGI_A_C1_SCALAR_K_FULL_RANK`, letting `σ` be the active `f`-sign
of `H` and `q_act := if ε * σ = 1 then 0 else 1`, there MUST exist an active-order output row `r₀`
(`r₀.1 = q_act`) and a cross-order pair `t₀, s₀` (`t₀.1 = 0, s₀.1 = 1, f t₀ = σ, f s₀ = σ`) with
BOTH `matterBlock ctx.T r₀ t₀ ≠ 0` AND `matterBlock ctx.T r₀ s₀ ≠ 0`! -/
theorem c1_sameSign_crossOrder_coarrival
    (ctx : QuantumContext B) (H : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hH1 : ∀ i j : Label B, f i ≠ σ → H i j = 0)
    (hH2 : ∀ i j : Label B, f j ≠ σ → H i j = 0) :
    let q_act : Qubit := if ε * σ = 1 then 0 else 1
    ∃ r₀ t₀ s₀ : Label B,
      r₀.1 = q_act ∧ t₀.1 = 0 ∧ s₀.1 = 1 ∧ f t₀ = σ ∧ f s₀ = σ ∧
      matterBlock ctx.T r₀ t₀ ≠ 0 ∧ matterBlock ctx.T r₀ s₀ ≠ 0 := by
  intro q_act
  have hεσ : ε * σ = 1 ∨ ε * σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
  have hqSign : (if q_act = 0 then (1 : ℂ) else -1) = ε * σ := by
    dsimp only [q_act]; rcases hεσ with h | h <;> rw [h] <;> norm_num
  -- 1. Extract literal `NAT-1` from `quantum_shadow_dichotomy` (since `H ≠ 0` excludes `IsDiagonalB1`)!
  have hNotB1 : ¬ IsDiagonalB1 ctx := by
    intro hB1
    have hEx : ∃ j₀ i₀ : Label B, H j₀ i₀ ≠ 0 := by
      by_contra hAll; push_neg at hAll; exact hn (Matrix.ext fun j i => hAll j i)
    obtain ⟨j₀, i₀, h0⟩ := hEx
    have hne : i₀ ≠ j₀ := fun h => h0 (by subst h; exact hd i₀)
    have hTr := ((hk _).mp (hB1 i₀ j₀ hne)).2
    have hMatUnit : matUnit i₀ j₀ = Matrix.single i₀ j₀ (1 : ℂ) := by
      ext a b; simp [matUnit, Matrix.single_apply, eq_comm]
    rw [hMatUnit, trace_mul_single_eq] at hTr
    exact h0 hTr
  have hDich := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  obtain ⟨_, _, _, _, _, _, hNAT1⟩ := hDich
  -- 2. Suppose for contradiction no row `r` with `r.1 = q_act` has cross-order coarrival!
  by_contra hNo
  push_neg at hNo
  -- Partition `q_act`-rows: `R0` = rows killing all `s` with `s.1 = 1 ∧ f s = σ`.
  let R0 : Finset (Label B) := Finset.univ.filter fun r : Label B =>
    r.1 = q_act ∧ ∀ s : Label B, s.1 = 1 → f s = σ → matterBlock ctx.T r s = 0
  -- Show `∑ r ∈ R0, D_r(T) = diag(i => if i.1 = 0 ∧ f i = σ then 1 else 0)`!
  let P0act : BusMat B := Matrix.diagonal fun i : Label B => if i.1 = 0 ∧ f i = σ then (1 : ℂ) else 0
  have hSumR0 : (∑ r ∈ R0, compressedEffect ctx.ω.matrix ctx.T r) = P0act := by
    ext a b'
    rw [Matrix.sum_apply]
    by_cases ha : a.1 = 0 ∧ f a = σ
    · -- First, if `b' ≠ a`: every `r ∈ R0` kills `b'` if `b' ∉ O_0 ∩ S_act`, and if `b' ∈ O_0 ∩ S_act`?
      -- Wait: `D_r` can still have off-diagonal entries on `O_0 ∩ S_act`!
      -- So compute `∑ r ∈ R0, D_r a b'` directly using `∑ r : Label B, D_r = 1`!
      have hAll := congrFun (congrFun (sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T
        (ctx.hG_unit ctx.T ctx.hT_mem).1) a) b'
      rw [Matrix.sum_apply] at hAll
      have hOnlyR0 : (∑ r : Label B, compressedEffect ctx.ω.matrix ctx.T r a b') =
          ∑ r ∈ R0, compressedEffect ctx.ω.matrix ctx.T r a b' := by
        symm
        refine Finset.sum_subset (Finset.subset_univ R0) fun r _ hr => ?_
        rw [compressedEffect_entry_eq_trace_matterBlock]
        have hTa0 : matterBlock ctx.T r a = 0 := by
          by_cases hrq : r.1 = q_act
          · have hNotAll : ¬ ∀ s : Label B, s.1 = 1 → f s = σ → matterBlock ctx.T r s = 0 :=
              fun hAllS => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, hAllS⟩)
            push_neg at hNotAll
            obtain ⟨s, hs1, hfs, hTsNe⟩ := hNotAll
            by_contra hTaNe
            exact hTsNe (hNo r a s hrq ha.1 hs1 ha.2 hfs hTaNe)
          · apply c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp
            rw [ha.2, ← hqSign]
            exact qubit_sign_ne_of_ne hrq
        rw [hTa0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
      rw [← hOnlyR0, hAll]
      by_cases hab : a = b'
      · subst hab; simp [P0act, ha]
      · simp [P0act, hab]
    · -- When `¬ (a.1 = 0 ∧ f a = σ)`, `P0act a b' = 0` AND every `r ∈ R0` kills `a`!
      have hP0 : P0act a b' = 0 := by
        by_cases hab : a = b'
        · subst hab; simp [P0act, ha]
        · simp [P0act, Matrix.diagonal_apply_ne _ hab]
      rw [hP0]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr' := (Finset.mem_filter.mp hr).2
      rw [compressedEffect_entry_eq_trace_matterBlock]
      have hTa0 : matterBlock ctx.T r a = 0 := by
        by_cases hfa : f a = σ
        · have ha1 : a.1 = 1 := by
            rcases qubit_eq_zero_or_one a.1 with h0 | h1
            · exact (ha ⟨h0, hfa⟩).elim
            · exact h1
          exact hr'.2 a ha1 hfa
        · apply c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp
          rw [hr'.1, hqSign]
          intro hEq
          have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
          exact hfa (mul_left_cancel₀ hε0 hEq.symm)
      rw [hTa0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  -- 3. Now show `P0inact := diag(i => if i.1 = 0 ∧ f i ≠ σ then 1 else 0)` lies in
  --    `span ℝ {D_r(T) | r.1 ≠ q_act}` via dimension count on `S_inact`!
  let S_inact : Finset (Label B) := Finset.univ.filter fun i : Label B => f i ≠ σ
  let O_inact : Finset (Label B) := Finset.univ.filter fun r : Label B => r.1 ≠ q_act
  have hCardSinact : S_inact.card = Fintype.card B := by
    let eB : B ≃ {i : Label B // i ∈ S_inact} := {
      toFun := fun b =>
        if h0 : f (0, b) ≠ σ then ⟨(0, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        else ⟨(1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          push_neg at h0
          have h1 : f (1, b) = -f (0, b) := by
            have := congrArg Neg.neg (hOpp b); simpa using this.symm
          rw [h1, h0]; exact (sign_ne_neg_self hσ).symm⟩⟩
      invFun := fun i => i.1.2
      left_inv := fun b => by by_cases h0 : f (0, b) ≠ σ <;> simp [h0]
      right_inv := fun ⟨⟨q, b⟩, hi⟩ => by
        have hne : f (q, b) ≠ σ := (Finset.mem_filter.mp hi).2
        rcases qubit_eq_zero_or_one q with rfl | rfl
        · simp [hne]
        · have h0 : f (0, b) = σ := by
            have h1 : f (1, b) = -σ := by
              rcases hf (1, b) with h | h <;> rcases hσ with rfl | rfl <;> simp_all
            rw [hOpp b, h1, neg_neg]
          simp [h0]
    }
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr eB).symm
  have hCardOinact : O_inact.card = Fintype.card B := by
    let q_in : Qubit := if q_act = 0 then 1 else 0
    have hqInNe : q_in ≠ q_act := by
      dsimp only [q_in]; rcases qubit_eq_zero_or_one q_act with h | h <;> rw [h] <;> decide
    let eO : B ≃ {r : Label B // r ∈ O_inact} := {
      toFun := fun b => ⟨(q_in, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqInNe⟩⟩
      invFun := fun r => r.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨q, b⟩, hr⟩ => by
        have hne : q ≠ q_act := (Finset.mem_filter.mp hr).2
        have hqEq : q = q_in := by
          dsimp only [q_in]
          rcases qubit_eq_zero_or_one q with rfl | rfl <;>
            rcases qubit_eq_zero_or_one q_act with hq | hq <;> simp_all
        subst hqEq; rfl
    }
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr eO).symm
  -- Every `D_r(T)` with `r ∈ O_inact` lies in `W_inact := span ℝ {E_{ii} | i ∈ S_inact}`!
  let W_inact : Submodule ℝ (BusMat B) :=
    Submodule.span ℝ (Set.range fun i : S_inact => Matrix.single i.1 i.1 (1 : ℂ))
  have hFinrankW : Module.finrank ℝ W_inact = Fintype.card B := by
    have hLIW : LinearIndependent ℝ (fun i : S_inact => Matrix.single i.1 i.1 (1 : ℂ)) :=
      (diagUnits_linearIndependent_fintype (Label B)).comp Subtype.val Subtype.val_injective
    let bW := Module.Basis.span hLIW
    rw [Module.finrank_eq_card_basis bW, Fintype.card_coe, hCardSinact]
  have hDrMemW : ∀ r : O_inact, compressedEffect ctx.ω.matrix ctx.T r.1 ∈ W_inact := by
    intro ⟨r, hr⟩
    have hrNe : r.1 ≠ q_act := (Finset.mem_filter.mp hr).2
    have hEq : compressedEffect ctx.ω.matrix ctx.T r =
        ∑ i : S_inact, (compressedEffect ctx.ω.matrix ctx.T r i.1 i.1).re •
          Matrix.single i.1 i.1 (1 : ℂ) := by
      ext a b'
      rw [Matrix.sum_apply]
      by_cases hab : a = b'
      · subst hab
        by_cases haIn : a ∈ S_inact
        · rw [Finset.sum_eq_single (⟨a, haIn⟩ : S_inact)]
          · simp only [Matrix.smul_apply, Matrix.single_apply_same, Complex.real_smul, mul_one]
            have hHerm := compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T r
            have hStar := congrFun (congrFun hHerm.eq a) a
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at hStar
            exact (Complex.conj_eq_iff_re.mp hStar).symm
          · intro i _ hia
            have hne : i.1 ≠ a := fun h => hia (Subtype.ext h)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hfa : f a = σ := by
            by_contra hne; exact haIn (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
          have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f a := by
            rw [hfa, ← hqSign]; exact qubit_sign_ne_of_ne hrNe
          have hZero : compressedEffect ctx.ω.matrix ctx.T r a a = 0 := by
            rw [compressedEffect_entry_eq_trace_matterBlock,
              c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
              Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
          rw [hZero]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.1 ≠ a := fun h => haIn (h ▸ i.2)
          simp [hne]
      · -- Off-diagonal entry `(a, b')`: either `a ∉ S_inact` (mismatched row `r`) OR `a ∈ S_inact` (isolated vertex of `H`!)
        have hRHS0 : (∑ i : S_inact, ((compressedEffect ctx.ω.matrix ctx.T r i.1 i.1).re •
            Matrix.single i.1 i.1 (1 : ℂ)) a b') = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp only [Matrix.smul_apply, Matrix.single_apply, Complex.real_smul]
          by_cases h1 : i.1 = a ∧ i.1 = b'
          · exact (hab (h1.1.symm.trans h1.2)).elim
          · simp [h1]
        rw [hRHS0]
        by_cases haIn : a ∈ S_inact
        · have hIso := (c1_inactive_sign_isolated_mem_kernel ctx H hk f σ hH1 hH2
            (Ne.symm hab) (Finset.mem_filter.mp haIn).2).1
          have hTr := hIso.1 r
          rwa [trace_mul_single_eq] at hTr
        · have hfa : f a = σ := by
            by_contra hne; exact haIn (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
          have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f a := by
            rw [hfa, ← hqSign]; exact qubit_sign_ne_of_ne hrNe
          rw [compressedEffect_entry_eq_trace_matterBlock,
            c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
            Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    rw [hEq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- `{D_r(T)}_{r ∈ O_inact}` are `|B|` linearly independent vectors inside `W_inact` (dim `|B|`), so they SPAN `W_inact`!
  let V_inact : Submodule ℝ (BusMat B) :=
    Submodule.span ℝ (Set.range fun r : O_inact => compressedEffect ctx.ω.matrix ctx.T r.1)
  have hVleW : V_inact ≤ W_inact := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hDrMemW r)
  have hLIV : LinearIndependent ℝ (fun r : O_inact => compressedEffect ctx.ω.matrix ctx.T r.1) :=
    hNAT1.comp (fun r : O_inact => some r.1) (fun r₁ r₂ h => Subtype.ext (Option.some_injective _ h))
  have hFinrankV : Module.finrank ℝ V_inact = Fintype.card B := by
    let bV := Module.Basis.span hLIV
    rw [Module.finrank_eq_card_basis bV, Fintype.card_coe, hCardOinact]
  have hVeqW : V_inact = W_inact := Submodule.eq_of_le_of_finrank_eq hVleW (hFinrankV.trans hFinrankW.symm)
  -- Therefore `P0inact := diag(i => if i.1 = 0 ∧ f i ≠ σ then 1 else 0) ∈ V_inact`!
  let P0inact : BusMat B := Matrix.diagonal fun i : Label B => if i.1 = 0 ∧ f i ≠ σ then (1 : ℂ) else 0
  have hP0inactMemW : P0inact ∈ W_inact := by
    have hEq : P0inact = ∑ i : S_inact, (if i.1.1 = 0 then (1 : ℝ) else 0) •
        Matrix.single i.1 i.1 (1 : ℂ) := by
      ext a b'
      rw [Matrix.sum_apply]
      by_cases hab : a = b'
      · subst hab
        by_cases haIn : a ∈ S_inact
        · rw [Finset.sum_eq_single (⟨a, haIn⟩ : S_inact)]
          · have hfa : f a ≠ σ := (Finset.mem_filter.mp haIn).2
            by_cases ha0 : a.1 = 0 <;> simp [P0inact, ha0, hfa]
          · intro i _ hia
            have hne : i.1 ≠ a := fun h => hia (Subtype.ext h)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hfa : f a = σ := by
            by_contra hne; exact haIn (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
          simp only [P0inact, Matrix.diagonal_apply_eq, hfa, ne_eq, not_true_eq_false, and_false,
            ite_false]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : i.1 ≠ a := fun h => haIn (h ▸ i.2)
          simp [hne]
      · simp only [P0inact, Matrix.diagonal_apply_ne _ hab]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Matrix.smul_apply, Matrix.single_apply]
        by_cases h1 : i.1 = a ∧ i.1 = b'
        · exact (hab (h1.1.symm.trans h1.2)).elim
        · simp [h1]
    rw [hEq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hP0inactMemV : P0inact ∈ V_inact := hVeqW.symm ▸ hP0inactMemW
  -- 4. Combine `P0act ∈ span {D_r}` and `P0inact ∈ span {D_r}` to put `orderProj 0 ∈ span {D_r}` — contradicting `NAT-1`!
  let SpanD : Submodule ℝ (BusMat B) :=
    Submodule.span ℝ (Set.range (compressedEffect ctx.ω.matrix ctx.T))
  have hP0actMem : P0act ∈ SpanD := by
    rw [← hSumR0]
    exact Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨r, rfl⟩
  have hP0inactMem : P0inact ∈ SpanD :=
    Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨r.1, rfl⟩) hP0inactMemV
  have hOrderEq : orderProj (B := B) 0 = P0act + P0inact := by
    ext a b'
    by_cases hab : a = b'
    · subst hab
      by_cases ha0 : a.1 = 0 <;> by_cases hfa : f a = σ <;>
        simp [orderProj, P0act, P0inact, ha0, hfa]
    · simp [orderProj, P0act, P0inact, Matrix.diagonal_apply_ne _ hab]
  have hOrderMem : orderProj (B := B) 0 ∈ SpanD := by
    rw [hOrderEq]; exact Submodule.add_mem _ hP0actMem hP0inactMem
  -- Contradict `hNAT1 : LinearIndependent ℝ (Option.elim' (orderProj 0) (compressedEffect ω T))`!
  change orderProj (B := B) 0 ∈ Submodule.span ℝ (Set.range (compressedEffect ctx.ω.matrix ctx.T)) at hOrderMem
  rw [← Fintype.range_linearCombination ℝ (compressedEffect ctx.ω.matrix ctx.T)] at hOrderMem
  obtain ⟨c, hc⟩ := hOrderMem
  have hZeroComb : Fintype.linearCombination ℝ (Option.elim' (orderProj (B := B) 0)
      (compressedEffect ctx.ω.matrix ctx.T)) (Option.elim' (-1 : ℝ) c) = 0 := by
    rw [Fintype.linearCombination_apply, Fintype.sum_option]
    change (-1 : ℝ) • orderProj (B := B) 0 +
      (∑ r : Label B, c r • compressedEffect ctx.ω.matrix ctx.T r) = 0
    have hc' : (∑ r : Label B, c r • compressedEffect ctx.ω.matrix ctx.T r) = orderProj (B := B) 0 := by
      simpa [Fintype.linearCombination_apply] using hc
    rw [hc', neg_one_smul, neg_add_cancel]
  have hNone0 := (Fintype.linearIndependent_iff.mp hNAT1) (Option.elim' (-1 : ℝ) c) hZeroComb none
  norm_num at hNone0

/-- **COROLLARY (`2 ≤ Fintype.card B` FOR ALL OF CELL 1, BOTH CROSS AND NO-CROSS `H`!):** -/
theorem c1_bus_card_ge_two
    (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    2 ≤ Fintype.card B := by
  obtain ⟨σ, hσ, hH1, hH2⟩ :=
    c1_H_one_sign_support ctx H hH hd hn hk Ktilde f hf hKth hKtcomm ε hε hKsc ωinv hωinv hCmp
  obtain ⟨_, t₀, s₀, _, ht0, hs1, hft, hfs, _, _⟩ :=
    c1_sameSign_crossOrder_coarrival ctx H hd hn hk Ktilde f hf hOpp ε hε hKsc
      ωinv hωinv hCmp σ hσ hH1 hH2
  have hNeB : t₀.2 ≠ s₀.2 := by
    intro hEq
    have htEq : t₀ = (0, t₀.2) := Prod.ext ht0 rfl
    have hsEq : s₀ = (1, t₀.2) := Prod.ext hs1 hEq.symm
    rw [htEq] at hft; rw [hsEq] at hfs
    have h01 := hOpp t₀.2
    rw [hft, hfs] at h01
    exact sign_ne_neg_self hσ h01
  exact Fintype.one_lt_card_iff.mpr ⟨t₀.2, s₀.2, hNeB⟩

end Cell1OneSignAndCoarrival

/-! ## Section 3: Exact Cell-1 `D^k * T` Intertwining & Clocked-Square `T * D^k * T` Laws -/

section Cell1ClockedSquareLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **EXACT CELL-1 `D^k * T` BLOCK INTERTWINING LAW (ALL `k : ℕ`, ALL `|B| ≥ 1`):**
Because `T` maps `S_+` into `O_0` and `S_-` into `O_1`, `D^k * T` acts on every block `(r, c)` by
`((LA r.1)^k ⊗ₖ (LB r.1)^k) * matterBlock ctx.T r c`, and vanishes whenever `r.1` mismatches `ε * f c`! -/
theorem c1_D_pow_mul_T_matterBlock
    (ctx : QuantumContext B) (k : ℕ) (r c : Label B) :
    matterBlock ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * ctx.T) r c =
      (((ctx.LA r.1) ^ k) ⊗ₖ ((ctx.LB r.1) ^ k)) * matterBlock ctx.T r c := by
  rw [matterBlock_mul_eq, Finset.sum_eq_single r]
  · rw [matterBlock_sharedTemporalOp_pow, if_pos rfl]
  · intro t _ htr
    rw [matterBlock_sharedTemporalOp_pow, if_neg (Ne.symm htr), Matrix.zero_mul]
  · simp

/-- **EXACT CELL-1 CLOCKED-SQUARE `T * D^k * T` BLOCK COLLAPSE (ALL `k : ℕ`, ALL `|B| ≥ 1`):**
For ANY `k : ℕ`, ANY active-order row `r` (`r.1 = q_act`), and ANY input column `c`:
- If `f c = σ`: `(T * D^k * T)_{r, c} = ∑_{t : t.1 = q_act ∧ f t = σ} T_{r, t} * ((LA q_act)^k ⊗ₖ (LB q_act)^k) * T_{t, c}`.
- If `f c ≠ σ`: `(T * D^k * T)_{r, c} = ∑_{s : s.1 ≠ q_act ∧ f s = σ} T_{r, s} * ((LA s.1)^k ⊗ₖ (LB s.1)^k) * T_{s, c}`. -/
theorem c1_T_D_pow_T_block_collapse
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (k : ℕ) {r c : Label B}
    (hr : r.1 = if ε * σ = 1 then 0 else 1) :
    let q_act : Qubit := if ε * σ = 1 then 0 else 1
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    (f c = σ →
      matterBlock (ctx.T * D ^ k * ctx.T) r c =
        ∑ t ∈ Finset.univ.filter (fun t : Label B => t.1 = q_act ∧ f t = σ),
          matterBlock ctx.T r t * (((ctx.LA t.1) ^ k) ⊗ₖ ((ctx.LB t.1) ^ k)) *
            matterBlock ctx.T t c) ∧
    (f c ≠ σ →
      matterBlock (ctx.T * D ^ k * ctx.T) r c =
        ∑ s ∈ Finset.univ.filter (fun s : Label B => s.1 ≠ q_act ∧ f s = σ),
          matterBlock ctx.T r s * (((ctx.LA s.1) ^ k) ⊗ₖ ((ctx.LB s.1) ^ k)) *
            matterBlock ctx.T s c) := by
  intro q_act D
  have hεσ : ε * σ = 1 ∨ ε * σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
  have hqSign : (if q_act = 0 then (1 : ℂ) else -1) = ε * σ := by
    dsimp only [q_act]; rcases hεσ with h | h <;> rw [h] <;> norm_num
  have hMulAssoc : ctx.T * D ^ k * ctx.T = ctx.T * (D ^ k * ctx.T) := Matrix.mul_assoc _ _ _
  have hExpand : matterBlock (ctx.T * D ^ k * ctx.T) r c =
      ∑ t : Label B, matterBlock ctx.T r t * (((ctx.LA t.1) ^ k) ⊗ₖ ((ctx.LB t.1) ^ k)) *
        matterBlock ctx.T t c := by
    rw [hMulAssoc, matterBlock_mul_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [c1_D_pow_mul_T_matterBlock, Matrix.mul_assoc]
  constructor
  · intro hfc
    rw [hExpand]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    by_cases hft : f t = σ
    · have htNe : t.1 ≠ q_act := fun htq => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htq, hft⟩)
      have hMis : (if t.1 = 0 then (1 : ℂ) else -1) ≠ ε * f c := by
        rw [hfc, ← hqSign]; exact qubit_sign_ne_of_ne htNe
      rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
        Matrix.mul_zero]
    · have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f t := by
        rw [hr, hqSign]
        intro hEq
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact hft (mul_left_cancel₀ hε0 hEq.symm)
      rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
        Matrix.zero_mul, Matrix.zero_mul]
  · intro hfcNe
    rw [hExpand]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
    by_cases hfs : f s = σ
    · have hsEq : s.1 = q_act := by
        by_contra hsNe
        exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsNe, hfs⟩)
      have hMis : (if s.1 = 0 then (1 : ℂ) else -1) ≠ ε * f c := by
        rw [hsEq, hqSign]
        intro hEq
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact hfcNe (mul_left_cancel₀ hε0 hEq.symm)
      rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
        Matrix.mul_zero]
    · have hMis : (if r.1 = 0 then (1 : ℂ) else -1) ≠ ε * f s := by
        rw [hr, hqSign]
        intro hEq
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact hfs (mul_left_cancel₀ hε0 hEq.symm)
      rw [c1_mismatched_matterBlock_eq_zero ctx Ktilde f hf ε hKsc ωinv hωinv hCmp hMis,
        Matrix.zero_mul, Matrix.zero_mul]

/-- **UNIVERSAL `T * D^k * T` POPULATION & `4 × 4` MATTER ANNIHILATION ON EVERY `f`-SEPARATED PAIR (ALL `k : ℕ`, ALL `|B| ≥ 1`):**
Directly kills the exact Phase-0A countermodel `C1_14_CTRL_ZZ_YY_Fin2` (at `k = 1`, which passes
100% of degree-1 words and 100% of pure powers `T^n`) and `C1_15_CTRL_ZZ_YY_Fin4`! -/
theorem c1_T_D_pow_T_pop_and_matter_ann
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (k : ℕ) {a b : Label B} (hfab : f a ≠ f b) :
    let W := ctx.T * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * ctx.T
    (∀ r : Label B, (ctx.ω.matrix * ((matterBlock W r b)ᴴ * matterBlock W r a)).trace = 0) ∧
    (∑ r : Label B, matterBlock W r a * ctx.ω.matrix * (matterBlock W r b)ᴴ) = 0 := by
  intro W
  have hW : W ∈ ctx.G := ctx_T_D_pow_T_mem_G ctx k
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) :=
    hCompare_single_mem_kernel_of_f_ne ctx Ktilde f hf hKth hKtcomm hCmp hfab
  refine ⟨fun r => ?_, ctx_hAnn_single_busPartialTrace_eq_zero ctx hW hX⟩
  have hPop := (ctx.hAnn W hW _ hX).2 r
  rw [trace_mul_single_eq, compressedEffect_entry_eq_trace_matterBlock] at hPop
  exact hPop

/-- **EXACT CELL-1 `T * D^k * T` NON-VANISHING AT THE GUARANTEED COARRIVAL ROW `r₀` (ALL `k : ℕ`, ALL `|B| ≥ 1`, BOTH CROSS AND NO-CROSS `H`!):**
At the guaranteed active-order coarrival row `r₀` (`r₀.1 = q_act`), for EVERY `k : ℕ`, BOTH the
active-sign sector `{a | f a = σ}` AND the inactive-sign sector `{b | f b ≠ σ}` have a STRICTLY
NONZERO `4 × 4` block in row `r₀` of `ctx.T * D^k * ctx.T`! -/
theorem c1_T_D_pow_T_coarrival_row_nonzero
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKsc : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (ωinv : Matter) (hωinv : ctx.ω.matrix * ωinv = 1)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    {r₀ t₀ s₀ : Label B}
    (hr0 : r₀.1 = if ε * σ = 1 then 0 else 1)
    (ht0 : t₀.1 = 0) (hs1 : s₀.1 = 1) (hft : f t₀ = σ) (hfs : f s₀ = σ)
    (hTtNe : matterBlock ctx.T r₀ t₀ ≠ 0) (hTsNe : matterBlock ctx.T r₀ s₀ ≠ 0)
    (k : ℕ) :
    let W := ctx.T * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * ctx.T
    (∃ a : Label B, f a = σ ∧ matterBlock W r₀ a ≠ 0) ∧
    (∃ b : Label B, f b ≠ σ ∧ matterBlock W r₀ b ≠ 0) := by
  intro W
  let q_act : Qubit := if ε * σ = 1 then 0 else 1
  have hεσ : ε * σ = 1 ∨ ε * σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
  have hqSign : (if q_act = 0 then (1 : ℂ) else -1) = ε * σ := by
    dsimp only [q_act]; rcases hεσ with h | h <;> rw [h] <;> norm_num
  have hLkUnit : ∀ q : Qubit,
      (((ctx.LA q) ^ k) ⊗ₖ ((ctx.LB q) ^ k)) * ((((ctx.LA q) ^ k) ⊗ₖ ((ctx.LB q) ^ k)))ᴴ = (1 : Matter) := by
    intro q
    have hL1 : (ctx.LA q ⊗ₖ ctx.LB q) * (ctx.LA q ⊗ₖ ctx.LB q)ᴴ = (1 : Matter) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit q).2, (ctx.hLB_unit q).2]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
    have hPowEq : (((ctx.LA q) ^ k) ⊗ₖ ((ctx.LB q) ^ k) : Matter) = (ctx.LA q ⊗ₖ ctx.LB q) ^ k := by
      induction k with
      | zero =>
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, ha, hb]
      | succ m ih =>
        rw [pow_succ, pow_succ, pow_succ, ← ih, ← Matrix.mul_kronecker_mul]
    rw [hPowEq]
    clear hPowEq
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (ctx.LA q ⊗ₖ ctx.LB q), hL1, Matrix.one_mul, ih]
  -- Helper: given a subset `U ⊆ {u | u.1 = q_u ∧ f u = σ}` and `S_col = {c | ε * f c = sign(q_u)}`,
  -- prove `∑ c ∈ S_col, W_{r₀, c} * W_{r₀, c}ᴴ = ∑ u ∈ U, T_{r₀, u} * T_{r₀, u}ᴴ`!
  have hSumNorm : ∀ (q_u : Qubit) (S_col U : Finset (Label B)),
      (∀ u ∈ U, u.1 = q_u) →
      (S_col = Finset.univ.filter fun c : Label B => ε * f c = if q_u = 0 then (1 : ℂ) else -1) →
      (∀ c ∈ S_col, matterBlock W r₀ c =
        ∑ u ∈ U, matterBlock ctx.T r₀ u * (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k)) *
          matterBlock ctx.T u c) →
      (∑ c ∈ S_col, matterBlock W r₀ c * (matterBlock W r₀ c)ᴴ) =
        ∑ u ∈ U, matterBlock ctx.T r₀ u * (matterBlock ctx.T r₀ u)ᴴ := by
    intro q_u S_col U hUq hScol hColl
    calc (∑ c ∈ S_col, matterBlock W r₀ c * (matterBlock W r₀ c)ᴴ)
        = ∑ c ∈ S_col,
            (∑ u ∈ U, matterBlock ctx.T r₀ u * (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k)) *
              matterBlock ctx.T u c) *
            (∑ v ∈ U, (matterBlock ctx.T v c)ᴴ *
              (((ctx.LA v.1) ^ k) ⊗ₖ ((ctx.LB v.1) ^ k))ᴴ * (matterBlock ctx.T r₀ v)ᴴ) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [hColl c hc, Matrix.conjTranspose_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ u ∈ U, ∑ v ∈ U,
            matterBlock ctx.T r₀ u * (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k)) *
              (∑ c ∈ S_col, matterBlock ctx.T u c * (matterBlock ctx.T v c)ᴴ) *
              (((ctx.LA v.1) ^ k) ⊗ₖ ((ctx.LB v.1) ^ k))ᴴ * (matterBlock ctx.T r₀ v)ᴴ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Finset.sum_mul, Matrix.mul_assoc]
      _ = ∑ u ∈ U, matterBlock ctx.T r₀ u * (matterBlock ctx.T r₀ u)ᴴ := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.sum_eq_single u]
          · have hRow := c1_block_row_unitarity ctx Ktilde f hf ε hKsc ωinv hωinv hCmp u u
            rw [hUq u hu] at hRow
            rw [hScol, hRow, if_pos rfl, Matrix.mul_one]
            calc matterBlock ctx.T r₀ u * (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k)) *
                  (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k))ᴴ * (matterBlock ctx.T r₀ u)ᴴ
                = matterBlock ctx.T r₀ u *
                    ((((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k)) *
                      (((ctx.LA u.1) ^ k) ⊗ₖ ((ctx.LB u.1) ^ k))ᴴ) *
                    (matterBlock ctx.T r₀ u)ᴴ := by simp only [Matrix.mul_assoc]
              _ = matterBlock ctx.T r₀ u * (matterBlock ctx.T r₀ u)ᴴ := by
                    rw [hLkUnit u.1, Matrix.mul_one]
          · intro v _ hvu
            have hRow := c1_block_row_unitarity ctx Ktilde f hf ε hKsc ωinv hωinv hCmp u v
            rw [hUq u hu] at hRow
            rw [hScol, hRow, if_neg (Ne.symm hvu), Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
          · intro h; exact (h hu).elim
  -- Branch 1: `a` with `f a = σ` (`q_u = q_act`)
  have hBranchAct : ∃ a : Label B, f a = σ ∧ matterBlock W r₀ a ≠ 0 := by
    let U_act := Finset.univ.filter (fun u : Label B => u.1 = q_act ∧ f u = σ)
    let S_act := Finset.univ.filter (fun c : Label B => ε * f c = if q_act = 0 then (1 : ℂ) else -1)
    have hMemS : ∀ c, c ∈ S_act ↔ f c = σ := by
      intro c
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, hqSign]
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      exact ⟨fun h => mul_left_cancel₀ hε0 h, fun h => by rw [h]⟩
    have hEq := hSumNorm q_act S_act U_act (fun u hu => (Finset.mem_filter.mp hu).2.1) rfl
      (fun c hc => (c1_T_D_pow_T_block_collapse ctx Ktilde f hf ε hε hKsc ωinv hωinv hCmp σ hσ k hr0).1
        ((hMemS c).mp hc))
    have hExU : ∃ u₀ ∈ U_act, matterBlock ctx.T r₀ u₀ ≠ 0 := by
      rcases qubit_eq_zero_or_one q_act with hq0 | hq1
      · exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.trans hq0.symm, hft⟩, hTtNe⟩
      · exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.trans hq1.symm, hfs⟩, hTsNe⟩
    obtain ⟨u₀, hu₀, hTu₀⟩ := hExU
    have hNz : (∑ c ∈ S_act, matterBlock W r₀ c * (matterBlock W r₀ c)ᴴ) ≠ 0 := by
      rw [hEq]
      exact sum_mul_conjTranspose_ne_zero_of_exists_ne_zero U_act (matterBlock ctx.T r₀) hu₀ hTu₀
    by_contra hAll; push_neg at hAll
    apply hNz
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [hAll c ((hMemS c).mp hc), Matrix.zero_mul]
  -- Branch 2: `b` with `f b ≠ σ` (`q_u = q_inact := if q_act = 0 then 1 else 0`)
  have hBranchInact : ∃ b : Label B, f b ≠ σ ∧ matterBlock W r₀ b ≠ 0 := by
    let q_in : Qubit := if q_act = 0 then 1 else 0
    have hqInNe : q_in ≠ q_act := by
      dsimp only [q_in]; rcases qubit_eq_zero_or_one q_act with h | h <;> rw [h] <;> decide
    have hqInSign : (if q_in = 0 then (1 : ℂ) else -1) = -(ε * σ) := by
      dsimp only [q_in]
      rcases qubit_eq_zero_or_one q_act with hq0 | hq1
      · rw [hq0] at hqSign ⊢; simp only [ite_true, one_ne_zero, ite_false] at hqSign ⊢
        rw [← hqSign]
      · rw [hq1] at hqSign ⊢; simp only [one_ne_zero, ite_false, ite_true] at hqSign ⊢
        rw [← hqSign]; norm_num
    let U_in := Finset.univ.filter (fun u : Label B => u.1 ≠ q_act ∧ f u = σ)
    let S_in := Finset.univ.filter (fun c : Label B => ε * f c = if q_in = 0 then (1 : ℂ) else -1)
    have hMemS : ∀ c, c ∈ S_in ↔ f c ≠ σ := by
      intro c
      simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, hqInSign]
      constructor
      · intro hEq hfc
        rw [hfc] at hEq
        exact sign_ne_neg_self hεσ hEq
      · intro hNe
        have hfc : f c = -σ := by
          rcases sign_eq_or_eq_neg (hf c) hσ with h | h
          · exact (hNe h).elim
          · exact h
        rw [hfc, mul_neg]
    have hUq : ∀ u ∈ U_in, u.1 = q_in := by
      intro u hu
      have hne := (Finset.mem_filter.mp hu).2.1
      dsimp only [q_in]
      rcases qubit_eq_zero_or_one u.1 with h0 | h1 <;>
        rcases qubit_eq_zero_or_one q_act with hq0 | hq1 <;> simp_all
    have hEq := hSumNorm q_in S_in U_in hUq rfl
      (fun c hc => (c1_T_D_pow_T_block_collapse ctx Ktilde f hf ε hε hKsc ωinv hωinv hCmp σ hσ k hr0).2
        ((hMemS c).mp hc))
    have hExU : ∃ u₀ ∈ U_in, matterBlock ctx.T r₀ u₀ ≠ 0 := by
      rcases qubit_eq_zero_or_one q_act with hq0 | hq1
      · exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs1, hq0]; decide, hfs⟩, hTsNe⟩
      · exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht0, hq1]; decide, hft⟩, hTtNe⟩
    obtain ⟨u₀, hu₀, hTu₀⟩ := hExU
    have hNz : (∑ c ∈ S_in, matterBlock W r₀ c * (matterBlock W r₀ c)ᴴ) ≠ 0 := by
      rw [hEq]
      exact sum_mul_conjTranspose_ne_zero_of_exists_ne_zero U_in (matterBlock ctx.T r₀) hu₀ hTu₀
    by_contra hAll; push_neg at hAll
    apply hNz
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [hAll c ((hMemS c).mp hc), Matrix.zero_mul]
  exact ⟨hBranchAct, hBranchInact⟩

end Cell1ClockedSquareLaws

/-! ## Section 4: Direct `False` & Standalone Chart-Level `11 / 1000` Returns -/

section Cell1Returns

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **DIRECT `False` FROM ANY `T * D^k * T` VIOLATION ON ANY `f`-SEPARATED PAIR (ALL `k : ℕ`, ALL `|B| ≥ 1`, ALL `r_op ∈ {1,2,3,4}`):**
Directly kills the exact Phase-0A countermodel `C1_14_CTRL_ZZ_YY_Fin2` (at `k = 1`, which survives
100% of degree-1 words and 100% of pure powers `T^n`) and `C1_15_CTRL_ZZ_YY_Fin4`! -/
theorem c1_false_of_exists_T_D_pow_T_pop_or_matter_ne_zero
    (ctx : QuantumContext B) (Ktilde : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hHit : ∃ (k : ℕ) (a b : Label B), f a ≠ f b ∧
      let W := ctx.T * (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k * ctx.T
      ((∃ r : Label B, (ctx.ω.matrix * ((matterBlock W r b)ᴴ * matterBlock W r a)).trace ≠ 0) ∨
       (∑ r : Label B, matterBlock W r a * ctx.ω.matrix * (matterBlock W r b)ᴴ) ≠ 0)) :
    False := by
  obtain ⟨k, a, b, hfab, hFail⟩ := hHit
  have hAnn := c1_T_D_pow_T_pop_and_matter_ann ctx Ktilde f hf hKth hKtcomm hCmp k hfab
  rcases hFail with ⟨r, hrNe⟩ | hMatNe
  · exact hrNe (hAnn.1 r)
  · exact hMatNe hAnn.2

/-- **STANDALONE CHART-LEVEL `11 / 1000` RETURN (`T * D^k * T` OR Existential-Pair Adjoint / `T²`):**
Covers 16/16 exact `ℚ(i)` Phase-0A Cell-1 instances (including `C1_14_CTRL_ZZ_YY_Fin2`,
`C1_15_CTRL_ZZ_YY_Fin4`, `C1_16_CTRL_CNOT_NPT_Fin2`, and `|B| = 3` no-cross `C1_11/12`) directly
inside `IGGI_A_C1_SCALAR_K_FULL_RANK` at the original `1/100, 1/1000` thresholds! -/
theorem quantum_strict_b2_r2_iggi_c1_not_gie_of_exists_T_D_pow_T_or_adj
    (m : ConcreteSemantics.Model) {rest : ℕ} [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest)) (H : BusMat (Fin rest))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : Label (Fin rest) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hHit :
      (∃ (k : ℕ) (a b : Label (Fin rest)), f a ≠ f b ∧
        let W := ctx.T * (sharedTemporalOp (B := Fin rest) ctx.LA ctx.LB) ^ k * ctx.T
        ((∃ r : Label (Fin rest), (ctx.ω.matrix * ((matterBlock W r b)ᴴ * matterBlock W r a)).trace ≠ 0) ∨
         (∑ r : Label (Fin rest), matterBlock W r a * ctx.ω.matrix * (matterBlock W r b)ᴴ) ≠ 0)) ∨
      (∃ p₀ p₁ : Label (Fin rest), p₀ ≠ p₁ ∧ H p₀ p₁ = 0 ∧
        ((∃ a : Label (Fin rest), (ctx.ω.matrix * (matterBlock ctx.T p₀ a * (matterBlock ctx.T p₁ a)ᴴ)).trace ≠ 0) ∨
         adjSectorSum ctx p₀ p₁ 0 + adjSectorSum ctx p₀ p₁ 1 ≠ 0 ∨
         adjSectorSum ctx p₀ p₁ 0 * (relativeClockA ctx ⊗ₖ relativeClockB ctx) ≠
           (relativeClockA ctx ⊗ₖ relativeClockB ctx) * adjSectorSum ctx p₀ p₁ 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hHit with hTDT | hAdj
  · exact (c1_false_of_exists_T_D_pow_T_pop_or_matter_ne_zero ctx Ktilde f hf hKth hKtcomm hCmp hTDT).elim
  · exact (ctx_false_of_exists_missing_edge_adj_pop_sum_or_clock_comm_ne_zero ctx H hk hAdj).elim

end Cell1Returns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Close
