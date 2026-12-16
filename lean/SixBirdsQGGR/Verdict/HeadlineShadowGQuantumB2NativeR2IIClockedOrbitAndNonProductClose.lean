import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard

/-!
# Clocked-Orbit `False` Closures, Arbitrary-`|B|` Product-Unitary Elimination, and
Non-Product Reached-Order Schur Positivity for `V2.V.ROWS.Q.2.II`

**Wave:** `WAVE-20261202B-II-CLOCKED-ORBIT-AND-NONPRODUCT-SCHUR-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.II` | **Route:** `ROUTE-II-REACHED-ORDER-SCHUR` (Round 12)
**Strictly Additive Child of Frozen Module #193** (`HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur.lean`).

## Mathematical Architecture (Arbitrary Finite Nonempty `B`, Literal `1 / 100, 1 / 1000`)

1. **Section 1 — Unconditional Same-Sign Cross-Order Coarrival Necessity (Scalar `K`, Zero `hNoCross`):**
   - Transfers the `|B| < |B| + 1` rank-nullity theorem to `V2.V.ROWS.Q.2.II` (ZERO `hNoCross`!):
     under scalar `K` on `supp(ω)` (`Ktilde * ω = ± ω`), every admitted strict-B2 Type-II context
     MUST possess an output row `r` and same-sign cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1,
     f i = f j`) with `D_r i i ≠ 0 ∧ D_r j j ≠ 0` and `T_{r,i} ω ≠ 0 ∧ T_{r,j} ω ≠ 0`.
   - Exports standalone model-level literal `1/100, 1/1000` exclusion
     `quantum_model_strict_b2_r2_ii_not_gie_of_scalarK_no_sameSign_coarrival`.

2. **Section 2 — UNCONDITIONAL Arbitrary-`|B|` Product-Unitary Direct `False` Closure (Drops `hNoSameOrder`!):**
   - Proves `ctx_strict_b2_false_of_product_unitary`: on ANY finite nonempty bus `B`, ANY separable
     `ω` (singular or full-rank), ANY unitaries `U_m, V_b` with `ctx.T = U_m ⊗ₖ V_b`, strict B2 is
     IMPOSSIBLE (`False`) with **ZERO `hNoSameOrder`**, **ZERO `|B| = 2`**, **ZERO clocks**!
   - Proof: `T = U_m ⊗ₖ V_b` forces scalar `K`, Section 1 forces a same-sign cross-order coarrival
     `(r₀, i₀, j₀)` which forces a cross-order edge `H j₀ i₀ ≠ 0`, and the 2-entry kernel probe
     `X := H j₀ i₀ • E_{r₁', r₀'} - H r₀' r₁' • E_{i₀, j₀} ∈ Ker_T` under `W = ctx.Tᴴ` forces `V_b`
     to be monomial, hence `H ∈ Ker_T`, contradicting `H ≠ 0`.
   - Exports standalone model-level literal `1/100, 1/1000` exclusion
     `quantum_model_strict_b2_r2_ii_not_gie_of_product_unitary`.

3. **Section 3 — Universal Orbit Proportionality, Canonical Cross-Order Anti-Hermitian Partner
   `X_anti = [P_0, H]`, and Full-Rank / Exact-Block-Support Scalar-`K` `Tᴴ` Rigidity:**
   - Proves `ctx_orbit_offdiag_proportional_to_H`: for EVERY `W ∈ ctx.G`, `r : Label B`,
     `offdiag(D_r^W) ∈ ℂ • H` (`H a₀ b₀ * D_r^W a b = H a b * D_r^W a₀ b₀`).
   - Defines `crossOrderAntiPartner H := orderProj 0 * H * orderProj 1 - orderProj 1 * H * orderProj 0`,
     proves `crossOrderAntiPartner_mem_kernel` unconditionally, and proves exact `W * D^s` and
     `W * (Dᴴ)^s` matter + population annihilation (`ctx_crossOrderAntiPartner_clock_annihilation`).
   - Proves `ctx_scalarK_adjoint_block_orthogonality_of_crossOrder_edge` (and automatic full-rank
     `ω` adapter `mismatched_matterBlock_eq_zero_of_omega_invertible`): under scalar `K`, any
     cross-order edge of `H`, and exact mismatched-block vanishing, EVERY `D_i^{Tᴴ}` is strictly
     diagonal AND every off-diagonal `Tᴴ` matter sum `∑ i, T_{r₁,i}ᴴ ω T_{r₀,i}` vanishes!

4. **Section 4 — Clocked-Orbit `D^s * W` Order-Contrast Commutant & Separable Relative-Clock Law:**
   - Proves `[signedClockPowPosII ctx s, orderResolvedReadoutII ctx W X 0] = 0` and
     `[signedClockPowNegII ctx s, orderResolvedReadoutII ctx W X 0] = 0` for ALL `W ∈ ctx.G`,
     `X ∈ Ker_T`, `s : ℕ` (ZERO `hNoCross`!).
   - Proves `ctx_false_of_relativeClockAB_scalar_on_omega` directly from `ctx.hSep +
     ctx.hTO_not_same_ray_A + ctx.hTO_not_prop.1`: NO `QuantumContext` can have
     `(relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix`, closing the
     `<T, D>` resonant-state loophole unconditionally!

5. **Section 5 — Arbitrary-`K` Two-Sign-Active `H` Exact `X_0` `W`-Matter Balance (All `W ∈ ctx.G`):**
   - Proves `twoSignProbeII f H ∈ Ker_T` and exact `W`-matter balance
     `Tr(H_-²) • Φ_W(H_+) = Tr(H_+²) • Φ_W(H_-)` for EVERY `W ∈ ctx.G` (arbitrary/non-scalar `K`,
     arbitrary `|B|`), plus standalone model-level literal `1/100, 1/1000` exclusion.

6. **Section 6 — Non-Product Reached-Order Schur Closures (`reachedOrderSchurForm ⪰ 0`):**
   - Wires Module #193's independent `block2x2_posSemidef_of_contraction_plus_residual` directly
     into `(reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef`.
   - Proves that EVERY arbitrary-length one-site circuit (`allSiteA` OR `allSiteB`, arbitrary `|B|`,
     arbitrary `K`, arbitrary separable `ω`) satisfies `(reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef`
     for all `s ∈ {1, -1}` and all sector `z`, exporting standalone model-level literal `1/100, 1/1000`
     exclusion `quantum_model_strict_b2_r2_ii_not_gie_of_oneSite_circuit`.

7. **Section 7 — Upgraded Unified Master Return (`r2_ii_clocked_orbit_and_nonproduct_schur_close`):**
   - Strictly subsumes Module #193's `r2_ii_reached_sector_schur_or_signed_defect` at literal
     `1 / 100, 1 / 1000` with ZERO `hOrbitSepExit` and ZERO `hStrictII_data`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

/-! ### Private Algebraic Helpers (Hoisted to Top-Level to Avoid Universe-Commit Bugs) -/

private lemma qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma star_mul_self_re_eq_normSq_II (z : ℂ) : (star z * z).re = Complex.normSq z := by
  have h := Complex.mul_conj z
  rw [mul_comm] at h
  simpa [Complex.star_def] using congrArg Complex.re h

private lemma trace_conjTranspose_mul_self_re_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) :
    ((Mᴴ * M).trace).re = ∑ i : ι, ∑ j : ι, Complex.normSq (M j i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    star_mul_self_re_eq_normSq_II (M j i)

private lemma trace_conjTranspose_mul_self_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) : (Mᴴ * M).trace = 0 ↔ M = 0 := by
  constructor
  · intro hTr
    have hRe : (Mᴴ * M).trace.re = 0 := by rw [hTr]; rfl
    rw [trace_conjTranspose_mul_self_re_eq] at hRe
    have hZero : ∀ i j : ι, Complex.normSq (M j i) = 0 := by
      intro i j
      have h1 : ∑ k : ι, Complex.normSq (M k i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg _))).mp hRe i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg _)).mp h1 j (Finset.mem_univ j)
    ext j i
    exact Complex.normSq_eq_zero.mp (hZero i j)
  · rintro rfl; simp

private lemma posSemidef_exists_herm_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : A.PosSemidef) :
    ∃ S : CMatrix ι ι, S.IsHermitian ∧ S * S = A :=
  ⟨CFC.sqrt A,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)⟩

private lemma compressedEffect_entry_eq_trace_matterBlock_II
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : Gate B) (r a b : Label B) :
    compressedEffect ctx.ω.matrix W r a b =
      (matterBlock W r b * ctx.ω.matrix * (matterBlock W r a)ᴴ).trace := by
  have hInner (p q : Path) :
      (Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * W) (q, a) (p, b) =
        ∑ x : Path, star (W (x, r) (q, a)) * W (x, r) (p, b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro y _ hy; apply Finset.sum_eq_zero; intro m _; simp [hy]
      · intro h; exact (h (Finset.mem_univ x)).elim
    · intro m _ hm
      have h0 : (∑ y : Whole (Label B),
          star (W y (q, a)) * ((if y.1 = x then (1 : ℂ) else 0) *
            if r = y.2 ∧ r = m then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => by
          have hRm : ¬ (r = y.2 ∧ r = m) := fun h => hm h.2.symm
          rw [if_neg hRm, mul_zero, mul_zero]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp only [compressedEffect]
  simp_rw [hInner, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matterBlock, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma matterBlock_mul_omega_eq_zero_of_compressedEffect_diag_eq_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (r i : Label B)
    (hDiag : compressedEffect ctx.ω.matrix ctx.T r i i = 0) :
    matterBlock ctx.T r i * ctx.ω.matrix = 0 := by
  have hTr0 : (matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r i)ᴴ).trace = 0 := by
    rw [← compressedEffect_entry_eq_trace_matterBlock_II]
    exact hDiag
  obtain ⟨S, hSH, hSsq⟩ := posSemidef_exists_herm_sqrt ctx.ω.positive
  have hMS : (matterBlock ctx.T r i * S) = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]
    calc
      ((matterBlock ctx.T r i * S)ᴴ * (matterBlock ctx.T r i * S)).trace
          = ((matterBlock ctx.T r i * S) * (matterBlock ctx.T r i * S)ᴴ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (matterBlock ctx.T r i * (S * S) * (matterBlock ctx.T r i)ᴴ).trace := by
            rw [Matrix.conjTranspose_mul, hSH.eq]
            simp only [Matrix.mul_assoc]
      _ = (matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r i)ᴴ).trace := by
            rw [hSsq]
      _ = 0 := hTr0
  calc
    matterBlock ctx.T r i * ctx.ω.matrix
        = (matterBlock ctx.T r i * S) * S := by rw [← hSsq, Matrix.mul_assoc]
    _ = 0 := by rw [hMS, Matrix.zero_mul]

private lemma compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (r a b : Label B)
    (hZero : matterBlock ctx.T r b * ctx.ω.matrix = 0 ∨
      matterBlock ctx.T r a * ctx.ω.matrix = 0) :
    compressedEffect ctx.ω.matrix ctx.T r a b = 0 := by
  rw [compressedEffect_entry_eq_trace_matterBlock_II]
  rcases hZero with hb | ha
  · rw [hb, Matrix.zero_mul, Matrix.trace_zero]
  · have ha' : ctx.ω.matrix * (matterBlock ctx.T r a)ᴴ = 0 := by
      have h1 := congrArg Matrix.conjTranspose ha
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
        ctx.ω.positive.isHermitian.eq] using h1
    rw [Matrix.mul_assoc, ha', Matrix.mul_zero, Matrix.trace_zero]

private lemma sum_compressedEffect_eq_one_univ
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) :
    ∑ r : Label B, compressedEffect ctx.ω.matrix ctx.T r = 1 :=
  sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit ctx.T ctx.hT_mem).1

private lemma pow_mem_G
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) :
    ∀ s : ℕ, W ^ s ∈ ctx.G
  | 0 => by simpa using ctx.hG_one
  | n + 1 => by
      rw [pow_succ]
      exact ctx.hG_mul _ (pow_mem_G ctx hW n) W hW

private lemma pow_unitary_left_q (U : QMat) (hU : Uᴴ * U = 1) :
    ∀ s : ℕ, (U ^ s)ᴴ * U ^ s = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n)ᴴ,
        pow_unitary_left_q U hU n, Matrix.one_mul, hU]

private lemma pow_unitary_right_q (U : QMat) (hU : U * Uᴴ = 1) :
    ∀ s : ℕ, U ^ s * (U ^ s)ᴴ = 1
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n),
        pow_unitary_right_q U hU n, Matrix.one_mul, hU]

private lemma kron_pow_eq_q (A B_m : QMat) :
    ∀ s : ℕ, (A ⊗ₖ B_m) ^ s = (A ^ s) ⊗ₖ (B_m ^ s)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ, pow_succ, kron_pow_eq_q A B_m n, ← Matrix.mul_kronecker_mul]

private lemma sharedTemporalOp_pow_eq
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (s : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s =
      sharedTemporalOp (B := B) (fun c => ctx.LA c ^ s) (fun c => ctx.LB c ^ s) := by
  induction s with
  | zero =>
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp only [pow_zero, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, orderProj, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hm : m1 = m2
    · subst hm
      rw [Finset.sum_eq_single m1.1]
      · rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ m1.1)).elim
    · simp [hm]
  | succ n ih =>
    rw [pow_succ, ih]
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    have hMul :
        (sharedTemporalOp (B := B) (fun c => ctx.LA c ^ n) (fun c => ctx.LB c ^ n) *
          sharedTemporalOp (B := B) ctx.LA ctx.LB) (p1, m1) (p2, m2) =
        ∑ x : Path, ∑ k : Label B,
          (∑ c : Qubit, ((ctx.LA c ^ n) ⊗ₖ (ctx.LB c ^ n)) p1 x *
            if m1 = k then if m1.1 = c then (1 : ℂ) else 0 else 0) *
          (∑ d : Qubit, (ctx.LA d ⊗ₖ ctx.LB d) x p2 *
            if k = m2 then if k.1 = d then (1 : ℂ) else 0 else 0) := by
      simp only [Matrix.mul_apply, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        orderProj, Matrix.diagonal_apply]
      rw [Fintype.sum_prod_type]
    have hL :
        (∑ x : Path, ∑ k : Label B,
            (∑ c : Qubit, ((ctx.LA c ^ n) ⊗ₖ (ctx.LB c ^ n)) p1 x *
              if m1 = k then if m1.1 = c then (1 : ℂ) else 0 else 0) *
            (∑ d : Qubit, (ctx.LA d ⊗ₖ ctx.LB d) x p2 *
              if k = m2 then if k.1 = d then (1 : ℂ) else 0 else 0)) =
        (if m1 = m2 then
          (((ctx.LA m1.1 ^ n) ⊗ₖ (ctx.LB m1.1 ^ n)) * (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1)) p1 p2
        else 0) := by
      have hInner (x : Path) :
          (∑ k : Label B,
              (∑ c : Qubit, ((ctx.LA c ^ n) ⊗ₖ (ctx.LB c ^ n)) p1 x *
                if m1 = k then if m1.1 = c then (1 : ℂ) else 0 else 0) *
              (∑ d : Qubit, (ctx.LA d ⊗ₖ ctx.LB d) x p2 *
                if k = m2 then if k.1 = d then (1 : ℂ) else 0 else 0)) =
          if m1 = m2 then
            ((ctx.LA m1.1 ^ n) ⊗ₖ (ctx.LB m1.1 ^ n)) p1 x * (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) x p2
          else 0 := by
        rw [Finset.sum_eq_single m1]
        · have h1 : (∑ c : Qubit, ((ctx.LA c ^ n) ⊗ₖ (ctx.LB c ^ n)) p1 x *
              if m1 = m1 then if m1.1 = c then (1 : ℂ) else 0 else 0) =
              ((ctx.LA m1.1 ^ n) ⊗ₖ (ctx.LB m1.1 ^ n)) p1 x := by
            rw [Finset.sum_eq_single m1.1]
            · simp
            · intro c _ hc; simp [Ne.symm hc]
            · intro h; exact (h (Finset.mem_univ m1.1)).elim
          rw [h1]
          by_cases hm : m1 = m2
          · subst hm
            have h2 : (∑ d : Qubit, (ctx.LA d ⊗ₖ ctx.LB d) x p2 *
                if m1 = m1 then if m1.1 = d then (1 : ℂ) else 0 else 0) =
                (ctx.LA m1.1 ⊗ₖ ctx.LB m1.1) x p2 := by
              rw [Finset.sum_eq_single m1.1]
              · simp
              · intro d _ hd; simp [Ne.symm hd]
              · intro h; exact (h (Finset.mem_univ m1.1)).elim
            rw [h2]; simp
          · have h2 : (∑ d : Qubit, (ctx.LA d ⊗ₖ ctx.LB d) x p2 *
                if m1 = m2 then if m1.1 = d then (1 : ℂ) else 0 else 0) = 0 :=
              Finset.sum_eq_zero fun d _ => by simp [hm]
            rw [h2, mul_zero, if_neg hm]
        · intro k _ hkm1
          have h1 : (∑ c : Qubit, ((ctx.LA c ^ n) ⊗ₖ (ctx.LB c ^ n)) p1 x *
              if m1 = k then if m1.1 = c then (1 : ℂ) else 0 else 0) = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [Ne.symm hkm1]
          rw [h1, zero_mul]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      simp_rw [hInner]
      by_cases hm : m1 = m2
      · simp [hm, Matrix.mul_apply]
      · simp [hm]
    rw [hMul, hL]
    by_cases hm : m1 = m2
    · subst hm
      rw [if_pos rfl, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
      simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
        Matrix.diagonal_apply]
      symm
      rw [Finset.sum_eq_single m1.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ m1.1)).elim
    · rw [if_neg hm]
      simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
        Matrix.diagonal_apply]
      symm
      exact Finset.sum_eq_zero fun c _ => by simp [hm]

private lemma sharedTemporalOp_conjTranspose_eq
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (LA LB : Qubit → QMat) :
    (sharedTemporalOp (B := B) LA LB)ᴴ =
      sharedTemporalOp (B := B) (fun c => (LA c)ᴴ) (fun c => (LB c)ᴴ) := by
  ext ⟨p1, m1⟩ ⟨p2, m2⟩
  simp only [sharedTemporalOp, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hm : m2 = m1
  · subst hm
    by_cases hc : m2.1 = c <;> simp [hc, mul_comm]
  · simp [hm, Ne.symm hm]

/-! ## Section 1: Unconditional Same-Sign Cross-Order Coarrival Necessity (Scalar `K`, Zero `hNoCross`) -/

section ScalarKCoarrivalNecessity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Diagonal projector onto `Order q ∩ {i | f i = σ}`. -/
def activeSignOrderProjII (f : Label B → ℂ) (σ : ℂ) (q : Qubit) : BusMat B :=
  Matrix.diagonal (fun i : Label B => if i.1 = q ∧ f i = σ then (1 : ℂ) else 0)

/-- Bijection `B ≃ {i : Label B // f i = σ}` under `hf` and `hOpp`. -/
private def activeSignEquivII (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b)) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    B ≃ {i : Label B // f i = σ} where
  toFun b :=
    if h0 : f (0, b) = σ then ⟨(0, b), h0⟩
    else ⟨(1, b), by
      have h1 : f (1, b) = -f (0, b) := by
        have := congrArg Neg.neg (hOpp b); simpa using this.symm
      rw [h1]
      rcases hf (0, b) with h | h <;> rcases hσ with rfl | rfl
      · exact absurd h h0
      · rw [h]
      · rw [h]; norm_num
      · exact absurd h h0⟩
  invFun x := x.1.2
  left_inv b := by by_cases h0 : f (0, b) = σ <;> simp [h0]
  right_inv x := by
    rcases x with ⟨⟨q, b⟩, hqb⟩
    rcases qubit_eq_zero_or_one q with rfl | rfl
    · simp [hqb]
    · have h0ne : f (0, b) ≠ σ := by
        rw [hOpp b, hqb]
        rcases hσ with rfl | rfl <;> norm_num
      simp [h0ne]

/-- **RANK-NULLITY OBSTRUCTION (`|B| < |B| + 1`, ZERO `hNoCross`):**
Under scalar `K`, active sign `σ ∈ {±1}` carrying `H`, and matched output order `q_match`,
`activeSignOrderProjII f σ 0` CANNOT lie in the span of the `|B|` matched population effects
`{D_{(q_match, b)}^T | b : B}`! -/
theorem ctx_false_of_scalarK_activeSign_orderSplit_in_span_II (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hHsupp : ∀ i j : Label B, H i j ≠ 0 → f i = σ ∧ f j = σ)
    (q_match : Qubit)
    (hMisKill : ∀ r i : Label B, r.1 ≠ q_match → f i = σ →
      matterBlock ctx.T r i * ctx.ω.matrix = 0)
    (hInSpan : activeSignOrderProjII f σ 0 ∈
      Submodule.span ℂ (Set.range fun b : B =>
        compressedEffect ctx.ω.matrix ctx.T (q_match, b))) :
    False := by
  let S := {i : Label B // f i = σ}
  let mkX : (S → ℂ) × ℂ →ₗ[ℂ] BusMat B :=
    { toFun := fun p =>
        Matrix.diagonal (fun i : Label B => if h : f i = σ then p.1 ⟨i, h⟩ else 0) + p.2 • H
      map_add' := fun p q => by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : f i = σ <;> (simp [h]; ring)
        · simp [hij]; ring
      map_smul' := fun a p => by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases h : f i = σ <;> (simp [h]; ring)
        · simp [hij]; ring }
  let L : (S → ℂ) × ℂ →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun p b =>
        (compressedEffect ctx.ω.matrix ctx.T (q_match, b) * mkX p).trace
      map_add' := fun p q => by
        ext b; simp only [Pi.add_apply, map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun a p => by
        ext b
        simp only [Pi.smul_apply, smul_eq_mul, map_smul, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply] }
  have hCardS : Fintype.card S = Fintype.card B :=
    (Fintype.card_congr (activeSignEquivII f hf hOpp σ hσ)).symm
  have hLt : Module.finrank ℂ (B → ℂ) < Module.finrank ℂ ((S → ℂ) × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Module.finrank_self]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hCardS]
    omega
  have hNotInj : ¬ Function.Injective L := fun hInj =>
    not_le_of_gt hLt (LinearMap.finrank_le_finrank_of_injective hInj)
  have hKerNeBot : LinearMap.ker L ≠ ⊥ := fun hBot => hNotInj (LinearMap.ker_eq_bot.mp hBot)
  obtain ⟨p, hpMem, hpNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  have hpZero : ∀ b : B, (compressedEffect ctx.ω.matrix ctx.T (q_match, b) * mkX p).trace = 0 :=
    fun b => congrFun (LinearMap.mem_ker.mp hpMem) b
  let X : BusMat B := mkX p
  have hXsupp : ∀ i j : Label B, X i j ≠ 0 → f i = σ ∧ f j = σ := by
    intro i j hXij
    by_cases hij : i = j
    · subst hij
      have hHii : H i i = 0 := hd i
      by_cases h : f i = σ
      · exact ⟨h, h⟩
      · exfalso; apply hXij; simp [X, mkX, h, hHii]
    · have hHne : H i j ≠ 0 := by
        intro h0; apply hXij; simp [X, mkX, hij, h0]
      exact hHsupp i j hHne
  have hAllPop : ∀ r : Label B, (compressedEffect ctx.ω.matrix ctx.T r * X).trace = 0 := by
    intro r
    by_cases hr : r.1 = q_match
    · have hrEq : r = (q_match, r.2) := Prod.ext hr rfl
      rw [hrEq]; exact hpZero r.2
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hXba : X b a = 0
      · simp [hXba]
      · have hfb := (hXsupp b a hXba).1
        have hD0 := compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero ctx r a b
          (Or.inl (hMisKill r b hr hfb))
        simp [hD0]
  have hSpanZero : ∀ M ∈ Submodule.span ℂ (Set.range fun b : B =>
      compressedEffect ctx.ω.matrix ctx.T (q_match, b)), (M * X).trace = 0 := by
    intro M hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨b, rfl⟩; exact hpZero b
    · simp
    · intro x y _ _ hx hy; rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro a x _ hx; rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
  have hP0Zero : (orderProj (B := B) 0 * X).trace = 0 := by
    have hEq : (orderProj (B := B) 0 * X).trace = (activeSignOrderProjII f σ 0 * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj,
        activeSignOrderProjII, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab
        by_cases hXaa : X a a = 0
        · simp [hXaa]
        · have hfa := (hXsupp a a hXaa).1; simp [hfa]
      · simp [hab]
    rw [hEq]
    exact hSpanZero _ hInSpan
  have hTrXZero : X.trace = 0 := by
    have hSum1 := sum_compressedEffect_eq_one_univ ctx
    calc X.trace = ((1 : BusMat B) * X).trace := by rw [Matrix.one_mul]
      _ = ((∑ r : Label B, compressedEffect ctx.ω.matrix ctx.T r) * X).trace := by rw [hSum1]
      _ = ∑ r : Label B, (compressedEffect ctx.ω.matrix ctx.T r * X).trace := by
        rw [Finset.sum_mul, Matrix.trace_sum]
      _ = 0 := Finset.sum_eq_zero fun r _ => hAllPop r
  have hP1Zero : (orderProj (B := B) 1 * X).trace = 0 := by
    have hAdd : orderProj (B := B) 0 + orderProj (B := B) 1 = (1 : BusMat B) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        rcases qubit_eq_zero_or_one a.1 with ha | ha <;> simp [orderProj, ha]
      · simp [orderProj, hab]
    have hSumTr : (orderProj (B := B) 0 * X).trace + (orderProj (B := B) 1 * X).trace = 0 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, hAdd, Matrix.one_mul, hTrXZero]
    rw [hP0Zero, zero_add] at hSumTr
    exact hSumTr
  have hXKern : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨hAllPop, fun c => ?_⟩
    rcases qubit_eq_zero_or_one c with rfl | rfl
    · exact hP0Zero
    · exact hP1Zero
  have ⟨hXdiag, hHXtr⟩ := (hk X).mp hXKern
  have hp1Zero : p.1 = 0 := by
    ext ⟨i, hi⟩
    have hDi := hXdiag i
    simp [X, mkX, hi, hd i] at hDi
    exact hDi
  have hXeq : X = p.2 • H := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : f i = σ <;> simp [X, mkX, hp1Zero, hd i]
    · simp [X, mkX, hij]
  rw [hXeq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hHXtr
  have hp2Zero : p.2 = 0 :=
    (mul_eq_zero.mp hHXtr).resolve_right (trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn)
  exact hpNe (Prod.ext hp1Zero hp2Zero)

/-- **UNCONDITIONAL DIRECT `False` — SCALAR `K` WITHOUT SAME-SIGN CROSS-ORDER COARRIVAL
(ARBITRARY FINITE NONEMPTY `B`, ZERO `hNoCross`, ZERO `hOrbitSepExit`, ZERO CLOCKS!):** -/
theorem ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hNoCoarr : ¬ ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    False := by
  have hDecouple : ∀ i j : Label B, f i ≠ f j → H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare
  have hOneSign := ctx_strict_b2_scalar_K_single_sector_H ctx H hH hd hn hk f hf Ktilde hKh hKsq
    hComm hCompare ε hε hScalar
  have ⟨σ, hσ, hHsupp⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = σ ∧ f j = σ) := by
    rcases hOneSign with hPos0 | hNeg0
    · refine ⟨-1, Or.inr rfl, fun i j hHij => ?_⟩
      have hfi : f i = -1 := by
        rcases hf i with h1 | hm1
        · exfalso
          have hfj : f j = 1 := by
            by_contra hne; exact hHij (hDecouple i j (by rw [h1]; exact Ne.symm hne))
          have hEntry := congrFun (congrFun hPos0 ⟨i, h1⟩) ⟨j, hfj⟩
          exact hHij (by simpa [sectorH] using hEntry)
        · exact hm1
      have hfj : f j = -1 := by
        by_contra hne; exact hHij (hDecouple i j (by rw [hfi]; exact Ne.symm hne))
      exact ⟨hfi, hfj⟩
    · refine ⟨1, Or.inl rfl, fun i j hHij => ?_⟩
      have hfi : f i = 1 := by
        rcases hf i with h1 | hm1
        · exact h1
        · exfalso
          have hfj : f j = -1 := by
            by_contra hne; exact hHij (hDecouple i j (by rw [hm1]; exact Ne.symm hne))
          have hEntry := congrFun (congrFun hNeg0 ⟨i, hm1⟩) ⟨j, hfj⟩
          exact hHij (by simpa [sectorH] using hEntry)
      have hfj : f j = 1 := by
        by_contra hne; exact hHij (hDecouple i j (by rw [hfi]; exact Ne.symm hne))
      exact ⟨hfi, hfj⟩
  have hMisBase : ∀ r i : Label B, f i ≠ ε * physicalSign r.1 →
      matterBlock ctx.T r i * ctx.ω.matrix = 0 :=
    fun r i hNe => matterBlock_mul_omega_eq_zero_of_ne_scalar_K ctx f hf Ktilde hKh hKsq hComm
      hCompare ε hScalar r i hNe
  have ⟨q_match, hMisKill, hMatchKillOther⟩ : ∃ q_match : Qubit,
      (∀ r i : Label B, r.1 ≠ q_match → f i = σ → matterBlock ctx.T r i * ctx.ω.matrix = 0) ∧
      (∀ r i : Label B, r.1 = q_match → f i ≠ σ → matterBlock ctx.T r i * ctx.ω.matrix = 0) := by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl
    · refine ⟨0, fun r i hr hi => hMisBase r i ?_, fun r i hr hi => hMisBase r i ?_⟩
      · have hr1 : r.1 = 1 := (qubit_eq_zero_or_one r.1).resolve_left hr
        rw [hi, hr1]; simp [physicalSign]; norm_num
      · rw [hr]; simp [physicalSign]; exact hi
    · refine ⟨1, fun r i hr hi => hMisBase r i ?_, fun r i hr hi => hMisBase r i ?_⟩
      · have hr0 : r.1 = 0 := (qubit_eq_zero_or_one r.1).resolve_right hr
        rw [hi, hr0]; simp [physicalSign]; norm_num
      · rw [hr]; simp [physicalSign]; exact hi
    · refine ⟨1, fun r i hr hi => hMisBase r i ?_, fun r i hr hi => hMisBase r i ?_⟩
      · have hr0 : r.1 = 0 := (qubit_eq_zero_or_one r.1).resolve_right hr
        rw [hi, hr0]; simp [physicalSign]; norm_num
      · rw [hr]; simp [physicalSign]; exact hi
    · refine ⟨0, fun r i hr hi => hMisBase r i ?_, fun r i hr hi => hMisBase r i ?_⟩
      · have hr1 : r.1 = 1 := (qubit_eq_zero_or_one r.1).resolve_left hr
        rw [hi, hr1]; simp [physicalSign]; norm_num
      · rw [hr]; simp [physicalSign]; exact hi
  let R0 : Finset B := Finset.univ.filter fun b =>
    ∃ i : Label B, i.1 = 0 ∧ f i = σ ∧ compressedEffect ctx.ω.matrix ctx.T (q_match, b) i i ≠ 0
  have hProjEq : activeSignOrderProjII f σ 0 =
      ∑ b ∈ R0, compressedEffect ctx.ω.matrix ctx.T (q_match, b) := by
    have hSumAll := sum_compressedEffect_eq_one_univ ctx
    ext a b'
    simp only [activeSignOrderProjII, Matrix.diagonal_apply, Matrix.sum_apply]
    have hR0_vanish : ∀ b ∈ R0, ∀ i : Label B,
        (i.1 ≠ 0 ∨ f i ≠ σ) → matterBlock ctx.T (q_match, b) i * ctx.ω.matrix = 0 := by
      intro b hb i hi
      rcases hi with hi0 | hfi
      · by_cases hfi : f i = σ
        · have hi1 : i.1 = 1 := (qubit_eq_zero_or_one i.1).resolve_left hi0
          obtain ⟨i0, hi0_ord, hi0_f, hi0_ne⟩ := (Finset.mem_filter.mp hb).2
          have hDi0 : compressedEffect ctx.ω.matrix ctx.T (q_match, b) i i = 0 := by
            by_contra hIne
            exact hNoCoarr ⟨(q_match, b), i0, i, hi0_ord, hi1, hi0_f.trans hfi.symm, hi0_ne, hIne⟩
          exact matterBlock_mul_omega_eq_zero_of_compressedEffect_diag_eq_zero ctx (q_match, b) i hDi0
        · exact hMatchKillOther (q_match, b) i rfl hfi
      · exact hMatchKillOther (q_match, b) i rfl hfi
    by_cases hGood : a.1 = 0 ∧ f a = σ
    · have hRestZero : ∀ r : Label B, (r.1 ≠ q_match ∨ r.2 ∉ R0) →
          compressedEffect ctx.ω.matrix ctx.T r a b' = 0 := by
        intro r hr
        apply compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero ctx r a b'
        right
        rcases hr with hrq | hrb
        · exact hMisKill r a hrq hGood.2
        · by_cases hq : r.1 = q_match
          · have hrEq : r = (q_match, r.2) := Prod.ext hq rfl
            rw [hrEq]
            have hDa0 : compressedEffect ctx.ω.matrix ctx.T (q_match, r.2) a a = 0 := by
              by_contra hAne
              exact hrb (Finset.mem_filter.mpr ⟨Finset.mem_univ r.2, ⟨a, hGood.1, hGood.2, hAne⟩⟩)
            exact matterBlock_mul_omega_eq_zero_of_compressedEffect_diag_eq_zero ctx
              (q_match, r.2) a hDa0
          · exact hMisKill r a hq hGood.2
      have hAllEntry := congrFun (congrFun hSumAll a) b'
      simp only [Matrix.sum_apply, Matrix.one_apply] at hAllEntry
      rw [Fintype.sum_prod_type] at hAllEntry
      have hOnlyQ : ∑ q : Qubit, ∑ s : B, compressedEffect ctx.ω.matrix ctx.T (q, s) a b' =
          ∑ s : B, compressedEffect ctx.ω.matrix ctx.T (q_match, s) a b' := by
        rw [Finset.sum_eq_single q_match]
        · intro q _ hq
          exact Finset.sum_eq_zero fun s _ => hRestZero (q, s) (Or.inl hq)
        · intro h; exact (h (Finset.mem_univ q_match)).elim
      rw [hOnlyQ] at hAllEntry
      have hOnlyR0 : ∑ s : B, compressedEffect ctx.ω.matrix ctx.T (q_match, s) a b' =
          ∑ s ∈ R0, compressedEffect ctx.ω.matrix ctx.T (q_match, s) a b' := by
        symm
        refine Finset.sum_subset (Finset.subset_univ R0) fun s _ hs => ?_
        exact hRestZero (q_match, s) (Or.inr hs)
      rw [hOnlyR0] at hAllEntry
      by_cases hab : a = b'
      · subst hab; simp [hGood, hAllEntry]
      · simp [hab, hAllEntry]
    · have hL : (if a = b' then if a.1 = 0 ∧ f a = σ then (1 : ℂ) else 0 else 0) = 0 := by
        simp [hGood]
      rw [hL]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      apply compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero ctx (q_match, b) a b'
      right
      have hOr : a.1 ≠ 0 ∨ f a ≠ σ := by
        by_contra hN; push_neg at hN; exact hGood hN
      exact hR0_vanish b hb a hOr
  have hInSpan : activeSignOrderProjII f σ 0 ∈
      Submodule.span ℂ (Set.range fun b : B =>
        compressedEffect ctx.ω.matrix ctx.T (q_match, b)) := by
    rw [hProjEq]
    exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨b, rfl⟩
  exact ctx_false_of_scalarK_activeSign_orderSplit_in_span_II ctx H hH hd hn hk f hf hOpp
    σ hσ hHsupp q_match hMisKill hInSpan

/-- **POSITIVE CONTRAPOSITIVE (`ctx_exists_sameSign_crossOrder_coarrival_of_scalarK_II`):**
Every admitted strict-B2 Type-II context with scalar `K` on `supp(ω)` MUST contain an output
row `r` and cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1, f i = f j`) with BOTH
`D_r i i ≠ 0 ∧ D_r j j ≠ 0` and `matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
matterBlock ctx.T r j * ctx.ω.matrix ≠ 0`! -/
theorem ctx_exists_sameSign_crossOrder_coarrival_of_scalarK_II (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) :
    ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0 ∧
      matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
      matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 := by
  by_contra hNo
  apply ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II ctx H hH hd hn hk f hf hOpp
    Ktilde hKh hKsq hComm hCompare ε hε hScalar
  rintro ⟨r, i, j, hi0, hj1, hfij, hDi, hDj⟩
  have hTi : matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 := fun h0 =>
    hDi (compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero ctx r i i (Or.inl h0))
  have hTj : matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 := fun h0 =>
    hDj (compressedEffect_entry_eq_zero_of_matterBlock_mul_omega_zero ctx r j j (Or.inl h0))
  exact hNo ⟨r, i, j, hi0, hj1, hfij, hDi, hDj, hTi, hTj⟩

/-- **STANDALONE MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — SCALAR `K` + NO SAME-SIGN
CROSS-ORDER COARRIVAL (ARBITRARY `|B|`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_scalarK_no_sameSign_coarrival
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hNoCoarr : ∀ d : StrictIIContextData ctx,
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) ∧
      ¬ ∃ (r i j : Label (Fin rest)),
        i.1 = 0 ∧ j.1 = 1 ∧ d.f i = d.f j ∧
        compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
        compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  obtain ⟨⟨ε, hε, hScal⟩, hNo⟩ := hNoCoarr d
  exact (ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II ctx d.H d.hH d.hd d.hn d.hk
    d.f d.hf d.hOppBus d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hScal hNo).elim

end ScalarKCoarrivalNecessity

/-! ## Section 2: UNCONDITIONAL Arbitrary-`|B|` Product-Unitary Direct `False` Closure (ZERO `hNoSameOrder`!) -/

section UnconditionalProductUnitaryClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNCONDITIONAL DIRECT `False` CLOSURE — ALL PRODUCT UNITARIES `T = U_m ⊗ₖ V_b`
(ARBITRARY FINITE NONEMPTY `|B|`, ARBITRARY RANK `ω`, ARBITRARY `U_m, V_b`,
ZERO `hNoSameOrder`, ZERO `|B| = 2`, ZERO CLOCKS, ZERO `hOrbitSepExit`!):**
1. `T = U_m ⊗ₖ V_b` forces `V_bᴴ Z_ord V_b = c • diag(f)` AND `Ktilde * ω = c • ω` with `c ∈ {±1}`.
2. Section 1's rank-nullity coarrival theorem forces an output row `r₀` and cross-order pair
   `(i₀, j₀)` (`i₀.1 = 0, j₀.1 = 1, f i₀ = f j₀`) with `V_b r₀ i₀ ≠ 0 ∧ V_b r₀ j₀ ≠ 0`.
3. Hence `(D_{r₀}^T) j₀ i₀ = V_b r₀ i₀ * star (V_b r₀ j₀) ≠ 0`, forcing **`H j₀ i₀ ≠ 0`**.
4. For any `i, r₀' ≠ r₁'` with `V_b r₀' i ≠ 0 ∧ V_b r₁' i ≠ 0`, the 2-entry kernel probe
   `X := H j₀ i₀ • E_{r₁', r₀'} - H r₀' r₁' • E_{i₀, j₀} ∈ Ker_T` annihilates `D_i^{Tᴴ}`, while
   `(D_i^{Tᴴ}) j₀ i₀ = 0` (by `hSameOrderCol` since `j₀.1 ≠ i₀.1`), forcing
   `H j₀ i₀ * (V_b r₀' i * star (V_b r₁' i)) = 0`, contradiction!
5. Hence `V_b` is monomial ⇒ every `D_r^T` is diagonal ⇒ `H ∈ Ker_T` ⇒ `Tr(H²) = 0` ⇒ `False`! -/
theorem ctx_strict_b2_false_of_product_unitary (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (U_m : Matter) (V_b : BusMat B)
    (hUm : U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1)
    (hVb : V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1)
    (hTprod : ctx.T = U_m ⊗ₖ V_b) :
    False := by
  let Zord : BusMat B := Matrix.diagonal (fun r : Label B => physicalSign r.1)
  have hRefEq : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ (V_bᴴ * Zord * V_b) := by
    have hOutEq : outputOrderSign (M := Label B) Prod.fst = (1 : Matter) ⊗ₖ Zord := by
      ext ⟨p1, r1⟩ ⟨p2, r2⟩
      simp only [outputOrderSign, Zord, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hp : p1 = p2 <;> by_cases hr : r1 = r2
      · subst hp; subst hr; rcases r1 with ⟨ra, rb⟩; fin_cases ra <;> simp [physicalSign]
      · simp [hp, hr]
      · simp [hp, hr]
      · simp [hp, hr]
    unfold reachedOrderReflection
    rw [hTprod, hOutEq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUm.1]
  have hCmpProd : ctx.ω.matrix ⊗ₖ (V_bᴴ * Zord * V_b) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have h := hCompare
    rw [hRefEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h
    exact h
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Path, ctx.ω.matrix p₀ p₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    have hTr0 : ctx.ω.matrix.trace = 0 := Finset.sum_eq_zero fun p _ => hall p
    rw [ctx.ω.trace_one] at hTr0
    exact one_ne_zero hTr0
  let c : ℂ := (Ktilde * ctx.ω.matrix) p₀ p₀ / ctx.ω.matrix p₀ p₀
  have hVZV : V_bᴴ * Zord * V_b = c • Matrix.diagonal f := by
    ext i j
    have hEntry := congrFun (congrFun hCmpProd (p₀, i)) (p₀, j)
    simp only [Matrix.kroneckerMap_apply] at hEntry
    simp only [Matrix.smul_apply, smul_eq_mul, c]
    field_simp [hp₀]
    linear_combination hEntry
  -- Step 1: Derive scalar `Ktilde * ω = c • ω` with `c = 1 ∨ c = -1`!
  have hScalarK : Ktilde * ctx.ω.matrix = c • ctx.ω.matrix := by
    let i_any : Label B := (0, Classical.arbitrary B)
    have hfiNe : f i_any ≠ 0 := by
      rcases hf i_any with h | h <;> rw [h] <;> norm_num
    ext p q
    have hEntry := congrFun (congrFun hCmpProd (p, i_any)) (q, i_any)
    simp only [Matrix.kroneckerMap_apply, hVZV, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq] at hEntry
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_right_cancel₀ hfiNe (by linear_combination -hEntry)
  have hcSign : c = 1 ∨ c = -1 := by
    have hSq1 : (c * c) • ctx.ω.matrix = ctx.ω.matrix := by
      calc (c * c) • ctx.ω.matrix = c • (c • ctx.ω.matrix) := by rw [smul_smul]
        _ = c • (Ktilde * ctx.ω.matrix) := by rw [← hScalarK]
        _ = Ktilde * (c • ctx.ω.matrix) := by rw [Matrix.mul_smul]
        _ = Ktilde * (Ktilde * ctx.ω.matrix) := by rw [← hScalarK]
        _ = (Ktilde * Ktilde) * ctx.ω.matrix := by rw [Matrix.mul_assoc]
        _ = ctx.ω.matrix := by rw [hKsq, Matrix.one_mul]
    have hEntry := congrFun (congrFun hSq1 p₀) p₀
    simp only [Matrix.smul_apply, smul_eq_mul] at hEntry
    have hc2 : c * c = 1 := mul_right_cancel₀ hp₀ (by linear_combination hEntry)
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  -- Helper: exact `compressedEffect` on `ctx.T` for `T = U_m ⊗ₖ V_b`
  have hEffT (r a b : Label B) :
      compressedEffect ctx.ω.matrix ctx.T r a b = V_b r b * star (V_b r a) := by
    rw [compressedEffect_entry_eq_trace_matterBlock_II]
    have hBlk (k : Label B) : matterBlock ctx.T r k = V_b r k • U_m := by
      ext p q; simp [matterBlock, hTprod, Matrix.kroneckerMap_apply, mul_comm]
    rw [hBlk b, hBlk a, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hTrU : (U_m * ctx.ω.matrix * U_mᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hUm.1, Matrix.one_mul, ctx.ω.trace_one]
    rw [hTrU, mul_one, mul_comm]
  -- Step 2: Forced same-sign cross-order coarrival `(r₀, i₀, j₀)` from Section 1!
  obtain ⟨r₀, i₀, j₀, hi₀, hj₀, _hfij, hDi₀, hDj₀, _, _⟩ :=
    ctx_exists_sameSign_crossOrder_coarrival_of_scalarK_II ctx H hH hd hn hk f hf hOpp
      Ktilde hKh hKsq hComm hCompare c hcSign hScalarK
  have hVbi₀ : V_b r₀ i₀ ≠ 0 := by
    rw [hEffT] at hDi₀; exact (mul_ne_zero_iff.mp hDi₀).1
  have hVbj₀ : V_b r₀ j₀ ≠ 0 := by
    rw [hEffT] at hDj₀; exact (mul_ne_zero_iff.mp hDj₀).1
  have hi₀NeJ₀ : i₀ ≠ j₀ := by
    intro hEq; rw [hEq, hj₀] at hi₀; exact one_ne_zero hi₀
  -- Step 3: Cross-order coarrival forces `H j₀ i₀ ≠ 0`!
  have hHj₀i₀ : H j₀ i₀ ≠ 0 := by
    intro hH0
    let X₀ : BusMat B := Matrix.single i₀ j₀ (1 : ℂ)
    have hX₀Ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ := by
      refine (hk X₀).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X₀, Matrix.single_apply]
        have hNot : ¬ (i₀ = k ∧ j₀ = k) := fun ⟨ha, hb⟩ => hi₀NeJ₀ (ha.trans hb.symm)
        simp [hNot]
      · rw [show X₀ = Matrix.single i₀ j₀ (1 : ℂ) from rfl, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul]
        exact hH0
    have hPop := hX₀Ker.1 r₀
    rw [show X₀ = Matrix.single i₀ j₀ (1 : ℂ) from rfl, Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul, hEffT] at hPop
    rcases mul_eq_zero.mp hPop with h1 | h2
    · exact hVbi₀ h1
    · exact hVbj₀ (star_eq_zero.mp h2)
  -- Step 4: `Z_ord V_b = c • V_b diag(f)` forces every column of `V_b` onto a single order!
  have hZV : Zord * V_b = c • (V_b * Matrix.diagonal f) := by
    calc Zord * V_b = (V_b * V_bᴴ) * Zord * V_b := by rw [hVb.2, Matrix.one_mul]
      _ = V_b * (V_bᴴ * Zord * V_b) := by simp only [Matrix.mul_assoc]
      _ = V_b * (c • Matrix.diagonal f) := by rw [hVZV]
      _ = c • (V_b * Matrix.diagonal f) := Matrix.mul_smul _ _ _
  have hSameOrderCol (i r₁ r₂ : Label B) (h1 : V_b r₁ i ≠ 0) (h2 : V_b r₂ i ≠ 0) :
      r₁.1 = r₂.1 := by
    have hRow (r : Label B) : physicalSign r.1 * V_b r i = (c * f i) * V_b r i := by
      have h := congrFun (congrFun hZV r) i
      simp only [Zord, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal] at h
      linear_combination h
    have hEq : physicalSign r₁.1 = physicalSign r₂.1 :=
      (mul_right_cancel₀ h1 (hRow r₁)).trans (mul_right_cancel₀ h2 (hRow r₂)).symm
    rcases r₁ with ⟨a1, b1⟩; rcases r₂ with ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> simp [physicalSign] at hEq ⊢
    · norm_num at hEq
    · norm_num at hEq
  -- Exact `compressedEffect` on `ctx.Tᴴ` for `T = U_m ⊗ₖ V_b`
  have hEffTh (i a b : Label B) :
      compressedEffect ctx.ω.matrix ctx.Tᴴ i a b = V_b a i * star (V_b b i) := by
    have hMid : ctx.Tᴴᴴ * ((1 : Matter) ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ =
        (1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ) := by
      rw [Matrix.conjTranspose_conjTranspose, hTprod, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUm.2]
    have hLHS : compressedEffect ctx.ω.matrix ctx.Tᴴ i a b =
        ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          ((1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ)) (q, a) (p, b) := by
      change ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          (ctx.Tᴴᴴ * ((1 : Matter) ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ) (q, a) (p, b) = _
      rw [hMid]
    rw [hLHS]
    have hProd :
        (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
            ((1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ)) (q, a) (p, b)) =
        ctx.ω.matrix.trace * (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ) a b := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · simp
    rw [hProd, ctx.ω.trace_one, one_mul]
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    · intro k _ hki
      have hSum0 : (∑ x : Label B, V_b a x * if i = x ∧ i = k then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hki]
      rw [hSum0, zero_mul]
    · simp
  -- Step 5: 2-entry kernel probe `X := H j₀ i₀ • E_{r₂, r₁} - H r₁ r₂ • E_{i₀, j₀} ∈ Ker_T`
  -- proves every column of `V_b` has at most ONE nonzero entry (ZERO `hNoSameOrder` needed!)
  have hColAtMostOne (i r₁ r₂ : Label B) (h1 : V_b r₁ i ≠ 0) (h2 : V_b r₂ i ≠ 0) :
      r₁ = r₂ := by
    by_contra hNe
    let X : BusMat B :=
      H j₀ i₀ • Matrix.single r₂ r₁ (1 : ℂ) - H r₁ r₂ • Matrix.single i₀ j₀ (1 : ℂ)
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hk X).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        have hN1 : ¬ (r₂ = k ∧ r₁ = k) := fun ⟨ha, hb⟩ => hNe (hb.trans ha.symm)
        have hN2 : ¬ (i₀ = k ∧ j₀ = k) := fun ⟨ha, hb⟩ => hi₀NeJ₀ (ha.trans hb.symm)
        simp [hN1, hN2]
      · dsimp only [X]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
        ring
    have hAnnPop := (ctx.hAnn ctx.Tᴴ (ctx.hG_adj ctx.T ctx.hT_mem) X hXKer).2 i
    dsimp only [X] at hAnnPop
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul, hEffTh, hEffTh] at hAnnPop
    have hCrossZero : V_b j₀ i * star (V_b i₀ i) = 0 := by
      by_cases hj : V_b j₀ i = 0
      · simp [hj]
      · by_cases hi : V_b i₀ i = 0
        · simp [hi]
        · exfalso
          have hOrd := hSameOrderCol i j₀ i₀ hj hi
          rw [hj₀, hi₀] at hOrd
          exact one_ne_zero hOrd
    rw [hCrossZero, mul_zero, sub_zero] at hAnnPop
    rcases mul_eq_zero.mp hAnnPop with hH0 | hV0
    · exact hHj₀i₀ hH0
    · rcases mul_eq_zero.mp hV0 with h1z | h2z
      · exact h1 h1z
      · exact h2 (star_eq_zero.mp h2z)
  -- Step 6: `V_b` is monomial ⇒ every `D_r^T` is diagonal ⇒ `H ∈ Ker_T` ⇒ `False`!
  have hColExists (i : Label B) : ∃ r : Label B, V_b r i ≠ 0 := by
    by_contra hall; push_neg at hall
    have h1 := congrFun (congrFun hVb.1 i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply] at h1
    have h0 : (∑ r : Label B, star (V_b r i) * V_b r i) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [hall r]
    rw [h0] at h1; exact zero_ne_one h1
  choose φ hφ using hColExists
  have hColUnique (i r : Label B) (hr : V_b r i ≠ 0) : r = φ i :=
    hColAtMostOne i r (φ i) hr (hφ i)
  have hφInj : Function.Injective φ := by
    intro i j hij
    by_contra hNe
    have h0 := congrFun (congrFun hVb.1 i) j
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hNe, Matrix.conjTranspose_apply] at h0
    rw [Finset.sum_eq_single (φ i)] at h0
    · rw [hij] at h0
      rcases mul_eq_zero.mp h0 with hA | hB
      · exact hφ i (by rw [hij]; exact star_eq_zero.mp hA)
      · exact hφ j hB
    · intro r _ hr
      have hZero : V_b r i = 0 := by by_contra hNz; exact hr (hColUnique i r hNz)
      simp [hZero]
    · simp
  have hRowAtMostOne (r i j : Label B) (hi : V_b r i ≠ 0) (hj : V_b r j ≠ 0) : i = j :=
    hφInj ((hColUnique i r hi).symm.trans (hColUnique j r hj))
  have hHKer : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
    refine ⟨fun r => ?_, fun q => ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hd i]
      · rw [hEffT]
        by_cases hi : V_b r i = 0
        · simp [hi]
        · have hj : V_b r j = 0 := by by_contra hNz; exact hij (hRowAtMostOne r i j hi hNz)
          simp [hj]
    · simp only [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
      exact Finset.sum_eq_zero fun i _ => by simp [hd i]
  exact trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn ((hk H).mp hHKer).2

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION —
ALL PRODUCT UNITARIES `T = U_matter ⊗ₖ V_bus` ON ARBITRARY FINITE NONEMPTY `|B|`
(ZERO `hNoSameOrder`, ZERO `|B| = 2`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_product_unitary
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (U_m : Matter) (V_b : BusMat (Fin rest))
    (hUm : U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1)
    (hVb : V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1)
    (hTprod : ctx.T = U_m ⊗ₖ V_b) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  exact (ctx_strict_b2_false_of_product_unitary ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.hOppBus
    d.Ktilde d.hKh d.hKsq d.hComm d.hCompare U_m V_b hUm hVb hTprod).elim

end UnconditionalProductUnitaryClose

/-! ## Section 3: Universal Orbit Proportionality, Canonical `X_anti = [P_0, H]`, and `Tᴴ` Rigidity -/

section UniversalClockedOrbitRigidity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNIVERSAL STRICT-B2 ORBIT PROPORTIONALITY LAW (`offdiag(D_r^W) ∈ ℂ • H`):**
For EVERY signed word `W ∈ ctx.G`, EVERY output row `r : Label B`, and ANY two off-diagonal
index pairs `a ≠ b` and `a₀ ≠ b₀`, exact proportionality holds:
`H a₀ b₀ * D_r^W a b = H a b * D_r^W a₀ b₀`! -/
theorem ctx_orbit_offdiag_proportional_to_H (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r : Label B)
    (a b a₀ b₀ : Label B) (hab : a ≠ b) (hab₀ : a₀ ≠ b₀) :
    H a₀ b₀ * compressedEffect ctx.ω.matrix W r a b =
      H a b * compressedEffect ctx.ω.matrix W r a₀ b₀ := by
  let X : BusMat B :=
    H a₀ b₀ • Matrix.single b a (1 : ℂ) - H a b • Matrix.single b₀ a₀ (1 : ℂ)
  have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine (hk X).mpr ⟨fun k => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have h1 : ¬ (b = k ∧ a = k) := fun ⟨hbk, hak⟩ => hab (hak.trans hbk.symm)
      have h2 : ¬ (b₀ = k ∧ a₀ = k) := fun ⟨hbk, hak⟩ => hab₀ (hak.trans hbk.symm)
      simp [h1, h2]
    · dsimp only [X]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
        MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
      ring
  have hPop := (ctx.hAnn W hW X hXKer).2 r
  dsimp only [X] at hPop
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
    MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul] at hPop
  exact sub_eq_zero.mp hPop

/-- Direct `False` exit from ANY `W ∈ ctx.G` violating `offdiag(D_r^W) ∈ ℂ • H`. -/
theorem ctx_false_of_orbit_offdiag_not_proportional_to_H (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hViol : ∃ W ∈ ctx.G, ∃ r a b a₀ b₀ : Label B, a ≠ b ∧ a₀ ≠ b₀ ∧
      H a₀ b₀ * compressedEffect ctx.ω.matrix W r a b ≠
        H a b * compressedEffect ctx.ω.matrix W r a₀ b₀) :
    False := by
  obtain ⟨W, hW, r, a, b, a₀, b₀, hab, hab₀, hNe⟩ := hViol
  exact hNe (ctx_orbit_offdiag_proportional_to_H ctx H hk W hW r a b a₀ b₀ hab hab₀)

/-- **CANONICAL CROSS-ORDER ANTI-HERMITIAN PARTNER OF `H`:**
`crossOrderAntiPartner H := P_0 H P_1 - P_1 H P_0 = [P_0, H]`.
Nonzero whenever `H` has ANY cross-order edge, and UNCONDITIONALLY in `Ker_T`! -/
def crossOrderAntiPartner (H : BusMat B) : BusMat B :=
  orderProj (B := B) 0 * H * orderProj (B := B) 1 -
    orderProj (B := B) 1 * H * orderProj (B := B) 0

omit [Nonempty B] in
/-- Exact entry formula for `crossOrderAntiPartner H`. -/
lemma crossOrderAntiPartner_apply (H : BusMat B) (i j : Label B) :
    crossOrderAntiPartner H i j =
      if i.1 = 0 ∧ j.1 = 1 then H i j
      else if i.1 = 1 ∧ j.1 = 0 then -H i j
      else 0 := by
  simp only [crossOrderAntiPartner, Matrix.sub_apply, Matrix.mul_apply, orderProj,
    Matrix.diagonal_apply]
  have hSum (q1 q2 : Qubit) :
      (∑ x : Label B,
        (∑ y : Label B, (if i = y then if i.1 = q1 then (1 : ℂ) else 0 else 0) * H y x) *
        (if x = j then if x.1 = q2 then (1 : ℂ) else 0 else 0)) =
      if i.1 = q1 ∧ j.1 = q2 then H i j else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · by_cases hi : i.1 = q1 <;> by_cases hj : j.1 = q2 <;> simp [hi, hj]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hSum 0 1, hSum 1 0]
  rcases qubit_eq_zero_or_one i.1 with hi | hi <;> rcases qubit_eq_zero_or_one j.1 with hj | hj <;>
    simp [hi, hj]

/-- **UNCONDITIONAL KERNEL MEMBERSHIP OF `crossOrderAntiPartner H`:**
On EVERY strict-B2 context (arbitrary `B`, arbitrary non-product `T`, scalar OR non-scalar `K`,
singular OR full-rank `ω`), `crossOrderAntiPartner H ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem crossOrderAntiPartner_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (crossOrderAntiPartner H) := by
  refine (hk _).mpr ⟨fun i => ?_, ?_⟩
  · rw [crossOrderAntiPartner_apply]
    rcases qubit_eq_zero_or_one i.1 with hi | hi <;> simp [hi]
  · unfold crossOrderAntiPartner
    rw [Matrix.mul_sub, Matrix.trace_sub]
    have h1 : (H * (orderProj (B := B) 0 * H * orderProj (B := B) 1)).trace =
        (H * (orderProj (B := B) 1 * H * orderProj (B := B) 0)).trace := by
      calc (H * (orderProj (B := B) 0 * H * orderProj (B := B) 1)).trace
          = ((H * orderProj (B := B) 0) * (H * orderProj (B := B) 1)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((H * orderProj (B := B) 1) * (H * orderProj (B := B) 0)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (H * (orderProj (B := B) 1 * H * orderProj (B := B) 0)).trace := by
            simp only [Matrix.mul_assoc]
    rw [h1, sub_self]

/-- **CLOCKED-ORBIT `W * D^s` AND `W * (Dᴴ)^s` ANNIHILATION ON `crossOrderAntiPartner H`:**
Directly discharges Phase 0A Suite 2/5A (`NP_1L_scalK_ZX_gen` killed by `T * D` at
`matter(0,2) = 708/274625 - 354i/274625`) and any `W ∈ ctx.G` (including `T, Tᴴ, T*DA, T*DB`)! -/
theorem ctx_crossOrderAntiPartner_clock_annihilation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (s : ℕ) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let X := crossOrderAntiPartner H
    (partialTraceRight ((W * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * D ^ s)ᴴ) = 0 ∧
      ∀ r : Label B, (compressedEffect ctx.ω.matrix (W * D ^ s) r * X).trace = 0) ∧
    (partialTraceRight ((W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * Dᴴ ^ s)ᴴ) = 0 ∧
      ∀ r : Label B, (compressedEffect ctx.ω.matrix (W * Dᴴ ^ s) r * X).trace = 0) := by
  dsimp only
  have hX := crossOrderAntiPartner_mem_kernel ctx H hk
  have hDp : W * sharedTemporalOp (B := B) ctx.LA ctx.LB ^ s ∈ ctx.G :=
    ctx.hG_mul W hW _ (pow_mem_G ctx ctx.hD_mem s)
  have hDm : W * (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ ^ s ∈ ctx.G :=
    ctx.hG_mul W hW _ (pow_mem_G ctx (ctx.hG_adj _ ctx.hD_mem) s)
  exact ⟨ctx.hAnn _ hDp _ hX, ctx.hAnn _ hDm _ hX⟩

/-- Direct `False` exit from ANY `W ∈ ctx.G`, `s : ℕ` failing to annihilate `crossOrderAntiPartner H`. -/
theorem ctx_false_of_crossOrderAntiPartner_clock_violation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hViol : ∃ W ∈ ctx.G, ∃ s : ℕ,
      let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
      let X := crossOrderAntiPartner H
      partialTraceRight ((W * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * D ^ s)ᴴ) ≠ 0 ∨
      (∃ r : Label B, (compressedEffect ctx.ω.matrix (W * D ^ s) r * X).trace ≠ 0) ∨
      partialTraceRight ((W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * Dᴴ ^ s)ᴴ) ≠ 0 ∨
      (∃ r : Label B, (compressedEffect ctx.ω.matrix (W * Dᴴ ^ s) r * X).trace ≠ 0)) :
    False := by
  obtain ⟨W, hW, s, hV⟩ := hViol
  have hAnn := ctx_crossOrderAntiPartner_clock_annihilation ctx H hk W hW s
  rcases hV with h1 | ⟨r, h2⟩ | h3 | ⟨r, h4⟩
  · exact h1 hAnn.1.1
  · exact h2 (hAnn.1.2 r)
  · exact h3 hAnn.2.1
  · exact h4 (hAnn.2.2 r)

/-- Helper: whenever `ctx.ω.matrix` is invertible (full-rank), scalar-`K` mismatched-order
`T_{r,i} * ω = 0` upgrades immediately to exact matrix vanishing `matterBlock ctx.T r i = 0`! -/
theorem mismatched_matterBlock_eq_zero_of_omega_invertible (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hInv : ∃ ωInv : Matter, ctx.ω.matrix * ωInv = 1)
    (r i : Label B) (hNe : f i ≠ ε * physicalSign r.1) :
    matterBlock ctx.T r i = 0 := by
  obtain ⟨ωInv, hωInv⟩ := hInv
  have h0 := matterBlock_mul_omega_eq_zero_of_ne_scalar_K ctx f hf Ktilde hKh hKsq hComm
    hCompare ε hScalar r i hNe
  calc matterBlock ctx.T r i = matterBlock ctx.T r i * (ctx.ω.matrix * ωInv) := by
        rw [hωInv, Matrix.mul_one]
    _ = (matterBlock ctx.T r i * ctx.ω.matrix) * ωInv := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.zero_mul]

/-- **SCALAR-`K` EXACT-BLOCK-SUPPORT `Tᴴ` OFF-DIAGONAL RIGIDITY (NON-PRODUCT MULTI-LETTER `T`!):**
On ANY strict-B2 Type-II context with scalar `K` (`ε ∈ {±1}`), a cross-order edge `(i₀, j₀)` of
`H` (`i₀.1 ≠ j₀.1 ∧ H j₀ i₀ ≠ 0`), and exact mismatched-block vanishing
(`∀ r i, f i ≠ ε * physicalSign r.1 → matterBlock ctx.T r i = 0`, automatic for full-rank `ω`!):
1. EVERY `D_i^{Tᴴ}` is **STRICTLY DIAGONAL** (`∀ i, ∀ r₀ ≠ r₁, D_i^{Tᴴ} r₀ r₁ = 0`), AND
2. EVERY off-diagonal `Tᴴ` matter readout vanishes (`∀ r₀ ≠ r₁, ∑ i, (T_{r₁,i})ᴴ * ω * T_{r₀,i} = 0`)!
Directly kills Phase 0A Suite 2/5B (`NP_1L_scalK_ZX_gen` at `matter(0,2) = 7/65 - 7i/65`) and
`NP_2L_scalK_*` at `matter(0,1) = 1/10`! -/
theorem ctx_scalarK_adjoint_block_orthogonality_of_crossOrder_edge (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hExactBlock : ∀ r i : Label B, f i ≠ ε * physicalSign r.1 → matterBlock ctx.T r i = 0)
    (i₀ j₀ : Label B) (hCrossOrd : i₀.1 ≠ j₀.1) (hHedge : H j₀ i₀ ≠ 0) :
    (∀ i r₀ r₁ : Label B, r₀ ≠ r₁ → compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ = 0) ∧
    (∀ r₀ r₁ : Label B, r₀ ≠ r₁ →
      ∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i = 0) := by
  have hi₀NeJ₀ : i₀ ≠ j₀ := fun h => hCrossOrd (congrArg Prod.fst h)
  -- Key vanishing: for EVERY `i : Label B`, at least one of `T_{i₀, i}` or `T_{j₀, i}` is `0`!
  have hKillPair (i : Label B) :
      matterBlock ctx.T i₀ i = 0 ∨ matterBlock ctx.T j₀ i = 0 := by
    by_cases h1 : f i = ε * physicalSign i₀.1
    · right
      apply hExactBlock j₀ i
      rw [h1]
      intro hEq
      have hSignEq : physicalSign i₀.1 = physicalSign j₀.1 := by
        rcases hε with rfl | rfl
        · simpa using hEq
        · simpa using congrArg Neg.neg hEq
      rcases i₀ with ⟨a0, b0⟩; rcases j₀ with ⟨a1, b1⟩
      fin_cases a0 <;> fin_cases a1 <;> simp [physicalSign] at hSignEq hCrossOrd ⊢
      · norm_num at hSignEq
      · norm_num at hSignEq
    · exact Or.inl (hExactBlock i₀ i h1)
  -- Helper: `matterBlock ctx.Tᴴ i r = (matterBlock ctx.T r i)ᴴ`
  have hThBlk (i r : Label B) : matterBlock ctx.Tᴴ i r = (matterBlock ctx.T r i)ᴴ := by
    ext p q; simp [matterBlock, Matrix.conjTranspose_apply]
  have hSingleMat (r₀ r₁ : Label B) :
      partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single r₁ r₀ (1 : ℂ)) * ctx.Tᴴᴴ) =
        ∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i := by
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hBlk :
        (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single r₁ r₀ (1 : ℂ)) * ctx.Tᴴᴴ) (p, i) (q, i) =
          ((matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i) p q := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
        Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r₀]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_star]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single r₁]
        · refine Finset.sum_congr rfl fun y _ => by simp
        · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ r₁)).elim
      · intro k _ hk
        apply Finset.sum_eq_zero; intro x _
        have hS0 : (∑ z : Whole (Label B),
            star (ctx.T z (p, i)) * (ctx.ω.matrix z.1 x * if r₁ = z.2 ∧ r₀ = k then (1 : ℂ) else 0)) = 0 :=
          Finset.sum_eq_zero fun z _ => by simp [Ne.symm hk]
        rw [hS0, zero_mul]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
    exact hBlk
  constructor
  · intro i r₀ r₁ hNe
    have hProp := ctx_orbit_offdiag_proportional_to_H ctx H hk ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem)
      i r₀ r₁ j₀ i₀ hNe hi₀NeJ₀.symm
    have hCross0 : compressedEffect ctx.ω.matrix ctx.Tᴴ i j₀ i₀ = 0 := by
      rw [compressedEffect_entry_eq_trace_matterBlock_II, hThBlk, hThBlk]
      rcases hKillPair i with h0 | h0 <;> simp [h0]
    rw [hCross0, mul_zero] at hProp
    exact (mul_eq_zero.mp hProp).resolve_left hHedge
  · intro r₀ r₁ hNe
    let X : BusMat B :=
      H j₀ i₀ • Matrix.single r₁ r₀ (1 : ℂ) - H r₀ r₁ • Matrix.single i₀ j₀ (1 : ℂ)
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hk X).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        have h1 : ¬ (r₁ = k ∧ r₀ = k) := fun ⟨ha, hb⟩ => hNe (hb.trans ha.symm)
        have h2 : ¬ (i₀ = k ∧ j₀ = k) := fun ⟨ha, hb⟩ => hi₀NeJ₀ (ha.trans hb.symm)
        simp [h1, h2]
      · dsimp only [X]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
        ring
    have hMat := (ctx.hAnn ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) X hXKer).1
    have hKron : ctx.ω.matrix ⊗ₖ X =
        H j₀ i₀ • (ctx.ω.matrix ⊗ₖ Matrix.single r₁ r₀ (1 : ℂ)) -
        H r₀ r₁ • (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hLin : partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴᴴ) =
        H j₀ i₀ • partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single r₁ r₀ (1 : ℂ)) * ctx.Tᴴᴴ) -
        H r₀ r₁ • partialTraceRight (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) * ctx.Tᴴᴴ) := by
      ext p q
      simp only [hKron, partialTraceRight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hLin, hSingleMat r₀ r₁, hSingleMat j₀ i₀] at hMat
    have hKillSum : (∑ i : Label B,
        (matterBlock ctx.T i₀ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T j₀ i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rcases hKillPair i with h0 | h0 <;> simp [h0]
    rw [hKillSum, smul_zero, sub_zero] at hMat
    exact (smul_eq_zero.mp hMat).resolve_left hHedge

/-- Direct `False` exit from ANY scalar-`K` exact-block-support `Tᴴ` off-diagonal violation. -/
theorem ctx_false_of_scalarK_adjoint_offdiag_violation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hExactBlock : ∀ r i : Label B, f i ≠ ε * physicalSign r.1 → matterBlock ctx.T r i = 0)
    (hCrossEdge : ∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H j₀ i₀ ≠ 0)
    (hViol :
      (∃ i r₀ r₁ : Label B, r₀ ≠ r₁ ∧ compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ ≠ 0) ∨
      (∃ r₀ r₁ : Label B, r₀ ≠ r₁ ∧
        ∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i ≠ 0)) :
    False := by
  obtain ⟨i₀, j₀, hCross, hEdge⟩ := hCrossEdge
  have hRig := ctx_scalarK_adjoint_block_orthogonality_of_crossOrder_edge ctx H hk f ε hε
    hExactBlock i₀ j₀ hCross hEdge
  rcases hViol with ⟨i, r₀, r₁, hNe, hV⟩ | ⟨r₀, r₁, hNe, hV⟩
  · exact hV (hRig.1 i r₀ r₁ hNe)
  · exact hV (hRig.2 r₀ r₁ hNe)

end UniversalClockedOrbitRigidity

/-! ## Section 4: Clocked-Orbit `D^s * W` Order-Contrast Commutant & Separable Relative-Clock Law -/

section ClockedOrderContrastAndSeparableGuard

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Order-resolved `4×4` matter readout `F_c^W(X) = ∑_{r.1 = c} (W (ω ⊗ X) Wᴴ)_{(·,r),(·,r)}`. -/
def orderResolvedReadoutII (ctx : QuantumContext B) (W : Gate B) (X : BusMat B) (c : Qubit) :
    Matter :=
  fun p q => ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = c),
    (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (p, r) (q, r)

/-- Positive signed clock power `(LA 1^s)ᴴ LA 0^s ⊗ₖ (LB 1^s)ᴴ LB 0^s`. -/
def signedClockPowPosII (ctx : QuantumContext B) (s : ℕ) : Matter :=
  ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ⊗ₖ ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s)

/-- Negative signed clock power `(LA 1^s) (LA 0^s)ᴴ ⊗ₖ (LB 1^s) (LB 0^s)ᴴ`. -/
def signedClockPowNegII (ctx : QuantumContext B) (s : ℕ) : Matter :=
  (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ⊗ₖ (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)

private lemma sharedTemporalOp_left_mul_matter_block
    (LA LB : Qubit → QMat) (A : Gate B) (p q : Path) (r : Label B) :
    (sharedTemporalOp (B := B) LA LB * A * (sharedTemporalOp (B := B) LA LB)ᴴ) (p, r) (q, r) =
      ((LA r.1 ⊗ₖ LB r.1) * (Matrix.of fun x y => A (x, r) (y, r)) * (LA r.1 ⊗ₖ LB r.1)ᴴ) p q := by
  have hAdj := sharedTemporalOp_conjTranspose_eq (B := B) LA LB
  rw [hAdj]
  simp only [sharedTemporalOp, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    orderProj, Matrix.diagonal_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single r]
  · have hOuter (y : Path) :
        (∑ c : Qubit, ((LA c)ᴴ ⊗ₖ (LB c)ᴴ) y q *
          if r = r then if r.1 = c then (1 : ℂ) else 0 else 0) =
        ((LA r.1 ⊗ₖ LB r.1)ᴴ) y q := by
      rw [Finset.sum_eq_single r.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ r.1)).elim
    have hInner (y : Path) :
        (∑ z : Whole (Label B),
          (∑ c : Qubit, (LA c ⊗ₖ LB c) p z.1 *
            if r = z.2 then if r.1 = c then (1 : ℂ) else 0 else 0) * A z (y, r)) =
        ∑ x : Path, (LA r.1 ⊗ₖ LB r.1) p x * A (x, r) (y, r) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [Finset.sum_eq_single r.1]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ r.1)).elim
      · intro k _ hkr
        apply Finset.sum_eq_zero; intro x _
        have h0 : (∑ c : Qubit, (LA c ⊗ₖ LB c) p x *
            if r = k then if r.1 = c then (1 : ℂ) else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [Ne.symm hkr]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ r)).elim
    refine Finset.sum_congr rfl fun y _ => ?_
    simpa only [Matrix.kroneckerMap_apply, Matrix.of_apply] using
      congrArg₂ (· * ·) (hInner y) (hOuter y)
  · intro k _ hkr
    apply Finset.sum_eq_zero; intro y _
    have h0 : (∑ c : Qubit, (LA c)ᴴ y.1 q.1 * (LB c)ᴴ y.2 q.2 *
        if k = r then if k.1 = c then (1 : ℂ) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [hkr]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ r)).elim

/-- **CLOCKED-ORBIT `D^s * W` ORDER-CONTRAST COMMUTANT LAW ON `V2.V.ROWS.Q.2.II` (ZERO `hNoCross`!):**
For EVERY `W ∈ ctx.G`, EVERY `X ∈ Ker_T`, and EVERY `s : ℕ`, `F_0^W(X) = orderResolvedReadoutII ctx W X 0`
commutes with BOTH `signedClockPowPosII ctx s` AND `signedClockPowNegII ctx s`! -/
theorem ctx_orderResolvedReadoutII_commute_signedClockPow (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (s : ℕ) :
    Commute (signedClockPowPosII ctx s) (orderResolvedReadoutII ctx W X 0) ∧
    Commute (signedClockPowNegII ctx s) (orderResolvedReadoutII ctx W X 0) := by
  let A : Gate B := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hSumZero : orderResolvedReadoutII ctx W X 0 + orderResolvedReadoutII ctx W X 1 = 0 := by
    have hMat := (ctx.hAnn W hW X hX).1
    ext p q
    have hEntry := congrFun (congrFun hMat p) q
    simp only [partialTraceRight, Matrix.zero_apply] at hEntry
    simp only [Matrix.add_apply, Matrix.zero_apply, orderResolvedReadoutII]
    have hSplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Label B => r.1 = 0) (fun r : Label B => A (p, r) (q, r))
    have hF1 : Finset.univ.filter (fun r : Label B => ¬ r.1 = 0) =
        Finset.univ.filter (fun r : Label B => r.1 = 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [hr]
    rw [hF1] at hSplit
    exact hSplit.trans hEntry
  have hF1eq : orderResolvedReadoutII ctx W X 1 = -orderResolvedReadoutII ctx W X 0 :=
    eq_neg_of_add_eq_zero_right hSumZero
  have hConjComm (UA UB : Qubit → QMat)
      (hUAl : ∀ c, (UA c)ᴴ * UA c = 1) (hUBl : ∀ c, (UB c)ᴴ * UB c = 1)
      (hMem : sharedTemporalOp (B := B) UA UB ∈ ctx.G) :
      Commute (((UA 1)ᴴ * UA 0) ⊗ₖ ((UB 1)ᴴ * UB 0)) (orderResolvedReadoutII ctx W X 0) := by
    have hAnnDW := (ctx.hAnn (sharedTemporalOp (B := B) UA UB * W)
      (ctx.hG_mul _ hMem W hW) X hX).1
    have hSplit :
        (UA 0 ⊗ₖ UB 0) * orderResolvedReadoutII ctx W X 0 * (UA 0 ⊗ₖ UB 0)ᴴ +
        (UA 1 ⊗ₖ UB 1) * orderResolvedReadoutII ctx W X 1 * (UA 1 ⊗ₖ UB 1)ᴴ = 0 := by
      ext p q
      have hEntry := congrFun (congrFun hAnnDW p) q
      simp only [partialTraceRight, Matrix.zero_apply] at hEntry
      have hAssoc : (sharedTemporalOp (B := B) UA UB * W) * (ctx.ω.matrix ⊗ₖ X) *
          (sharedTemporalOp (B := B) UA UB * W)ᴴ =
          sharedTemporalOp (B := B) UA UB * A * (sharedTemporalOp (B := B) UA UB)ᴴ := by
        simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc] at hEntry
      have hPart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Label B => r.1 = 0)
        (fun r : Label B => (sharedTemporalOp (B := B) UA UB * A *
          (sharedTemporalOp (B := B) UA UB)ᴴ) (p, r) (q, r))
      have hF1 : Finset.univ.filter (fun r : Label B => ¬ r.1 = 0) =
          Finset.univ.filter (fun r : Label B => r.1 = 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases qubit_eq_zero_or_one r.1 with hr | hr <;> simp [hr]
      rw [hF1] at hPart
      have hTerm (c : Qubit) :
          (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = c),
            (sharedTemporalOp (B := B) UA UB * A *
              (sharedTemporalOp (B := B) UA UB)ᴴ) (p, r) (q, r)) =
          ((UA c ⊗ₖ UB c) * orderResolvedReadoutII ctx W X c * (UA c ⊗ₖ UB c)ᴴ) p q := by
        have hEach : ∀ r ∈ Finset.univ.filter (fun r : Label B => r.1 = c),
            (sharedTemporalOp (B := B) UA UB * A *
              (sharedTemporalOp (B := B) UA UB)ᴴ) (p, r) (q, r) =
            ((UA c ⊗ₖ UB c) * (Matrix.of fun x y => A (x, r) (y, r)) * (UA c ⊗ₖ UB c)ᴴ) p q := by
          intro r hr
          have hrc : r.1 = c := (Finset.mem_filter.mp hr).2
          rw [sharedTemporalOp_left_mul_matter_block, hrc]
        rw [Finset.sum_congr rfl hEach]
        simp only [Matrix.mul_apply, Matrix.of_apply, orderResolvedReadoutII, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [A, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hTerm 0, hTerm 1] at hPart
      simpa only [Matrix.add_apply, Matrix.zero_apply] using hPart.trans hEntry
    rw [hF1eq, Matrix.mul_neg, Matrix.neg_mul] at hSplit
    have hEq := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hSplit)
    let U0 : Matter := UA 0 ⊗ₖ UB 0
    let U1 : Matter := UA 1 ⊗ₖ UB 1
    let R : Matter := ((UA 1)ᴴ * UA 0) ⊗ₖ ((UB 1)ᴴ * UB 0)
    have hReq : R = U1ᴴ * U0 := by
      simp only [R, U1, U0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have hU1l : U1ᴴ * U1 = 1 := by
      simp only [U1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAl 1, hUBl 1,
        Matrix.one_kronecker_one]
    have hU0l : U0ᴴ * U0 = 1 := by
      simp only [U0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAl 0, hUBl 0,
        Matrix.one_kronecker_one]
    change R * orderResolvedReadoutII ctx W X 0 = orderResolvedReadoutII ctx W X 0 * R
    rw [hReq]
    calc (U1ᴴ * U0) * orderResolvedReadoutII ctx W X 0
        = (U1ᴴ * (U0 * orderResolvedReadoutII ctx W X 0 * U0ᴴ)) * U0 := by
          simp only [Matrix.mul_assoc]; rw [hU0l, Matrix.mul_one]
      _ = (U1ᴴ * (U1 * orderResolvedReadoutII ctx W X 0 * U1ᴴ)) * U0 := by rw [hEq]
      _ = ((U1ᴴ * U1) * orderResolvedReadoutII ctx W X 0) * (U1ᴴ * U0) := by
          simp only [Matrix.mul_assoc]
      _ = orderResolvedReadoutII ctx W X 0 * (U1ᴴ * U0) := by rw [hU1l, Matrix.one_mul]
  constructor
  · have hMem : sharedTemporalOp (B := B) (fun c => ctx.LA c ^ s) (fun c => ctx.LB c ^ s) ∈ ctx.G := by
      rw [← sharedTemporalOp_pow_eq]
      exact pow_mem_G ctx ctx.hD_mem s
    exact hConjComm (fun c => ctx.LA c ^ s) (fun c => ctx.LB c ^ s)
      (fun c => pow_unitary_left_q _ (ctx.hLA_unit c).1 s)
      (fun c => pow_unitary_left_q _ (ctx.hLB_unit c).1 s) hMem
  · have hMem : sharedTemporalOp (B := B) (fun c => (ctx.LA c ^ s)ᴴ) (fun c => (ctx.LB c ^ s)ᴴ) ∈ ctx.G := by
      rw [← sharedTemporalOp_conjTranspose_eq, ← sharedTemporalOp_pow_eq]
      exact ctx.hG_adj _ (pow_mem_G ctx ctx.hD_mem s)
    have hRes := hConjComm (fun c => (ctx.LA c ^ s)ᴴ) (fun c => (ctx.LB c ^ s)ᴴ)
      (fun c => by rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right_q _ (ctx.hLA_unit c).2 s)
      (fun c => by rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right_q _ (ctx.hLB_unit c).2 s)
      hMem
    simpa only [signedClockPowNegII, Matrix.conjTranspose_conjTranspose] using hRes

/-- Direct `False` exit from ANY `W ∈ ctx.G`, `X ∈ Ker_T`, `s : ℕ` failing signed-clock-power commutation. -/
theorem ctx_false_of_orderResolvedReadoutII_noncomm (ctx : QuantumContext B)
    (hViol : ∃ W ∈ ctx.G, ∃ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      ∃ s : ℕ,
        ¬ Commute (signedClockPowPosII ctx s) (orderResolvedReadoutII ctx W X 0) ∨
        ¬ Commute (signedClockPowNegII ctx s) (orderResolvedReadoutII ctx W X 0)) :
    False := by
  obtain ⟨W, hW, X, hX, s, hNC⟩ := hViol
  have hC := ctx_orderResolvedReadoutII_commute_signedClockPow ctx W hW X hX s
  rcases hNC with h1 | h2
  · exact h1 hC.1
  · exact h2 hC.2

/-- **UNCONDITIONAL SEPARABLE RELATIVE-CLOCK NON-SCALAR THEOREM (CLOSES THE `<T, D>` RESONANT LOOPHOLE!):**
On EVERY `QuantumContext B` (using `ctx.hSep`, `ctx.hTO_not_prop.1`, and `ctx.hTO_not_same_ray_A`),
NO scalar `c : ℂ` can satisfy `(relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix`! -/
theorem ctx_false_of_relativeClockAB_scalar_on_omega (ctx : QuantumContext B)
    (c : ℂ)
    (hFix : (relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix) :
    False := by
  let RA : QMat := relativeClockA ctx
  let RB : QMat := relativeClockB ctx
  have hRAl : RAᴴ * RA = 1 := by
    calc RAᴴ * RA = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
          simp only [RA, relativeClockA, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  have hRBl : RBᴴ * RB = 1 := by
    calc RBᴴ * RB = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
          simp only [RB, relativeClockB, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
  let U : Matter := RA ⊗ₖ RB
  have hUl : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRAl, hRBl,
      Matrix.one_kronecker_one]
  have hcNe : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hFix
    have hω0 : ctx.ω.matrix = 0 := by
      calc ctx.ω.matrix = (Uᴴ * U) * ctx.ω.matrix := by rw [hUl, Matrix.one_mul]
        _ = Uᴴ * (U * ctx.ω.matrix) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hFix, Matrix.mul_zero]
    have hTr := ctx.ω.trace_one
    rw [hω0, Matrix.trace_zero] at hTr
    exact zero_ne_one hTr
  -- Expand separable decomposition `ctx.hSep`
  obtain ⟨n, p, α, β, hp, _hSumP, hωEq⟩ := ctx.hSep
  let M : Matter := U - c • (1 : Matter)
  have hMω : M * ctx.ω.matrix = 0 := by
    dsimp only [M]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hFix, sub_self]
  -- Each separable term `k` has `0 ≤ (Tr(Mᴴ M (α k ⊗ β k))).re`, summing to `0`!
  have hTermNN (k : Fin n) :
      0 ≤ ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re := by
    have hPSD : ((α k).matrix ⊗ₖ (β k).matrix).PosSemidef :=
      (α k).positive.kronecker (β k).positive
    obtain ⟨S, hSH, hSsq⟩ := posSemidef_exists_herm_sqrt hPSD
    have hEq : (Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace =
        ((M * S)ᴴ * (M * S)).trace := by
      rw [← hSsq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, hSH.eq]
      simp only [Matrix.mul_assoc]
    rw [hEq, trace_conjTranspose_mul_self_re_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hSumRe0 :
      ∑ k : Fin n, p k * ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re = 0 := by
    have hTr0 : (Mᴴ * M * ctx.ω.matrix).trace = 0 := by
      rw [Matrix.mul_assoc, hMω, Matrix.mul_zero, Matrix.trace_zero]
    have hExpand : (Mᴴ * M * ctx.ω.matrix).trace =
        ∑ k : Fin n, (p k : ℂ) * (Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace := by
      rw [hωEq, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    rw [hExpand] at hTr0
    have hRe := congrArg Complex.re hTr0
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hRe
    exact hRe
  have hCommEach (k : Fin n) :
      (RA ⊗ₖ (1 : QMat)) * ((p k : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) =
        ((p k : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) * (RA ⊗ₖ (1 : QMat)) := by
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hpkPos : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hpk)
      have hProd0 : p k * ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hTermNN j))).mp
          hSumRe0 k (Finset.mem_univ k)
      have hRe0 : ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re = 0 :=
        (mul_eq_zero.mp hProd0).resolve_left hpkPos.ne'
      have hPSD : ((α k).matrix ⊗ₖ (β k).matrix).PosSemidef :=
        (α k).positive.kronecker (β k).positive
      obtain ⟨S, hSH, hSsq⟩ := posSemidef_exists_herm_sqrt hPSD
      have hMS_eq : (Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace =
          ((M * S)ᴴ * (M * S)).trace := by
        rw [← hSsq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, hSH.eq]
        simp only [Matrix.mul_assoc]
      have hMS0 : M * S = 0 := by
        rw [hMS_eq, trace_conjTranspose_mul_self_re_eq] at hRe0
        ext j i
        have h1 : ∑ x : Path, Complex.normSq ((M * S) x i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
            Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg _))).mp hRe0 i (Finset.mem_univ i)
        have h2 : Complex.normSq ((M * S) j i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
            Complex.normSq_nonneg _)).mp h1 j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp h2
      have hMk : M * ((α k).matrix ⊗ₖ (β k).matrix) = 0 := by
        calc M * ((α k).matrix ⊗ₖ (β k).matrix) = (M * S) * S := by rw [← hSsq, Matrix.mul_assoc]
          _ = 0 := by rw [hMS0, Matrix.zero_mul]
      have hUk : (RA * (α k).matrix) ⊗ₖ (RB * (β k).matrix) =
          c • ((α k).matrix ⊗ₖ (β k).matrix) := by
        have h1 : U * ((α k).matrix ⊗ₖ (β k).matrix) = c • ((α k).matrix ⊗ₖ (β k).matrix) := by
          dsimp only [M] at hMk
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hMk
          exact sub_eq_zero.mp hMk
        rwa [← Matrix.mul_kronecker_mul] at h1
      -- Pick a nonzero entry of `(β k).matrix` (exists since `Tr = 1`)
      obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Qubit, (β k).matrix b₁ b₁ ≠ 0 := by
        by_contra hall; push_neg at hall
        have hTr := (β k).trace_one
        have h0 : (β k).matrix.trace = 0 := Finset.sum_eq_zero fun b _ => hall b
        rw [h0] at hTr; exact zero_ne_one hTr
      obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Qubit, (α k).matrix a₁ a₁ ≠ 0 := by
        by_contra hall; push_neg at hall
        have hTr := (α k).trace_one
        have h0 : (α k).matrix.trace = 0 := Finset.sum_eq_zero fun a _ => hall a
        rw [h0] at hTr; exact zero_ne_one hTr
      let γ : ℂ := (RB * (β k).matrix) b₁ b₁
      have hγNe : γ ≠ 0 := by
        intro hγ0
        have hE := congrFun (congrFun hUk (a₁, b₁)) (a₁, b₁)
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] at hE
        change (RA * (α k).matrix) a₁ a₁ * γ = c * ((α k).matrix a₁ a₁ * (β k).matrix b₁ b₁) at hE
        rw [hγ0, mul_zero] at hE
        exact mul_ne_zero hcNe (mul_ne_zero ha₁ hb₁) hE.symm
      let lam : ℂ := c * (β k).matrix b₁ b₁ / γ
      have hEigA : RA * (α k).matrix = lam • (α k).matrix := by
        ext x y
        have hE := congrFun (congrFun hUk (x, b₁)) (y, b₁)
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] at hE
        change (RA * (α k).matrix) x y * γ = c * ((α k).matrix x y * (β k).matrix b₁ b₁) at hE
        simp only [Matrix.smul_apply, smul_eq_mul, lam]
        field_simp [hγNe]
        linear_combination hE
      have hA_ne : (α k).matrix ≠ 0 := fun h0 => ha₁ (by rw [h0]; rfl)
      have hTrA2 : ((α k).matrix * (α k).matrix).trace ≠ 0 :=
        trace_mul_self_ne_zero_of_isHermitian_ne_zero (α k).positive.isHermitian hA_ne
      have hNormLam : star lam * lam = 1 := by
        have hEq : ((RA * (α k).matrix)ᴴ * (RA * (α k).matrix)).trace =
            ((α k).matrix * (α k).matrix).trace := by
          rw [Matrix.conjTranspose_mul, (α k).positive.isHermitian.eq, Matrix.mul_assoc,
            ← Matrix.mul_assoc RAᴴ, hRAl, Matrix.one_mul]
        rw [hEigA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, (α k).positive.isHermitian.eq] at hEq
        exact mul_right_cancel₀ hTrA2 (by linear_combination hEq)
      have hCommRA : RA * (α k).matrix = (α k).matrix * RA := by
        have hInvA : RAᴴ * (α k).matrix = star lam • (α k).matrix := by
          calc RAᴴ * (α k).matrix = (star lam * lam) • (RAᴴ * (α k).matrix) := by
                rw [hNormLam, one_smul]
            _ = star lam • (RAᴴ * (lam • (α k).matrix)) := by
                rw [Matrix.mul_smul, smul_smul]
            _ = star lam • (RAᴴ * (RA * (α k).matrix)) := by rw [← hEigA]
            _ = star lam • (α k).matrix := by rw [← Matrix.mul_assoc, hRAl, Matrix.one_mul]
        have hAdj := congrArg Matrix.conjTranspose hInvA
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (α k).positive.isHermitian.eq, Matrix.conjTranspose_smul, star_star] at hAdj
        exact hEigA.trans hAdj.symm
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hCommRA, Matrix.one_mul, Matrix.mul_one]
  -- Summing over `k` shows `relativeClockA ctx ∈ siteACommutant ctx.ω.matrix`, contradicting Stage-1 guard!
  have hCommOm : RA ∈ siteACommutant ctx.ω.matrix := by
    change (RA ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (RA ⊗ₖ (1 : QMat))
    rw [hωEq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [Complex.real_smul] using hCommEach k
  have hRA_ns : ∀ μ : ℂ, RA ≠ μ • (1 : QMat) := by
    intro μ hμ
    apply ctx.hTO_not_prop.1 μ
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
          rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * RA := by simp only [RA, relativeClockA, Matrix.mul_assoc]
      _ = μ • ctx.LA 1 := by rw [hμ, Matrix.mul_smul, Matrix.mul_one]
  exact ctx_false_of_relativeClock_commutant_A ctx RA hRA_ns rfl hCommOm

end ClockedOrderContrastAndSeparableGuard

/-! ## Section 5: Arbitrary-`K` Two-Sign-Active `H` Exact `X_0` `W`-Matter Balance (All `W ∈ ctx.G`) -/

section TwoSignWMatterBalance

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Canonical two-sign kernel probe `X_0 = Tr(H_-²) • H_+ - Tr(H_+²) • H_-`. -/
def twoSignProbeII (f : Label B → ℂ) (H : BusMat B) : BusMat B :=
  ((embedSectorPhase H f (-1) * embedSectorPhase H f (-1)).trace) • embedSectorPhase H f 1 -
    ((embedSectorPhase H f 1 * embedSectorPhase H f 1).trace) • embedSectorPhase H f (-1)

/-- Matter readout of `W ∈ ctx.G` on bus matrix `X`. -/
def orbitMatterReadout (ctx : QuantumContext B) (W : Gate B) (X : BusMat B) : Matter :=
  partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)

/-- `twoSignProbeII f H` ALWAYS lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T` (arbitrary `K`)! -/
theorem twoSignProbeII_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (twoSignProbeII f H) := by
  have hDecouple := ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare
  let Hp : BusMat B := embedSectorPhase H f 1
  let Hm : BusMat B := embedSectorPhase H f (-1)
  have hHsplit : H = Hp + Hm := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.add_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    rcases hf i with hi | hi <;> rcases hf j with hj | hj
    · simp [hi, hj, h1n]
    · have h0 : H i j = 0 := hDecouple i j (by rw [hi, hj]; exact h1n); simp [hi, hj, h0]
    · have h0 : H i j = 0 := hDecouple i j (by rw [hi, hj]; exact hn1); simp [hi, hj, h0]
    · simp [hi, hj, hn1]
  have hOrthPM : Hp * Hm = 0 := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.mul_apply, Matrix.zero_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hf k with hk0 | hk0 <;> simp [hk0, h1n, hn1]
  have hOrthMP : Hm * Hp = 0 := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.mul_apply, Matrix.zero_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hf k with hk0 | hk0 <;> simp [hk0, h1n, hn1]
  refine (hk _).mpr ⟨fun i => ?_, ?_⟩
  · simp only [twoSignProbeII, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, embedSectorPhase]
    by_cases h1 : f i = 1 <;> by_cases h2 : f i = -1 <;> simp [h1, h2, hd i]
  · conv_lhs => arg 1; arg 1; rw [hHsplit]
    dsimp only [twoSignProbeII]
    change ((Hp + Hm) * ((Hm * Hm).trace • Hp - (Hp * Hp).trace • Hm)).trace = 0
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, hOrthPM, hOrthMP, smul_zero, smul_zero, add_zero, zero_add,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]

/-- **UNIVERSAL `W`-MATTER BALANCE FOR TWO-SIGN `H` (ARBITRARY/NON-SCALAR `K`, ALL `W ∈ ctx.G`):**
For EVERY `W ∈ ctx.G` (including `T, Tᴴ, T*D, D*T`),
`Tr(H_-²) • Φ_W(H_+) = Tr(H_+²) • Φ_W(H_-)`! -/
theorem ctx_twoSign_sector_matter_balance_all_W (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) :
    ((embedSectorPhase H f (-1) * embedSectorPhase H f (-1)).trace) •
        orbitMatterReadout ctx W (embedSectorPhase H f 1) =
      ((embedSectorPhase H f 1 * embedSectorPhase H f 1).trace) •
        orbitMatterReadout ctx W (embedSectorPhase H f (-1)) := by
  have hX0 := twoSignProbeII_mem_kernel ctx H hH hd hk f hf Ktilde hKh hKsq hComm hCompare
  have hPhi0 : orbitMatterReadout ctx W (twoSignProbeII f H) = 0 := (ctx.hAnn W hW _ hX0).1
  have hKron : ctx.ω.matrix ⊗ₖ twoSignProbeII f H =
      ((embedSectorPhase H f (-1) * embedSectorPhase H f (-1)).trace) •
        (ctx.ω.matrix ⊗ₖ embedSectorPhase H f 1) -
      ((embedSectorPhase H f 1 * embedSectorPhase H f 1).trace) •
        (ctx.ω.matrix ⊗ₖ embedSectorPhase H f (-1)) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [twoSignProbeII, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hLin : orbitMatterReadout ctx W (twoSignProbeII f H) =
      ((embedSectorPhase H f (-1) * embedSectorPhase H f (-1)).trace) •
        orbitMatterReadout ctx W (embedSectorPhase H f 1) -
      ((embedSectorPhase H f 1 * embedSectorPhase H f 1).trace) •
        orbitMatterReadout ctx W (embedSectorPhase H f (-1)) := by
    ext p q
    simp only [orbitMatterReadout, partialTraceRight, hKron, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hLin] at hPhi0
  exact sub_eq_zero.mp hPhi0

/-- Direct `False` exit from ANY `W ∈ ctx.G` violating two-sign `X_0` matter balance. -/
theorem ctx_false_of_twoSign_H_X0_W_matter_ne_zero (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hViol : ∃ W ∈ ctx.G,
      ((embedSectorPhase H f (-1) * embedSectorPhase H f (-1)).trace) •
          orbitMatterReadout ctx W (embedSectorPhase H f 1) ≠
        ((embedSectorPhase H f 1 * embedSectorPhase H f 1).trace) •
          orbitMatterReadout ctx W (embedSectorPhase H f (-1))) :
    False := by
  obtain ⟨W, hW, hNe⟩ := hViol
  exact hNe (ctx_twoSign_sector_matter_balance_all_W ctx H hH hd hk f hf Ktilde hKh hKsq hComm
    hCompare W hW)

/-- **STANDALONE MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — TWO-SIGN `X_0` `W`-MATTER IMBALANCE
(ARBITRARY/NON-SCALAR `K`, ARBITRARY `|B|`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_twoSign_H_X0_W_matter_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hViol : ∀ d : StrictIIContextData ctx, ∃ W ∈ ctx.G,
      ((embedSectorPhase d.H d.f (-1) * embedSectorPhase d.H d.f (-1)).trace) •
          orbitMatterReadout ctx W (embedSectorPhase d.H d.f 1) ≠
        ((embedSectorPhase d.H d.f 1 * embedSectorPhase d.H d.f 1).trace) •
          orbitMatterReadout ctx W (embedSectorPhase d.H d.f (-1))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  exact (ctx_false_of_twoSign_H_X0_W_matter_ne_zero ctx d.H d.hH d.hd d.hk d.f d.hf d.Ktilde
    d.hKh d.hKsq d.hComm d.hCompare (hViol d)).elim

end TwoSignWMatterBalance

/-! ## Section 6: Non-Product Reached-Order Schur Closures (`reachedOrderSchurForm ⪰ 0`) -/

section NonProductReachedOrderSchur

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **CONTRACTION + RESIDUAL BRIDGE DIRECTLY INTO `reachedOrderSchurForm ⪰ 0`:**
Wires Module #193's independent Cauchy–Schwarz contraction+residual law
(`block2x2_posSemidef_of_contraction_plus_residual`) directly into `reachedOrderSchurForm`
at literal `η = 11 / 1000`! -/
theorem reachedOrderSchurForm_posSemidef_of_contraction_plus_residual (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0)
    (C : CMatrix (PacketIdx B s) (PacketIdx B s)) (E : QMat)
    (hC : ((1 : CMatrix (PacketIdx B s) (PacketIdx B s)) - Cᴴ * C).PosSemidef)
    (hE : ((((11 / 1000 : ℝ) * (11 / 1000 : ℝ) : ℝ) : ℂ) • (1 : QMat) - Eᴴ * E).PosSemidef)
    (hSplit : (krausPacketG ctx Ktilde hKh s z 0 * (krausPacketG ctx Ktilde hKh s z 1)ᴴ)ᴴ =
      krausPacketG ctx Ktilde hKh s z 0 * C * (krausPacketG ctx Ktilde hKh s z 1)ᴴ + E) :
    (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  rw [← terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm ctx f hf Ktilde hKh
    hKsq hComm hCompare s hs z hz]
  rw [← bFirstPermute_posSemidef_iff,
    bFirstPermute_terminalPT_rankOne_add_margin_eq_fromBlocks ctx f hf Ktilde hKh hKsq hComm
      hCompare s hs z hz]
  have hη : (0 : ℝ) < (11 / 1000 : ℝ) := by norm_num
  have hRes := block2x2_posSemidef_of_contraction_plus_residual
    (krausPacketG ctx Ktilde hKh s z 0) (krausPacketG ctx Ktilde hKh s z 1)
    hη C E hC hE hSplit
  simpa only [show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num] using hRes

/-- Exact PPT on `|z⟩⟨z|` immediately implies `(reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef`! -/
theorem reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0)
    (hPT : (Classification.partialTranspose (terminalMatter ctx (Matrix.vecMulVec z (star z)))).PosSemidef) :
    (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  rw [← terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm ctx f hf Ktilde hKh
    hKsq hComm hCompare s hs z hz]
  have hMargin : ((11 / 1000 : ℂ) • (1 : Matter)).PosSemidef := by
    have h1 : (((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
      have h0 := (Matrix.PosSemidef.one (n := Path) (R := ℂ)).smul
        (show (0 : ℝ) ≤ (11 / 1000 : ℝ) by norm_num)
      simpa only [Complex.real_smul] using h0
    simpa only [show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num] using h1
  exact hPT.add hMargin

private lemma partialTraceRight_posSemidef_q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix (Qubit × ι) (Qubit × ι)) (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  have hH : (partialTraceRight M).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hE := congrFun (congrFun hM.isHermitian.eq (a, k)) (b, k)
    simpa only [Matrix.conjTranspose_apply] using hE
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hRewrite : star v ⬝ᵥ (partialTraceRight M *ᵥ v) =
      ∑ k : ι,
        let w : Qubit × ι → ℂ := fun x => if x.2 = k then v x.1 else 0
        star w ⬝ᵥ (M *ᵥ w) := by
    have hLHS : star v ⬝ᵥ (partialTraceRight M *ᵥ v) =
        ∑ k : ι, ∑ a : Qubit, ∑ b : Qubit, star (v a) * (M (a, k) (b, k) * v b) := by
      simp only [dotProduct, Matrix.mulVec, partialTraceRight, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hLHS]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [ite_true]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        rw [Finset.mul_sum]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun b _ => by simp [hk']
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro k' _ hk'; exact Finset.sum_eq_zero fun a _ => by simp [hk']
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hRewrite]
  exact Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

omit [Nonempty B] in
/-- Any `localLiftA U` preserves `IsPSDProductSum` on `ω ⊗ ρ` for EVERY PSD bus matrix `ρ`! -/
theorem localLiftA_terminalMatter_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ)) := by
  obtain ⟨ι, _, A_i, B_i, hA, hB, hω⟩ := isPSDProductSum_of_separable hSep
  refine ⟨ι, inferInstance,
    fun k => partialTraceRight (U * (A_i k ⊗ₖ ρ) * Uᴴ),
    B_i,
    fun k => partialTraceRight_posSemidef_q _ (((hA k).kronecker hρ).mul_mul_conjTranspose_same U),
    hB, ?_⟩
  have hSumK : (∑ k : ι, A_i k ⊗ₖ B_i k) ⊗ₖ ρ = ∑ k : ι, (A_i k ⊗ₖ B_i k) ⊗ₖ ρ := by
    ext ⟨p, m⟩ ⟨q, n⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hω, hSumK, Matrix.mul_sum, Matrix.sum_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  -- Collapse the site-B sums on both sides of `localLiftA U`!
  have hRHS :
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, U (a1, r) y * (A_i k y.1 x.1 * ρ y.2 x.2)) *
          star (U (a2, r) x)) * B_i k b1 b2 =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          ((if b1 = y.1.2 then (1 : ℂ) else 0) * U (a1, r) (y.1.1, y.2)) *
            ((A_i k y.1.1 x.1.1 * B_i k y.1.2 x.1.2) * ρ y.2 x.2)) *
          star ((if b2 = x.1.2 then (1 : ℂ) else 0) * U (a2, r) (x.1.1, x.2)) := by
    symm
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hOuter :
        (∑ xb : Qubit, ∑ xa : Qubit, ∑ xm : Label B,
          (∑ y : Whole (Label B),
            ((if b1 = y.1.2 then (1 : ℂ) else 0) * U (a1, r) (y.1.1, y.2)) *
              ((A_i k y.1.1 xa * B_i k y.1.2 xb) * ρ y.2 xm)) *
            star ((if b2 = xb then (1 : ℂ) else 0) * U (a2, r) (xa, xm))) =
        ∑ xa : Qubit, ∑ xm : Label B,
          (∑ ya : Qubit, ∑ ym : Label B,
            U (a1, r) (ya, ym) * (A_i k ya xa * ρ ym xm)) *
            star (U (a2, r) (xa, xm)) * B_i k b1 b2 := by
      rw [Finset.sum_eq_single b2]
      · refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xm _ => ?_
        have hInner :
            (∑ y : Whole (Label B),
              ((if b1 = y.1.2 then (1 : ℂ) else 0) * U (a1, r) (y.1.1, y.2)) *
                ((A_i k y.1.1 xa * B_i k y.1.2 b2) * ρ y.2 xm)) =
            (∑ ya : Qubit, ∑ ym : Label B,
              U (a1, r) (ya, ym) * (A_i k ya xa * ρ ym xm)) * B_i k b1 b2 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single b1]
          · simp only [ite_true, one_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun ym _ => by ring
          · intro yb _ hyb; exact Finset.sum_eq_zero fun ya _ => Finset.sum_eq_zero fun ym _ => by
              simp [Ne.symm hyb]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        rw [hInner]
        simp only [ite_true, one_mul]
        ring
      · intro xb _ hxb
        exact Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xm _ => by
          simp [Ne.symm hxb]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    have hRe :
        (∑ xa : Qubit, ∑ xm : Label B,
          (∑ ya : Qubit, ∑ ym : Label B,
            U (a1, r) (ya, ym) * (A_i k ya xa * ρ ym xm)) *
            star (U (a2, r) (xa, xm)) * B_i k b1 b2) =
        (∑ x : Qubit × Label B,
          (∑ y : Qubit × Label B, U (a1, r) y * (A_i k y.1 x.1 * ρ y.2 x.2)) *
            star (U (a2, r) x)) * B_i k b1 b2 := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xm _ => ?_
      rw [Fintype.sum_prod_type]
    rw [← hRe, ← hOuter]
  exact hRHS.symm

omit [Nonempty B] in
/-- Any `localLiftB V` preserves `IsPSDProductSum` on `ω ⊗ ρ` for EVERY PSD bus matrix `ρ`! -/
theorem localLiftB_terminalMatter_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B))
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localLiftB V * (ω ⊗ₖ ρ) * (localLiftB V)ᴴ)) := by
  obtain ⟨ι, _, A_i, B_i, hA, hB, hω⟩ := isPSDProductSum_of_separable hSep
  refine ⟨ι, inferInstance,
    A_i,
    fun k => partialTraceRight (V * (B_i k ⊗ₖ ρ) * Vᴴ),
    hA,
    fun k => partialTraceRight_posSemidef_q _ (((hB k).kronecker hρ).mul_mul_conjTranspose_same V),
    ?_⟩
  have hSumK : (∑ k : ι, A_i k ⊗ₖ B_i k) ⊗ₖ ρ = ∑ k : ι, (A_i k ⊗ₖ B_i k) ⊗ₖ ρ := by
    ext ⟨p, m⟩ ⟨q, n⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hω, hSumK, Matrix.mul_sum, Matrix.sum_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hRHS :
      A_i k a1 a2 *
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, V (b1, r) y * (B_i k y.1 x.1 * ρ y.2 x.2)) *
          star (V (b2, r) x)) =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          ((if a1 = y.1.1 then (1 : ℂ) else 0) * V (b1, r) (y.1.2, y.2)) *
            ((A_i k y.1.1 x.1.1 * B_i k y.1.2 x.1.2) * ρ y.2 x.2)) *
          star ((if a2 = x.1.1 then (1 : ℂ) else 0) * V (b2, r) (x.1.2, x.2)) := by
    symm
    rw [Fintype.sum_prod_type]
    have hOuter :
        (∑ x : Qubit × Qubit, ∑ xm : Label B,
          (∑ y : Whole (Label B),
            ((if a1 = y.1.1 then (1 : ℂ) else 0) * V (b1, r) (y.1.2, y.2)) *
              ((A_i k y.1.1 x.1 * B_i k y.1.2 x.2) * ρ y.2 xm)) *
            star ((if a2 = x.1 then (1 : ℂ) else 0) * V (b2, r) (x.2, xm))) =
        ∑ xb : Qubit, ∑ xm : Label B,
          A_i k a1 a2 *
          ((∑ yb : Qubit, ∑ ym : Label B,
            V (b1, r) (yb, ym) * (B_i k yb xb * ρ ym xm)) *
            star (V (b2, r) (xb, xm))) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · refine Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun xm _ => ?_
        have hInner :
            (∑ y : Whole (Label B),
              ((if a1 = y.1.1 then (1 : ℂ) else 0) * V (b1, r) (y.1.2, y.2)) *
                ((A_i k y.1.1 a2 * B_i k y.1.2 xb) * ρ y.2 xm)) =
            A_i k a1 a2 * (∑ yb : Qubit, ∑ ym : Label B,
              V (b1, r) (yb, ym) * (B_i k yb xb * ρ ym xm)) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a1]
          · simp only [ite_true, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun yb _ => Finset.sum_congr rfl fun ym _ => by ring
          · intro ya _ hya; exact Finset.sum_eq_zero fun yb _ => Finset.sum_eq_zero fun ym _ => by
              simp [Ne.symm hya]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        rw [hInner]
        simp only [ite_true, one_mul]
        ring
      · intro xa _ hxa
        exact Finset.sum_eq_zero fun xb _ => Finset.sum_eq_zero fun xm _ => by
          simp [Ne.symm hxa]
      · intro h; exact (h (Finset.mem_univ a2)).elim
    rw [hOuter]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xb _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xm _ => ?_
    rw [Fintype.sum_prod_type]
  exact hRHS.symm

/-- Predicate: a `LocalLetter B` acts on Site A (resp. Site B). -/
def isSiteALetter : LocalLetter B → Prop
  | .siteA _ => True
  | .siteB _ => False

def isSiteBLetter : LocalLetter B → Prop
  | .siteA _ => False
  | .siteB _ => True

omit [Fintype B] [Nonempty B] in
private lemma localLiftA_one : localLiftA (1 : CMatrix (Qubit × Label B) (Qubit × Label B)) = 1 := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftA_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp [hb, ha, hm]

omit [Fintype B] [Nonempty B] in
private lemma localLiftB_one : localLiftB (1 : CMatrix (Qubit × Label B) (Qubit × Label B)) = 1 := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftB_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftA_mul (U V : CMatrix (Qubit × Label B) (Qubit × Label B)) :
    localLiftA U * localLiftA V = localLiftA (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, localLiftA_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single b1]
  · simp only [localLiftA_apply, ite_true, one_mul]
    by_cases hb : b1 = b2
    · subst hb
      simp only [ite_true, one_mul]
      rw [Fintype.sum_prod_type]
    · simp only [hb, ite_false, zero_mul, mul_zero]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => rfl
  · intro b _ hb
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => by
      simp only [localLiftA_apply, if_neg (Ne.symm hb), zero_mul]
  · intro h; exact (h (Finset.mem_univ b1)).elim

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftB_mul (U V : CMatrix (Qubit × Label B) (Qubit × Label B)) :
    localLiftB U * localLiftB V = localLiftB (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, localLiftB_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a1]
  · simp only [localLiftB_apply, ite_true, one_mul]
    by_cases ha : a1 = a2
    · subst ha
      simp only [ite_true, one_mul]
      rw [Fintype.sum_prod_type]
    · simp only [ha, ite_false, zero_mul, mul_zero]
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => rfl
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by
      simp only [localLiftB_apply, if_neg (Ne.symm ha), zero_mul]
  · intro h; exact (h (Finset.mem_univ a1)).elim

omit [Nonempty B] in
/-- Any all-`siteA` circuit collapses to a single `localLiftA U`. -/
theorem localCircuit_allSiteA_eq_localLiftA (w : List (LocalLetter B))
    (hA : ∀ l ∈ w, isSiteALetter l) :
    ∃ U : CMatrix (Qubit × Label B) (Qubit × Label B), localCircuit w = localLiftA U := by
  induction w with
  | nil => exact ⟨1, by simp [localCircuit, localLiftA_one]⟩
  | cons l ws ih =>
    obtain ⟨U_ws, hws⟩ := ih (fun x hx => hA x (List.mem_cons_of_mem l hx))
    cases l with
    | siteA U_l =>
      refine ⟨U_ws * U_l, ?_⟩
      simp only [localCircuit, LocalLetter.toMatrix, hws, localLiftA_mul]
    | siteB _ =>
      exact False.elim (hA _ List.mem_cons_self)

omit [Nonempty B] in
/-- Any all-`siteB` circuit collapses to a single `localLiftB V`. -/
theorem localCircuit_allSiteB_eq_localLiftB (w : List (LocalLetter B))
    (hB : ∀ l ∈ w, isSiteBLetter l) :
    ∃ V : CMatrix (Qubit × Label B) (Qubit × Label B), localCircuit w = localLiftB V := by
  induction w with
  | nil => exact ⟨1, by simp [localCircuit, localLiftB_one]⟩
  | cons l ws ih =>
    obtain ⟨V_ws, hws⟩ := ih (fun x hx => hB x (List.mem_cons_of_mem l hx))
    cases l with
    | siteA _ =>
      exact False.elim (hB _ List.mem_cons_self)
    | siteB V_l =>
      refine ⟨V_ws * V_l, ?_⟩
      simp only [localCircuit, LocalLetter.toMatrix, hws, localLiftB_mul]

/-- **UNCONDITIONAL REACHED-ORDER SCHUR POSITIVITY FOR ALL ONE-SITE CIRCUITS (`localLiftA` / `localLiftB`,
ARBITRARY `|B|`, ARBITRARY WORD LENGTH, ARBITRARY SCALAR OR NON-SCALAR `K`, ARBITRARY SEPARABLE `ω`!):** -/
theorem reachedOrderSchurForm_posSemidef_of_oneSite (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hOneSite : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V))
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0) :
    (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  apply reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef ctx f hf Ktilde hKh hKsq hComm
    hCompare s hs z hz
  have hZpsd : (Matrix.vecMulVec z (star z)).PosSemidef := by
    let colZ : CMatrix (Label B) (Fin 1) := Matrix.of fun i _ => z i
    have hEq : Matrix.vecMulVec z (star z) = colZ * (1 : CMatrix (Fin 1) (Fin 1)) * colZᴴ := by
      ext i j; simp [colZ, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same colZ
  apply isPSDProductSum_ppt
  unfold terminalMatter
  rcases hOneSite with ⟨U, hU⟩ | ⟨V, hV⟩
  · rw [hU]
    exact localLiftA_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep U _ hZpsd
  · rw [hV]
    exact localLiftB_terminalMatter_isPSDProductSum ctx.ω.matrix ctx.hSep V _ hZpsd

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — ALL ONE-SITE
NON-PRODUCT TYPE-II CIRCUITS (`allSiteA` OR `allSiteB`, ARBITRARY `|B|`, ARBITRARY WORD LENGTH,
ARBITRARY SCALAR OR NON-SCALAR `K`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_oneSite_circuit
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
          ¬ IsDiagonalB1 ctx)
    (hOneSiteExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
          (∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_reached_sector_schur_or_signed_defect kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  left
  have hOS : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V) := by
    rcases hOneSiteExtracted rest hrest e ctx wordLetters temporalLetters
        hOrder hω hWord hTemp hT hTempCirc hReidx with hA | hB'
    · obtain ⟨U, hU⟩ := localCircuit_allSiteA_eq_localLiftA wordLetters hA
      exact Or.inl ⟨U, hT.symm.trans hU⟩
    · obtain ⟨V, hV⟩ := localCircuit_allSiteB_eq_localLiftB wordLetters hB'
      exact Or.inr ⟨V, hT.symm.trans hV⟩
  intro s hs z hz _
  exact reachedOrderSchurForm_posSemidef_of_oneSite ctx d.f d.hf d.Ktilde d.hKh d.hKsq
    d.hComm d.hCompare hOS s hs z hz

end NonProductReachedOrderSchur

/-! ## Section 7: Upgraded Unified Master Return (`1 / 100, 1 / 1000`, ZERO `hOrbitSepExit`) -/

section UpgradedMasterReturn

/-- **ROUND-12 UPGRADED UNIFIED MASTER RETURN (`r2_ii_clocked_orbit_and_nonproduct_schur_close`):**
Strictly subsumes Module #193's `r2_ii_reached_sector_schur_or_signed_defect` at literal
`1 / 100, 1 / 1000` (ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!) by discharging EVERY
extracted strict-B2 Type-II `.quantum` model via ANY of:
1. **Reached-Order Kraus Schur-Adjugate Positivity (`F_s(z) ⪰ 0`)** (including Contraction+Residual
   `(C, E)` at `η = 11/1000` AND arbitrary-`|B|` One-Site `allSiteA`/`allSiteB` circuits),
2. **UNCONDITIONAL Arbitrary-`|B|` Product-Unitary Direct `False` Closure** (`T = U_m ⊗ₖ V_b`,
   ZERO `hNoSameOrder`, ZERO `|B| = 2`!),
3. **Scalar-`K` Two-Sign-Active `H` OR No-Same-Sign-Cross-Order-Coarrival Direct `False` Closures**,
4. **Universal Clocked-Orbit `offdiag(D_r^W) ∉ ℂ • H` Proportionality Violation**,
5. **Canonical `X_anti = [P_0, H]` `W * D^s` / `W * (Dᴴ)^s` Annihilation Violation**,
6. **Scalar-`K` Exact-Block-Support / Full-Rank-`ω` `Tᴴ` Off-Diagonal Rigidity Violation**,
7. **Clocked-Orbit `D^s * W` Order-Contrast Signed-Clock-Power Non-Commutation**,
8. **Separable Relative-Clock Scalar Action `(R_A ⊗ₖ R_B) ω = c • ω` Contradiction**,
9. **Arbitrary-`K` Two-Sign `X_0` `W`-Matter Balance Violation (All `W ∈ ctx.G`)**, or
10. **Spelling-Independent `TDAlphabet` Cross-Fibre NPT Contradiction**! -/
theorem r2_ii_clocked_orbit_and_nonproduct_schur_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
          ¬ IsDiagonalB1 ctx)
    (hExit :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          -- Exit 1: Reached-order Kraus Schur form F_s(z) >= 0 in both sectors
          (∀ s : ℂ, (s = 1 ∨ s = -1) →
            ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
              (∑ i, star (z i) * z i = 1) →
              (reachedOrderSchurForm ctx d.Ktilde d.hKh s z).PosSemidef)
          ∨
          -- Exit 2: Contraction+Residual decomposition at eta = 11/1000
          (∀ s : ℂ, (s = 1 ∨ s = -1) →
            ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
              (∑ i, star (z i) * z i = 1) →
              ∃ (C : CMatrix (PacketIdx (Fin rest) s) (PacketIdx (Fin rest) s)) (E : QMat),
                ((1 : CMatrix (PacketIdx (Fin rest) s) (PacketIdx (Fin rest) s)) - Cᴴ * C).PosSemidef ∧
                ((((11 / 1000 : ℝ) * (11 / 1000 : ℝ) : ℝ) : ℂ) • (1 : QMat) - Eᴴ * E).PosSemidef ∧
                (krausPacketG ctx d.Ktilde d.hKh s z 0 * (krausPacketG ctx d.Ktilde d.hKh s z 1)ᴴ)ᴴ =
                  krausPacketG ctx d.Ktilde d.hKh s z 0 * C * (krausPacketG ctx d.Ktilde d.hKh s z 1)ᴴ + E)
          ∨
          -- Exit 3: Arbitrary-|B| One-Site circuit (allSiteA or allSiteB)
          ((∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l))
          ∨
          -- Exit 4: UNCONDITIONAL Arbitrary-|B| Product Unitary T = U_m ⊗ V_b (ZERO hNoSameOrder!)
          (∃ (U_m : Matter) (V_b : BusMat (Fin rest)),
            (U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1) ∧
            (V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1) ∧
            ctx.T = U_m ⊗ₖ V_b)
          ∨
          -- Exit 5: Scalar K with two-sign-active H OR no same-sign cross-order coarrival
          ((∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) ∧
            ((sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) ∨
             ¬ ∃ (r i j : Label (Fin rest)),
               i.1 = 0 ∧ j.1 = 1 ∧ d.f i = d.f j ∧
               compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
               compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0))
          ∨
          -- Exit 6: Universal clocked-orbit offdiag(D_r^W) proportionality violation
          (∃ W ∈ ctx.G, ∃ r a b a₀ b₀ : Label (Fin rest), a ≠ b ∧ a₀ ≠ b₀ ∧
            d.H a₀ b₀ * compressedEffect ctx.ω.matrix W r a b ≠
              d.H a b * compressedEffect ctx.ω.matrix W r a₀ b₀)
          ∨
          -- Exit 7: Canonical X_anti = [P_0, H] clocked W * D^s / W * (Dᴴ)^s violation
          (∃ W ∈ ctx.G, ∃ s : ℕ,
            let D := sharedTemporalOp (B := Fin rest) ctx.LA ctx.LB
            let X := crossOrderAntiPartner d.H
            partialTraceRight ((W * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * D ^ s)ᴴ) ≠ 0 ∨
            (∃ r : Label (Fin rest), (compressedEffect ctx.ω.matrix (W * D ^ s) r * X).trace ≠ 0) ∨
            partialTraceRight ((W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * Dᴴ ^ s)ᴴ) ≠ 0 ∨
            (∃ r : Label (Fin rest), (compressedEffect ctx.ω.matrix (W * Dᴴ ^ s) r * X).trace ≠ 0))
          ∨
          -- Exit 8: Scalar-K exact-block-support Tᴴ off-diagonal rigidity violation
          (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
            (∀ r i : Label (Fin rest), d.f i ≠ ε * physicalSign r.1 → matterBlock ctx.T r i = 0) ∧
            (∃ i₀ j₀ : Label (Fin rest), i₀.1 ≠ j₀.1 ∧ d.H j₀ i₀ ≠ 0) ∧
            ((∃ i r₀ r₁ : Label (Fin rest), r₀ ≠ r₁ ∧ compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ ≠ 0) ∨
             (∃ r₀ r₁ : Label (Fin rest), r₀ ≠ r₁ ∧
               ∑ i : Label (Fin rest), (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i ≠ 0)))
          ∨
          -- Exit 9: Clocked-orbit D^s * W order-contrast signed-clock-power non-commutation
          (∃ W ∈ ctx.G, ∃ X : BusMat (Fin rest), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
            ∃ s : ℕ,
              ¬ Commute (signedClockPowPosII ctx s) (orderResolvedReadoutII ctx W X 0) ∨
              ¬ Commute (signedClockPowNegII ctx s) (orderResolvedReadoutII ctx W X 0))
          ∨
          -- Exit 10: Separable relative-clock scalar action (R_A ⊗ R_B) ω = c ω
          (∃ c : ℂ, (relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix)
          ∨
          -- Exit 11: Arbitrary-K two-sign X_0 W-matter imbalance (all W ∈ ctx.G)
          (∃ W ∈ ctx.G,
            ((embedSectorPhase d.H d.f (-1) * embedSectorPhase d.H d.f (-1)).trace) •
                orbitMatterReadout ctx W (embedSectorPhase d.H d.f 1) ≠
              ((embedSectorPhase d.H d.f 1 * embedSectorPhase d.H d.f 1).trace) •
                orbitMatterReadout ctx W (embedSectorPhase d.H d.f (-1)))
          ∨
          -- Exit 12: Spelling-independent TDAlphabet cross-fibre NPT contradiction
          (∃ k₀ : Label (Fin rest),
            (∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label (Fin rest)))),
             ∀ w ∈ coordSubspace ({k₀} : Finset (Label (Fin rest))),
               Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx)) ∧
            ¬ (Classification.partialTranspose
                (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_reached_sector_schur_or_signed_defect kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hExit rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx with
    hSchur | hCR | hOS | hProd | hScal | hProp | hAnti | hThRig | hOrdNC | hRelScal | hTwoW | hTD
  · exact Or.inl hSchur
  · refine Or.inl fun s hs z hz hNorm => ?_
    obtain ⟨C, E, hC, hE, hSplit⟩ := hCR s hs z hz hNorm
    exact reachedOrderSchurForm_posSemidef_of_contraction_plus_residual ctx d.f d.hf d.Ktilde
      d.hKh d.hKsq d.hComm d.hCompare s hs z hz C E hC hE hSplit
  · refine Or.inl fun s hs z hz _ => ?_
    have hLift : (∃ U, ctx.T = localLiftA U) ∨ (∃ V, ctx.T = localLiftB V) := by
      rcases hOS with hA | hB'
      · obtain ⟨U, hU⟩ := localCircuit_allSiteA_eq_localLiftA wordLetters hA
        exact Or.inl ⟨U, hT.symm.trans hU⟩
      · obtain ⟨V, hV⟩ := localCircuit_allSiteB_eq_localLiftB wordLetters hB'
        exact Or.inr ⟨V, hT.symm.trans hV⟩
    exact reachedOrderSchurForm_posSemidef_of_oneSite ctx d.f d.hf d.Ktilde d.hKh d.hKsq
      d.hComm d.hCompare hLift s hs z hz
  · obtain ⟨U_m, V_b, hUm, hVb, hTprod⟩ := hProd
    exact (ctx_strict_b2_false_of_product_unitary ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.hOppBus
      d.Ktilde d.hKh d.hKsq d.hComm d.hCompare U_m V_b hUm hVb hTprod).elim
  · obtain ⟨⟨ε, hε, hSc⟩, hArm⟩ := hScal
    rcases hArm with ⟨hPos, hNeg⟩ | hNoCoarr
    · exact Or.inr (Or.inl ⟨⟨ε, hε, hSc⟩, hPos, hNeg⟩)
    · exact (ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II ctx d.H d.hH d.hd d.hn d.hk
        d.f d.hf d.hOppBus d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hSc hNoCoarr).elim
  · exact (ctx_false_of_orbit_offdiag_not_proportional_to_H ctx d.H d.hk hProp).elim
  · exact (ctx_false_of_crossOrderAntiPartner_clock_violation ctx d.H d.hk hAnti).elim
  · obtain ⟨ε, hε, hEB, hCE, hV⟩ := hThRig
    exact (ctx_false_of_scalarK_adjoint_offdiag_violation ctx d.H d.hk d.f ε hε hEB hCE hV).elim
  · exact (ctx_false_of_orderResolvedReadoutII_noncomm ctx hOrdNC).elim
  · obtain ⟨c, hFix⟩ := hRelScal
    exact (ctx_false_of_relativeClockAB_scalar_on_omega ctx c hFix).elim
  · exact (ctx_false_of_twoSign_H_X0_W_matter_ne_zero ctx d.H d.hH d.hd d.hk d.f d.hf d.Ktilde
      d.hKh d.hKsq d.hComm d.hCompare hTwoW).elim
  · exact Or.inr (Or.inr (Or.inr hTD))

end UpgradedMasterReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose
