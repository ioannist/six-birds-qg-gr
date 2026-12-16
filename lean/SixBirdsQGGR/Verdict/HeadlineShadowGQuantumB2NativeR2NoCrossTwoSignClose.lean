import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose

/-! # Unconditional Two-Sign Kernel Contradiction & Scalar-`K` Cross-Order Coarrival Necessity (Module #190)

Strictly additive thin child module importing frozen Module #189
(`HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose.lean`), closing the Round-3
breakthroughs on `V2.V.ROWS.Q.2.IGGI_NOCROSS` under `ROUTE-IGGI-NOCROSS-GRADED-CONTRAST`:

1. **Theorem 1 — UNCONDITIONAL Direct `False` for Scalar `K` + Two-Sign-Active `H`**
   (`ctx_false_of_scalarK_twoSign_H`, `scalarK_forces_oneSign_H`, and standalone model-level
   `11 / 1000` return `quantum_strict_b2_r2_iggi_nocross_not_gie_of_scalarK_twoSign_H`):
   - **ZERO `hDiagNN`**, **ZERO `hVanishT`**, **ZERO `hNoCross`**, **ZERO clock premise**,
     **ZERO `hBranch`**, arbitrary finite nonempty bus `B`, arbitrary word length!
   - Proof: by exact `ω_±` block annihilation (`matterBlock_mul_omegaPlusMinus_eq_zero_of_mismatch`),
     under `K * ω = ± ω` every terminal population `p_r(X) = Tr(compressedEffect ω T r * X)`
     reads ONLY ONE `f`-sign sector (`+` or `-`). Therefore the explicit kernel probe
     `X_0 = Tr(HNeg^2) • HPos - Tr(HPos^2) • HNeg ∈ Ker_T` forces `p_r(HPos) = 0` and
     `p_r(HNeg) = 0` on every `r`, hence `p_r(H) = 0` for ALL `r` and `(orderProj c * H).trace = 0`
     ⇒ `H ∈ Ker_T` ⇒ `(H * H).trace = 0`, contradicting `H.IsHermitian ∧ H ≠ 0` ⇒ `False`!

2. **Theorem 2 — UNCONDITIONAL Direct `False` for Scalar `K` Without Same-Sign Cross-Order
   Coarrival on Active `S_±`** (`ctx_false_of_scalarK_activeSign_orderSplit_in_span`,
   `ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival`,
   `ctx_exists_sameSign_crossOrder_coarrival_of_scalarK`, and standalone model-level `11 / 1000`
   return `quantum_strict_b2_r2_iggi_nocross_not_gie_of_scalarK_no_sameSign_coarrival`):
   - **ZERO `hDiagNN`**, **ZERO `hVanishT`**, **ZERO `hNoCross`**, **ZERO clock premise**,
     **ZERO `hBranch`**, arbitrary finite nonempty bus `B`, arbitrary word length!
   - Proof: by Theorem 1, `H` is supported on a single sign sector `S_σ` (`|S_σ| = |B|` via `hOpp`).
     If the active-sign order-0 projector `P_{0,σ}` lies in `span_ℂ {D_{(q_match, b)} : b : B}`
     (automatic whenever no matched row `r` has cross-order coarrival inside `S_σ`, using PSD
     diagonal vanishing `D_r i i = 0 → T_{r,i} ω = 0`), then the `(|B| + 1)`-dimensional space
     `span({E_{i,i} : i ∈ S_σ} ∪ {H})` has a nonzero vector `X` annihilated by all `|B|` matched
     population effects `D_{(q_match, b)}`, hence `X ∈ Ker_T`, contradicting `hKern`!
   - Positive contrapositive: EVERY strict B2 scalar-`K` context MUST possess an explicit matched
     row `r` and cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1, f i = f j = σ`) with BOTH
     `D_r i i ≠ 0` and `D_r j j ≠ 0` (`T_{r,i} ω ≠ 0 ∧ T_{r,j} ω ≠ 0`), feeding directly into
     Module #189's `ctx_crossOrder_clock_annihilation`!

3. **Theorem 3 — Non-Scalar `K` Two-Sign-Active `H` Exact `X_0` Matter & Contrast Obstructions**
   (`ctx_false_of_twoSign_H_X0_matter_ne_zero`, `ctx_false_of_twoSign_H_X0_F0_noncomm`, and
   standalone model-level `11 / 1000` return
   `quantum_strict_b2_r2_iggi_nocross_not_gie_of_twoSign_H_X0_matter_ne_zero`):
   - Matches Phase 0A Suite 2's sharpness control `T_2s_ns` (`K = Z_A ⊗ I_B`), where pop-only
     Theorem 1 is sharp (`rk = 7/7`, `T_pop_leak = None`) yet `X_0 ∈ Ker_T` immediately contradicts
     `ctx.hAnn` via `α • Φ_T(HPos) ≠ β • Φ_T(HNeg)` at `W = T`!

4. **Master Consumer Bridge** (`phaseDetF_nonneg_of_twosign_close`, `iggi_nocross_twosign_close`):
   - Completely removes `hDiagNN` and `hVanishT` from the scalar-`K` two-sign-active `H` branch
     and adds the unconditional scalar-`K` coarrival-necessity and non-scalar-`K` `X_0` exits
     directly into frozen Module #189 and Module #147 at literal `11 / 1000`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

/-! ## Section 1: Exact `compressedEffect` Block Formula, PSD Vanishing, & Scalar-`K` Annihilation -/

omit [Nonempty B] in
/-- Exact matrix-entry formula for `compressedEffect`:
`(compressedEffect ω T r) a b = Tr(matterBlock T r b * ω * (matterBlock T r a)ᴴ)`. -/
theorem compressedEffect_apply_eq_trace_matterBlock
    (ω : Matter) (T : Gate B) (r a b : Label B) :
    compressedEffect ω T r a b =
      (matterBlock T r b * ω * (matterBlock T r a)ᴴ).trace := by
  have hMid : ∀ p q : Path,
      (Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * T) (q, a) (p, b) =
        ∑ x : Path, star (T (x, r) (q, a)) * T (x, r) (p, b) := by
    intro p q
    rw [Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single r]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro y' _ hy'; simp [Matrix.kroneckerMap_apply, hy'.symm]
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun y' _ => ?_
        simp [Matrix.kroneckerMap_apply, hx']
      · intro h; exact (h (Finset.mem_univ x)).elim
    · intro y _ hy
      have h0 : (Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))) (q, a) (x, y) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        simp [Matrix.kroneckerMap_apply, hy.symm]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp only [compressedEffect]
  have hL : ∑ p : Path, ∑ q : Path,
        ω p q * (Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * T) (q, a) (p, b) =
      ∑ p : Path, ∑ q : Path, ∑ x : Path,
        ω p q * (star (T (x, r) (q, a)) * T (x, r) (p, b)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hMid p q, Finset.mul_sum]
  rw [hL]
  have hR : (matterBlock T r b * ω * (matterBlock T r a)ᴴ).trace =
      ∑ x : Path, ∑ q : Path, ∑ p : Path,
        T (x, r) (p, b) * ω p q * star (T (x, r) (q, a)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      matterBlock, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
  rw [hR]
  rw [Finset.sum_comm]
  trans (∑ q : Path, ∑ x : Path, ∑ p : Path,
      ω p q * (star (T (x, r) (q, a)) * T (x, r) (p, b)))
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => ?_
    ring

/-- The compressed effects of any unitary `ctx.T` sum to the identity matrix on `Label B`. -/
theorem sum_compressedEffect_univ_eq_one (ctx : QuantumContext B) :
    ∑ r : Label B, compressedEffect ctx.ω.matrix ctx.T r = (1 : BusMat B) := by
  apply sum_compressedEffect_subset_eq_proj ctx.ω.matrix ctx.ω.trace_one ctx.T Finset.univ 1
  have hD : diagProj (Finset.univ : Finset (Label B)) = (1 : BusMat B) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [diagProj]
    · simp [diagProj, hab]
  rw [hD]
  have hId : ((1 : Matter) ⊗ₖ (1 : BusMat B)) = (1 : Gate B) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    by_cases hpq : p = q
    · subst hpq
      by_cases hab : a = b
      · subst hab; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, hab]
    · simp [Matrix.kroneckerMap_apply, hpq]
  rw [hId, Matrix.mul_one]
  exact (ctx.hG_unit ctx.T ctx.hT_mem).1

/-- For any positive semidefinite Hermitian matrix `ω`, `vᴴ ω v = 0` implies `ω *ᵥ v = 0`. -/
private theorem posSemidef_mulVec_eq_zero_of_quad_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : CMatrix ι ι} (hω : ω.PosSemidef) (v : ι → ℂ)
    (h0 : star v ⬝ᵥ ω.mulVec v = 0) :
    ω.mulVec v = 0 := by
  have hH : ω.IsHermitian := hω.isHermitian
  have hSymm : ∀ x y : ι → ℂ, star y ⬝ᵥ ω.mulVec x = star (star x ⬝ᵥ ω.mulVec y) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (ω i j) = ω j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
    rw [star_star, hij]; ring
  have hZeroIP : ∀ w : ι → ℂ, star w ⬝ᵥ ω.mulVec v = 0 := by
    intro w
    have hReZero : ∀ u : ι → ℂ, (star u ⬝ᵥ ω.mulVec v).re = 0 := by
      intro u
      have hQuad : ∀ t : ℝ,
          0 ≤ (2 * t) * (star u ⬝ᵥ ω.mulVec v).re + t ^ 2 * (star u ⬝ᵥ ω.mulVec u).re := by
        intro t
        let z : ι → ℂ := v + (t : ℂ) • u
        have hNN : 0 ≤ (star z ⬝ᵥ ω.mulVec z).re := by
          have hz := hω.dotProduct_mulVec_nonneg z
          exact (Complex.nonneg_iff.mp hz).1
        have hExp : star z ⬝ᵥ ω.mulVec z =
            (star v ⬝ᵥ ω.mulVec v) +
            (t : ℂ) * (star v ⬝ᵥ ω.mulVec u) +
            (t : ℂ) * (star u ⬝ᵥ ω.mulVec v) +
            ((t * t : ℝ) : ℂ) * (star u ⬝ᵥ ω.mulVec u) := by
          have hStarZ : star z = star v + (t : ℂ) • star u := by
            ext i; simp [z, Complex.conj_ofReal]
          have hMz : ω.mulVec z = ω.mulVec v + (t : ℂ) • ω.mulVec u := by
            simp [z, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [hStarZ, hMz, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
          ring
        have hConj : (star v ⬝ᵥ ω.mulVec u) = star (star u ⬝ᵥ ω.mulVec v) := hSymm u v
        rw [hExp, h0, zero_add, hConj] at hNN
        have hRe : (((t : ℂ) * star (star u ⬝ᵥ ω.mulVec v) +
            (t : ℂ) * (star u ⬝ᵥ ω.mulVec v) +
            ((t * t : ℝ) : ℂ) * (star u ⬝ᵥ ω.mulVec u)).re) =
            (2 * t) * (star u ⬝ᵥ ω.mulVec v).re + t ^ 2 * (star u ⬝ᵥ ω.mulVec u).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rwa [← hRe]
      set a : ℝ := (star u ⬝ᵥ ω.mulVec v).re
      set b : ℝ := (star u ⬝ᵥ ω.mulVec u).re
      by_contra ha
      have h1 := hQuad (-a / (|b| + 1))
      have hb_pos : 0 < |b| + 1 := by positivity
      have hb_le : b ≤ |b| := le_abs_self b
      have hSq_nn : 0 ≤ (-a / (|b| + 1)) ^ 2 := sq_nonneg _
      have hEval : (2 * (-a / (|b| + 1))) * a + (-a / (|b| + 1)) ^ 2 * b ≤
          -(a ^ 2 / (|b| + 1)) := by
        have hStep : (-a / (|b| + 1)) ^ 2 * b ≤ (-a / (|b| + 1)) ^ 2 * (|b| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hSq_nn
        have hId : (2 * (-a / (|b| + 1))) * a + (-a / (|b| + 1)) ^ 2 * (|b| + 1) =
            -(a ^ 2 / (|b| + 1)) := by
          field_simp [ne_of_gt hb_pos]; ring
        linarith
      have hNeg : -(a ^ 2 / (|b| + 1)) < 0 := by
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        have hdiv : 0 < a ^ 2 / (|b| + 1) := div_pos ha2 hb_pos
        linarith
      linarith
    have hRe := hReZero w
    have hIm : (star w ⬝ᵥ ω.mulVec v).im = 0 := by
      have hI := hReZero (Complex.I • w)
      have hEq : star (Complex.I • w) ⬝ᵥ ω.mulVec v = (-Complex.I) * (star w ⬝ᵥ ω.mulVec v) := by
        have hS : star (Complex.I • w) = (-Complex.I) • star w := by
          ext i; simp
        rw [hS, smul_dotProduct, smul_eq_mul]
      rw [hEq] at hI
      simpa [Complex.mul_re] using hI
    exact Complex.ext hRe hIm
  ext i
  have hE := hZeroIP (Pi.single i 1)
  have hLHS : star (Pi.single i (1 : ℂ)) ⬝ᵥ ω.mulVec v = (ω.mulVec v) i := by
    simp [dotProduct, Pi.single_apply]
  rw [hLHS] at hE
  exact hE

/-- **PSD DIAGONAL VANISHING LAW:**
If `(compressedEffect ctx.ω.matrix ctx.T r) i i = 0`, then `matterBlock ctx.T r i * ctx.ω.matrix = 0`! -/
theorem matterBlock_mul_omega_eq_zero_of_compressedEffect_diag_eq_zero
    (ctx : QuantumContext B) (r i : Label B)
    (h0 : compressedEffect ctx.ω.matrix ctx.T r i i = 0) :
    matterBlock ctx.T r i * ctx.ω.matrix = 0 := by
  let A : Matter := matterBlock ctx.T r i
  have hTr0 : (A * ctx.ω.matrix * Aᴴ).trace = 0 := by
    rw [← compressedEffect_apply_eq_trace_matterBlock]; exact h0
  have hSumRe : ∑ k : Path, (star (fun q => Aᴴ q k) ⬝ᵥ ctx.ω.matrix.mulVec (fun q => Aᴴ q k)).re = 0 := by
    have hEq : (A * ctx.ω.matrix * Aᴴ).trace =
        ∑ k : Path, star (fun q => Aᴴ q k) ⬝ᵥ ctx.ω.matrix.mulVec (fun q => Aᴴ q k) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [star_star]; ring
    have hRe0 : (A * ctx.ω.matrix * Aᴴ).trace.re = 0 := by rw [hTr0]; rfl
    rw [hEq, Complex.re_sum] at hRe0
    exact hRe0
  have hNN : ∀ k ∈ (Finset.univ : Finset Path),
      0 ≤ (star (fun q => Aᴴ q k) ⬝ᵥ ctx.ω.matrix.mulVec (fun q => Aᴴ q k)).re := by
    intro k _
    exact (Complex.nonneg_iff.mp (ctx.ω.positive.dotProduct_mulVec_nonneg (fun q => Aᴴ q k))).1
  have hColZero : ∀ k : Path, ctx.ω.matrix.mulVec (fun q => Aᴴ q k) = 0 := by
    intro k
    have hReK := (Finset.sum_eq_zero_iff_of_nonneg hNN).mp hSumRe k (Finset.mem_univ k)
    have hImK := (Complex.nonneg_iff.mp (ctx.ω.positive.dotProduct_mulVec_nonneg (fun q => Aᴴ q k))).2
    have hQuad0 : star (fun q => Aᴴ q k) ⬝ᵥ ctx.ω.matrix.mulVec (fun q => Aᴴ q k) = 0 :=
      Complex.ext hReK hImK.symm
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero ctx.ω.positive _ hQuad0
  have hOmAh : ctx.ω.matrix * Aᴴ = 0 := by
    ext p k
    have hk := congrFun (hColZero k) p
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk
  have hAdj := congrArg Matrix.conjTranspose hOmAh
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
    ctx.ω.positive.isHermitian.eq] at hAdj
  exact hAdj

/-- If either `matterBlock ctx.T r a * ω = 0` or `matterBlock ctx.T r b * ω = 0`, then
`(compressedEffect ctx.ω.matrix ctx.T r) a b = 0`. -/
theorem compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero
    (ctx : QuantumContext B) (r a b : Label B)
    (h0 : matterBlock ctx.T r b * ctx.ω.matrix = 0 ∨ matterBlock ctx.T r a * ctx.ω.matrix = 0) :
    compressedEffect ctx.ω.matrix ctx.T r a b = 0 := by
  rw [compressedEffect_apply_eq_trace_matterBlock]
  rcases h0 with hb | ha
  · rw [hb, Matrix.zero_mul, Matrix.trace_zero]
  · have ha' : ctx.ω.matrix * (matterBlock ctx.T r a)ᴴ = 0 := by
      have hAdj := congrArg Matrix.conjTranspose ha
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
        ctx.ω.positive.isHermitian.eq] at hAdj
      exact hAdj
    rw [Matrix.mul_assoc, ha', Matrix.mul_zero, Matrix.trace_zero]

/-- Exact scalar-`K` mismatch annihilation:
- If `K * ω = ω`, then `(r.1 = 1 ∧ f i = 1) ∨ (r.1 = 0 ∧ f i = -1) → T_{r,i} ω = 0`.
- If `K * ω = -ω`, then `(r.1 = 0 ∧ f i = 1) ∨ (r.1 = 1 ∧ f i = -1) → T_{r,i} ω = 0`. -/
theorem matterBlock_mul_omega_eq_zero_of_scalarK_mismatch (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r i : Label B) :
    (K * ctx.ω.matrix = ctx.ω.matrix →
      ((r.1 = 1 ∧ f i = 1) ∨ (r.1 = 0 ∧ f i = -1)) →
      matterBlock ctx.T r i * ctx.ω.matrix = 0) ∧
    (K * ctx.ω.matrix = -ctx.ω.matrix →
      ((r.1 = 0 ∧ f i = 1) ∨ (r.1 = 1 ∧ f i = -1)) →
      matterBlock ctx.T r i * ctx.ω.matrix = 0) := by
  have hMis := matterBlock_mul_omegaPlusMinus_eq_zero_of_mismatch ctx K f hK hComm hSq hCompare r i
  constructor
  · intro hK1 hCond
    have hOmP : omegaPlus ctx K = ctx.ω.matrix := by
      unfold omegaPlus; rw [hK1]
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [← hOmP]
    exact hMis.1 hCond
  · intro hKm1 hCond
    have hOmM : omegaMinus ctx K = ctx.ω.matrix := by
      unfold omegaMinus; rw [hKm1, sub_neg_eq_add]
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [← hOmM]
    exact hMis.2 hCond

/-! ## Shared Elementary `HPos`/`HNeg` Algebraic Helpers -/

private theorem HPos_add_HNeg' (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    H = HPos f H + HNeg f H := by
  ext i j
  simp only [Matrix.add_apply, HPos, HNeg]
  rcases hf i with hi | hi <;> rcases hf j with hj | hj
  · simp [hi, hj]; norm_num
  · have hZero := strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare
      i j (by rw [hi, hj]; norm_num)
    simp [hi, hj, hZero]
  · have hZero := strict_H_eq_zero_of_f_ne ctx H hKern K f hf hK hComm hSq hCompare
      i j (by rw [hi, hj]; norm_num)
    simp [hi, hj, hZero]
  · simp [hi, hj]; norm_num

omit [DecidableEq B] [Nonempty B] in
private theorem HPos_mul_HNeg_zero (f : Label B → ℂ) (H : BusMat B) :
    HPos f H * HNeg f H = 0 := by
  ext i j
  simp only [Matrix.mul_apply, HPos, HNeg, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : f k = 1
  · simp [hk]; norm_num
  · simp [hk]

omit [DecidableEq B] [Nonempty B] in
private theorem HNeg_mul_HPos_zero (f : Label B → ℂ) (H : BusMat B) :
    HNeg f H * HPos f H = 0 := by
  ext i j
  simp only [Matrix.mul_apply, HPos, HNeg, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : f k = 1
  · simp [hk]; norm_num
  · simp [hk]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem HPos_herm {f : Label B → ℂ} {H : BusMat B} (hH : H.IsHermitian) :
    (HPos f H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, HPos]
  have hHij : star (H j i) = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  by_cases h : f i = 1 ∧ f j = 1
  · simp [h, hHij]
  · have h' : ¬ (f j = 1 ∧ f i = 1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem HNeg_herm {f : Label B → ℂ} {H : BusMat B} (hH : H.IsHermitian) :
    (HNeg f H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, HNeg]
  have hHij : star (H j i) = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  by_cases h : f i = -1 ∧ f j = -1
  · simp [h, hHij]
  · have h' : ¬ (f j = -1 ∧ f i = -1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

omit [DecidableEq B] [Nonempty B] in
private theorem trace_herm_sq_ne_zero {M : BusMat B} (hM : M.IsHermitian) (hne : M ≠ 0) :
    (M * M).trace ≠ 0 := by
  intro h0
  have hRe : (Mᴴ * M).trace.re = 0 := by rw [hM.eq, h0]; rfl
  have hSum : ∑ i : Label B, ∑ j : Label B, Complex.normSq (M j i) = 0 := by
    have hEq : (Mᴴ * M).trace.re = ∑ i : Label B, ∑ j : Label B, Complex.normSq (M j i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hc := Complex.mul_conj (M j i)
      rw [mul_comm] at hc
      simpa [Complex.star_def] using congrArg Complex.re hc
    rwa [← hEq]
  apply hne
  ext j i
  have h1 : ∑ k : Label B, Complex.normSq (M k i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg _))).mp hSum i (Finset.mem_univ i)
  have h2 : Complex.normSq (M j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Complex.normSq_nonneg _)).mp h1 j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- Explicit two-sign kernel probe `X_0 = Tr(HNeg^2) • HPos - Tr(HPos^2) • HNeg` ALWAYS lies in
`InQuantumShadowKernel ctx.ω.matrix ctx.T` (for arbitrary `K`, scalar OR non-scalar!). -/
def twoSignProbe (f : Label B → ℂ) (H : BusMat B) : BusMat B :=
  ((HNeg f H * HNeg f H).trace) • HPos f H - ((HPos f H * HPos f H).trace) • HNeg f H

theorem twoSignProbe_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (twoSignProbe f H) := by
  have hHsplit := HPos_add_HNeg' ctx H hKern K f hf hK hComm hSq hCompare
  rw [hKern]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [twoSignProbe, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, HPos, HNeg, hd i,
      ite_self, mul_zero, sub_self]
  · have hMul : H * twoSignProbe f H =
        ((HNeg f H * HNeg f H).trace) • (HPos f H * HPos f H) -
        ((HPos f H * HPos f H).trace) • (HNeg f H * HNeg f H) := by
      conv_lhs => arg 1; rw [hHsplit]
      dsimp only [twoSignProbe]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_smul, HPos_mul_HNeg_zero, HNeg_mul_HPos_zero]
      simp [sub_eq_add_neg]
    rw [hMul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring

/-! ## Section 2: Theorem 1 — UNCONDITIONAL Direct `False` for Scalar `K` + Two-Sign-Active `H` -/

/-- **THEOREM 1 (UNCONDITIONAL DIRECT `False` — ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hNoCross`,
ZERO CLOCK PREMISE!):**
On ANY strict B2 `QuantumContext B` (arbitrary finite nonempty `B`, arbitrary word length)
satisfying the exact reached comparison with scalar `K` on `supp(ω)` (`K * ω = ± ω`),
two-sign-active `H` (`HPos f H ≠ 0 ∧ HNeg f H ≠ 0`) is IMPOSSIBLE (`False`)! -/
theorem ctx_false_of_scalarK_twoSign_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (hPosNe : HPos f H ≠ 0) (hNegNe : HNeg f H ≠ 0) :
    False := by
  have hHsplit := HPos_add_HNeg' ctx H hKern K f hf hK hComm hSq hCompare
  have hAlphaNe : (HNeg f H * HNeg f H).trace ≠ 0 := trace_herm_sq_ne_zero (HNeg_herm hH) hNegNe
  have hBetaNe : (HPos f H * HPos f H).trace ≠ 0 := trace_herm_sq_ne_zero (HPos_herm hH) hPosNe
  have hX0Kern := twoSignProbe_mem_kernel ctx H hd hKern K f hf hK hComm hSq hCompare
  have hPopZero : ∀ r : Label B, (compressedEffect ctx.ω.matrix ctx.T r * H).trace = 0 := by
    intro r
    have hX0r := hX0Kern.1 r
    have hLin : (compressedEffect ctx.ω.matrix ctx.T r * twoSignProbe f H).trace =
        ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix ctx.T r * HPos f H).trace -
        ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix ctx.T r * HNeg f H).trace := by
      dsimp only [twoSignProbe]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [hLin] at hX0r
    have hOneZero :
        (compressedEffect ctx.ω.matrix ctx.T r * HPos f H).trace = 0 ∨
        (compressedEffect ctx.ω.matrix ctx.T r * HNeg f H).trace = 0 := by
      have hMis := fun i => matterBlock_mul_omega_eq_zero_of_scalarK_mismatch ctx K f
        hK hComm hSq hCompare r i
      have hTraceKill : ∀ (σ : ℂ) (M : BusMat B),
          (∀ a b, M a b ≠ 0 → f a = σ ∧ f b = σ) →
          (∀ i, f i = σ → matterBlock ctx.T r i * ctx.ω.matrix = 0) →
          (compressedEffect ctx.ω.matrix ctx.T r * M).trace = 0 := by
        intro σ M hSupp hKill
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hM : M b a = 0
        · simp [hM]
        · have hb := (hSupp b a hM).1
          have hD0 := compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx r a b
            (Or.inl (hKill b hb))
          simp [hD0]
      rcases hScalarK with hK1 | hKm1 <;> rcases qubit_eq_zero_or_one r.1 with hr0 | hr1
      · right
        exact hTraceKill (-1) (HNeg f H)
          (fun a b hab => by by_contra h; simp [HNeg, h] at hab)
          (fun i hi => (hMis i).1 hK1 (Or.inr ⟨hr0, hi⟩))
      · left
        exact hTraceKill 1 (HPos f H)
          (fun a b hab => by by_contra h; simp [HPos, h] at hab)
          (fun i hi => (hMis i).1 hK1 (Or.inl ⟨hr1, hi⟩))
      · left
        exact hTraceKill 1 (HPos f H)
          (fun a b hab => by by_contra h; simp [HPos, h] at hab)
          (fun i hi => (hMis i).2 hKm1 (Or.inl ⟨hr0, hi⟩))
      · right
        exact hTraceKill (-1) (HNeg f H)
          (fun a b hab => by by_contra h; simp [HNeg, h] at hab)
          (fun i hi => (hMis i).2 hKm1 (Or.inr ⟨hr1, hi⟩))
    have hBothZero :
        (compressedEffect ctx.ω.matrix ctx.T r * HPos f H).trace = 0 ∧
        (compressedEffect ctx.ω.matrix ctx.T r * HNeg f H).trace = 0 := by
      rcases hOneZero with hp0 | hm0
      · rw [hp0, mul_zero, zero_sub, neg_eq_zero] at hX0r
        exact ⟨hp0, (mul_eq_zero.mp hX0r).resolve_left hBetaNe⟩
      · rw [hm0, mul_zero, sub_zero] at hX0r
        exact ⟨(mul_eq_zero.mp hX0r).resolve_left hAlphaNe, hm0⟩
    rw [hHsplit, Matrix.mul_add, Matrix.trace_add, hBothZero.1, hBothZero.2, add_zero]
  have hHKern : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
    refine ⟨hPopZero, fun c => ?_⟩
    rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun b _ => hd (c, b)
  have hTr0 : (H * H).trace = 0 := ((hKern H).mp hHKern).2
  exact trace_herm_sq_ne_zero hH hne hTr0

/-- **COROLLARY (`scalarK_forces_oneSign_H`):**
On EVERY strict B2 context with scalar `K` on `supp(ω)`, `H` is forced to be supported on a
SINGLE `f`-sign sector (`HPos f H = 0 ∨ HNeg f H = 0`)! -/
theorem scalarK_forces_oneSign_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    HPos f H = 0 ∨ HNeg f H = 0 := by
  by_contra hNot
  push_neg at hNot
  exact ctx_false_of_scalarK_twoSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare
    hScalarK hNot.1 hNot.2

/-- **STANDALONE MODEL-LEVEL LITERAL `11 / 1000` EXCLUSION — SCALAR `K` + TWO-SIGN-ACTIVE `H`
(ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hNoCross`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_scalarK_twoSign_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (K : Matter) (f : Qubit × Fin rest → ℂ),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) →
        (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
          HPos f H ≠ 0 ∧ HNeg f H ≠ 0) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hScalarK, hPosNe, hNegNe⟩ :=
    hChart rest hrest e hOrder ctx K f hω hT hf hOpp hK hComm hSq hCompare
  have hFalse : False :=
    ctx_false_of_scalarK_twoSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare
      hScalarK hPosNe hNegNe
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 3: Theorem 2 — UNCONDITIONAL Direct `False` for Scalar `K` Without Same-Sign Cross-Order Coarrival -/

/-- Diagonal projector onto `Order q ∩ {i | f i = σ}`. -/
def activeSignOrderProj (f : Label B → ℂ) (σ : ℂ) (q : Qubit) : BusMat B :=
  Matrix.diagonal (fun i : Label B => if i.1 = q ∧ f i = σ then (1 : ℂ) else 0)

/-- Bijection between `B` and `{i : Label B // f i = σ}` under `hf` and `hOpp`. -/
private def activeSignEquiv (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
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

/-- **THEOREM 2A (ACTIVE-SIGN ORDER-SPLIT IN SPAN ⇒ UNCONDITIONAL `False`):**
Under scalar `K` (`K * ω = ± ω`), active sign `σ ∈ {1, -1}` carrying `H`, and matched output order
`q_match` (where `r.1 ≠ q_match` annihilates `S_σ`), if `activeSignOrderProj f σ 0` lies in
`Submodule.span ℂ (Set.range fun b : B => compressedEffect ctx.ω.matrix ctx.T (q_match, b))`,
then `False` by exact `|B| + 1 > |B|` rank-nullity contradiction! -/
theorem ctx_false_of_scalarK_activeSign_orderSplit_in_span (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hHsupp : ∀ i j : Label B, H i j ≠ 0 → f i = σ ∧ f j = σ)
    (q_match : Qubit)
    (hMisKill : ∀ r i : Label B, r.1 ≠ q_match → f i = σ →
      matterBlock ctx.T r i * ctx.ω.matrix = 0)
    (hInSpan : activeSignOrderProj f σ 0 ∈
      Submodule.span ℂ (Set.range fun b : B =>
        compressedEffect ctx.ω.matrix ctx.T (q_match, b))) :
    False := by
  let S := {i : Label B // f i = σ}
  -- Linear map sending `(d : S → ℂ, c : ℂ)` to `X(d, c) := diag_S(d) + c • H`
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
  -- Observation map `L : (S → ℂ) × ℂ → (B → ℂ)` reading the `|B|` matched population effects
  let L : (S → ℂ) × ℂ →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun p b =>
        (compressedEffect ctx.ω.matrix ctx.T (q_match, b) * mkX p).trace
      map_add' := fun p q => by
        ext b
        simp only [Pi.add_apply, map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun a p => by
        ext b
        simp only [Pi.smul_apply, smul_eq_mul, map_smul, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply] }
  have hCardS : Fintype.card S = Fintype.card B :=
    (Fintype.card_congr (activeSignEquiv f hf hOpp σ hσ)).symm
  have hLt : Module.finrank ℂ (B → ℂ) < Module.finrank ℂ ((S → ℂ) × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Module.finrank_self]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hCardS]
    omega
  have hNotInj : ¬ Function.Injective L := fun hInj =>
    not_le_of_gt hLt (LinearMap.finrank_le_finrank_of_injective hInj)
  have hKerNeBot : LinearMap.ker L ≠ ⊥ := by
    intro hBot
    exact hNotInj (LinearMap.ker_eq_bot.mp hBot)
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
      · exfalso; apply hXij
        simp [X, mkX, h, hHii]
    · have hHne : H i j ≠ 0 := by
        intro h0; apply hXij
        simp [X, mkX, hij, h0]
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
        have hD0 := compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx r a b
          (Or.inl (hMisKill r b hr hfb))
        simp [hD0]
  -- Every matrix in `span {D_{(q_match, b)}}` has zero trace against `X`!
  have hSpanZero : ∀ M ∈ Submodule.span ℂ (Set.range fun b : B =>
      compressedEffect ctx.ω.matrix ctx.T (q_match, b)), (M * X).trace = 0 := by
    intro M hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨b, rfl⟩; exact hpZero b
    · simp
    · intro x y _ _ hx hy; rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro a x _ hx; rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
  have hP0Zero : (orderProj (B := B) 0 * X).trace = 0 := by
    have hEq : (orderProj (B := B) 0 * X).trace = (activeSignOrderProj f σ 0 * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, activeSignOrderProj,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab
        by_cases hXaa : X a a = 0
        · simp [hXaa]
        · have hfa := (hXsupp a a hXaa).1
          simp [hfa]
      · simp [hab]
    rw [hEq]
    exact hSpanZero _ hInSpan
  have hTrXZero : X.trace = 0 := by
    have hSum1 := sum_compressedEffect_univ_eq_one ctx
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
  have ⟨hXdiag, hHXtr⟩ := (hKern X).mp hXKern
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
  have hp2Zero : p.2 = 0 := (mul_eq_zero.mp hHXtr).resolve_right (trace_herm_sq_ne_zero hH hne)
  apply hpNe
  exact Prod.ext hp1Zero hp2Zero

/-- **THEOREM 2B (SCALAR `K` + NO SAME-SIGN CROSS-ORDER COARRIVAL ⇒ UNCONDITIONAL `False`!):**
On ANY strict B2 context with scalar `K` (`K * ω = ± ω`), if NO output row `r` has BOTH an
`Order 0` diagonal entry nonzero AND an `Order 1` diagonal entry nonzero inside the SAME
`f`-sign sector (`∃ r i j, i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧ D_r i i ≠ 0 ∧ D_r j j ≠ 0`),
then `False`! -/
theorem ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (hNoCoarr : ¬ ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    False := by
  have hHsplit := HPos_add_HNeg' ctx H hKern K f hf hK hComm hSq hCompare
  have hOneSign := scalarK_forces_oneSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare hScalarK
  -- Extract active sign `σ ∈ {1, -1}` carrying `H`
  have ⟨σ, hσ, hHsupp⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∀ i j : Label B, H i j ≠ 0 → f i = σ ∧ f j = σ) := by
    rcases hOneSign with hPos0 | hNeg0
    · refine ⟨-1, Or.inr rfl, fun i j hHij => ?_⟩
      rw [hHsplit, hPos0, zero_add] at hHij
      by_contra h; simp [HNeg, h] at hHij
    · refine ⟨1, Or.inl rfl, fun i j hHij => ?_⟩
      rw [hHsplit, hNeg0, add_zero] at hHij
      by_contra h; simp [HPos, h] at hHij
  -- Extract matched output order `q_match : Qubit` and exact mismatch annihilation on BOTH sides
  have ⟨q_match, hMisKill, hMatchKillOther⟩ : ∃ q_match : Qubit,
      (∀ r i : Label B, r.1 ≠ q_match → f i = σ → matterBlock ctx.T r i * ctx.ω.matrix = 0) ∧
      (∀ r i : Label B, r.1 = q_match → f i ≠ σ → matterBlock ctx.T r i * ctx.ω.matrix = 0) := by
    have hMis := fun r i => matterBlock_mul_omega_eq_zero_of_scalarK_mismatch ctx K f
      hK hComm hSq hCompare r i
    rcases hScalarK with hK1 | hKm1 <;> rcases hσ with rfl | rfl
    · refine ⟨0, fun r i hr hi => ?_, fun r i hr hi => ?_⟩
      · have hr1 : r.1 = 1 := (qubit_eq_zero_or_one r.1).resolve_left hr
        exact (hMis r i).1 hK1 (Or.inl ⟨hr1, hi⟩)
      · have hfm : f i = -1 := (hf i).resolve_left hi
        exact (hMis r i).1 hK1 (Or.inr ⟨hr, hfm⟩)
    · refine ⟨1, fun r i hr hi => ?_, fun r i hr hi => ?_⟩
      · have hr0 : r.1 = 0 := (qubit_eq_zero_or_one r.1).resolve_right hr
        exact (hMis r i).1 hK1 (Or.inr ⟨hr0, hi⟩)
      · have hfp : f i = 1 := (hf i).resolve_right hi
        exact (hMis r i).1 hK1 (Or.inl ⟨hr, hfp⟩)
    · refine ⟨1, fun r i hr hi => ?_, fun r i hr hi => ?_⟩
      · have hr0 : r.1 = 0 := (qubit_eq_zero_or_one r.1).resolve_right hr
        exact (hMis r i).2 hKm1 (Or.inl ⟨hr0, hi⟩)
      · have hfm : f i = -1 := (hf i).resolve_left hi
        exact (hMis r i).2 hKm1 (Or.inr ⟨hr, hfm⟩)
    · refine ⟨0, fun r i hr hi => ?_, fun r i hr hi => ?_⟩
      · have hr1 : r.1 = 1 := (qubit_eq_zero_or_one r.1).resolve_left hr
        exact (hMis r i).2 hKm1 (Or.inr ⟨hr1, hi⟩)
      · have hfp : f i = 1 := (hf i).resolve_right hi
        exact (hMis r i).2 hKm1 (Or.inl ⟨hr, hfp⟩)
  -- Partition matched bus labels `b : B` into `R0 := {b | ∃ i, i.1 = 0 ∧ f i = σ ∧ D_{(q_match, b)} i i ≠ 0}`
  let R0 : Finset B := Finset.univ.filter fun b =>
    ∃ i : Label B, i.1 = 0 ∧ f i = σ ∧ compressedEffect ctx.ω.matrix ctx.T (q_match, b) i i ≠ 0
  have hProjEq : activeSignOrderProj f σ 0 =
      ∑ b ∈ R0, compressedEffect ctx.ω.matrix ctx.T (q_match, b) := by
    have hSumAll := sum_compressedEffect_univ_eq_one ctx
    ext a b'
    simp only [activeSignOrderProj, Matrix.diagonal_apply, Matrix.sum_apply]
    -- Show every term `b ∈ R0` vanishes unless `a.1 = 0 ∧ b'.1 = 0 ∧ f a = σ ∧ f b' = σ`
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
    · -- On `a.1 = 0 ∧ f a = σ`, EVERY `r` NOT in `{(q_match, b) | b ∈ R0}` has `D_r a b' = 0`!
      have hRestZero : ∀ r : Label B, (r.1 ≠ q_match ∨ r.2 ∉ R0) →
          compressedEffect ctx.ω.matrix ctx.T r a b' = 0 := by
        intro r hr
        apply compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx r a b'
        right
        rcases hr with hrq | hrb
        · exact hMisKill r a hrq hGood.2
        · by_cases hq : r.1 = q_match
          · have hrEq : r = (q_match, r.2) := Prod.ext hq rfl
            rw [hrEq]
            have hDa0 : compressedEffect ctx.ω.matrix ctx.T (q_match, r.2) a a = 0 := by
              by_contra hAne
              exact hrb (Finset.mem_filter.mpr ⟨Finset.mem_univ r.2, ⟨a, hGood.1, hGood.2, hAne⟩⟩)
            exact matterBlock_mul_omega_eq_zero_of_compressedEffect_diag_eq_zero ctx (q_match, r.2) a hDa0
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
    · -- When `¬ (a.1 = 0 ∧ f a = σ)`, LHS = 0 and every `b ∈ R0` kills `a`!
      have hL : (if a = b' then if a.1 = 0 ∧ f a = σ then (1 : ℂ) else 0 else 0) = 0 := by
        simp [hGood]
      rw [hL]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      apply compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx (q_match, b) a b'
      right
      have hOr : a.1 ≠ 0 ∨ f a ≠ σ := by
        by_contra hN; push_neg at hN; exact hGood hN
      exact hR0_vanish b hb a hOr
  have hInSpan : activeSignOrderProj f σ 0 ∈
      Submodule.span ℂ (Set.range fun b : B =>
        compressedEffect ctx.ω.matrix ctx.T (q_match, b)) := by
    rw [hProjEq]
    exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨b, rfl⟩
  exact ctx_false_of_scalarK_activeSign_orderSplit_in_span ctx H hH hd hne hKern f hf hOpp
    σ hσ hHsupp q_match hMisKill hInSpan

/-- **POSITIVE CONTRAPOSITIVE (`ctx_exists_sameSign_crossOrder_coarrival_of_scalarK`):**
On EVERY admitted strict B2 context with scalar `K` (`K * ω = ± ω`), there MUST exist an output
row `r` and cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1, f i = f j`) with BOTH
`D_r i i ≠ 0 ∧ D_r j j ≠ 0` (and hence `matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
matterBlock ctx.T r j * ctx.ω.matrix ≠ 0`)! -/
theorem ctx_exists_sameSign_crossOrder_coarrival_of_scalarK (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0 ∧
      matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
      matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 := by
  by_contra hNo
  apply ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival ctx H hH hd hne hKern K f hf hOpp
    hK hComm hSq hCompare hScalarK
  rintro ⟨r, i, j, hi0, hj1, hfij, hDi, hDj⟩
  have hTi : matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 := fun h0 =>
    hDi (compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx r i i (Or.inl h0))
  have hTj : matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 := fun h0 =>
    hDj (compressedEffect_apply_eq_zero_of_matterBlock_mul_omega_eq_zero ctx r j j (Or.inl h0))
  exact hNo ⟨r, i, j, hi0, hj1, hfij, hDi, hDj, hTi, hTj⟩

/-- **STANDALONE MODEL-LEVEL LITERAL `11 / 1000` EXCLUSION — SCALAR `K` + NO SAME-SIGN
CROSS-ORDER COARRIVAL (ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hNoCross`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_scalarK_no_sameSign_coarrival
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (K : Matter) (f : Qubit × Fin rest → ℂ),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) →
        (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
          ¬ ∃ (r i j : Label (Fin rest)),
            i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
            compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
            compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hScalarK, hNoCoarr⟩ :=
    hChart rest hrest e hOrder ctx K f hω hT hf hOpp hK hComm hSq hCompare
  have hFalse : False :=
    ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival ctx H hH hd hne hKern K f hf hOpp
      hK hComm hSq hCompare hScalarK hNoCoarr
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 4: Non-Scalar `K` Two-Sign-Active `H` Exact `X_0` Matter & Contrast Obstructions -/

/-- **EXACT `X_0` MATTER BALANCE LAW (ARBITRARY `K`, SCALAR OR NON-SCALAR):**
On ANY strict B2 context, `twoSignProbe f H ∈ Ker_T` forces
`Tr(HNeg^2) • Φ_T(HPos) = Tr(HPos^2) • Φ_T(HNeg)` at `W = ctx.T`! -/
theorem twoSign_sector_matter_balance (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) =
      ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H) := by
  have hX0 := twoSignProbe_mem_kernel ctx H hd hKern K f hf hK hComm hSq hCompare
  have hPhi0 : terminalMatter ctx (twoSignProbe f H) = 0 := (ctx.hAnn ctx.T ctx.hT_mem _ hX0).1
  have hLin : terminalMatter ctx (twoSignProbe f H) =
      ((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) -
      ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H) := by
    have hKron : ctx.ω.matrix ⊗ₖ twoSignProbe f H =
        ((HNeg f H * HNeg f H).trace) • (ctx.ω.matrix ⊗ₖ HPos f H) -
        ((HPos f H * HPos f H).trace) • (ctx.ω.matrix ⊗ₖ HNeg f H) := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [twoSignProbe, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    ext p q
    simp only [terminalMatter, partialTraceRight, hKron, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hLin] at hPhi0
  exact sub_eq_zero.mp hPhi0

/-- **THEOREM 3A (NON-SCALAR `K` TWO-SIGN `X_0` MATTER VIOLATION ⇒ UNCONDITIONAL `False`):**
Directly discharges Phase 0A Suite 2's sharpness control `T_2s_ns` (`K = Z_A ⊗ I_B`) at `W = T`
with ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hNoCross`, ZERO clock premise! -/
theorem ctx_false_of_twoSign_H_X0_matter_ne_zero (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hNe : ((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) ≠
      ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H)) :
    False :=
  hNe (twoSign_sector_matter_balance ctx H hd hKern K f hf hK hComm hSq hCompare)

/-- **THEOREM 3B (NON-SCALAR `K` TWO-SIGN `X_0` ORDER-RESOLVED CONTRAST NON-COMMUTATION ⇒ `False`):**
`orderResolvedReadout ctx ctx.T (twoSignProbe f H) 0` ALWAYS lies in `fullContrastSpan ctx`, so
if it fails to commute with ANY `signedClockPowPos ctx s` or `signedClockPowNeg ctx s`, `False`! -/
theorem ctx_false_of_twoSign_H_X0_F0_noncomm (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℕ)
    (hNC : ¬ Commute (signedClockPowPos ctx s) (orderResolvedReadout ctx ctx.T (twoSignProbe f H) 0) ∨
           ¬ Commute (signedClockPowNeg ctx s) (orderResolvedReadout ctx ctx.T (twoSignProbe f H) 0)) :
    False := by
  have hX0 := twoSignProbe_mem_kernel ctx H hd hKern K f hf hK hComm hSq hCompare
  have hMem : orderResolvedReadout ctx ctx.T (twoSignProbe f H) 0 ∈ fullContrastSpan ctx :=
    Submodule.subset_span ⟨ctx.T, ctx.hT_mem, twoSignProbe f H, hX0, rfl⟩
  exact ctx_strict_false_of_fullContrast_noncomm_signedPow ctx _ hMem s hNC

/-- **STANDALONE MODEL-LEVEL LITERAL `11 / 1000` EXCLUSION — TWO-SIGN `X_0` MATTER IMBALANCE
(ARBITRARY/NON-SCALAR `K`, ZERO `hDiagNN`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_twoSign_H_X0_matter_ne_zero
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (K : Matter) (f : Qubit × Fin rest → ℂ),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) →
        (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        ∃ (H : BusMat (Fin rest)),
          (∀ i, H i i = 0) ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          ((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) ≠
            ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H)) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hd, hKern, hNe⟩ :=
    hChart rest hrest e hOrder ctx K f hω hT hf hOpp hK hComm hSq hCompare
  have hFalse : False :=
    ctx_false_of_twoSign_H_X0_matter_ne_zero ctx H hd hKern K f hf hK hComm hSq hCompare hNe
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 5: Tightened Master Consumer Bridge (`11 / 1000`) -/

/-- **ROUND-3 TIGHTENED MASTER BRIDGE (`phaseDetF_nonneg_of_twosign_close`):**
Strictly shrinks Module #189's callback by:
1. Completely REMOVING `hVanishT` AND `hDiagNN` from the entire scalar-`K` two-sign-active `H` arm
   (now unconditional direct `False` via Theorem 1!),
2. Adding the unconditional scalar-`K` no-same-sign-cross-order-coarrival direct `False` arm
   (Theorem 2B, ZERO `hDiagNN`, ZERO `hVanishT`!),
3. Adding the non-scalar-`K` two-sign-active `H` `X_0` matter-imbalance arm (Theorem 3A, ZERO
   `hDiagNN`, ZERO `hVanishT`!),
and delegating the remaining narrowed residual directly into frozen Module #189. -/
theorem phaseDetF_nonneg_of_twosign_close (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : Density (Label B))
    (hExit :
      (3 ≤ Fintype.card B ∧ (∃ b₀ : B, f (0, b₀) = 1) ∧ (∃ b₁ : B, f (0, b₁) = -1)) →
      -- New Round-3 UNCONDITIONAL Direct-False Exits (ZERO hDiagNN, ZERO hVanishT, ZERO clock premise!):
      ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
      ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        ¬ ∃ (r i j : Label B),
          i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
          compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
          compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) ∨
      (((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) ≠
        ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H)) ∨
      -- Inherited Module #189 Contrast & W*D^s Exits (with redundant hVanishT+hDiagNN two-sign arm DROPPED!):
      (∃ F ∈ fullContrastSpan ctx, ∃ s : ℕ,
        ¬ Commute (signedClockPowPos ctx s) F ∨ ¬ Commute (signedClockPowNeg ctx s) F) ∨
      (ClocksNonResonant ctx ∧ 2 ≤ Module.finrank ℂ (corrContrastSpan ctx)) ∨
      (ClocksNonResonant ctx ∧ 4 ≤ Module.finrank ℂ (fullContrastSpan ctx)) ∨
      (ClocksNonResonant ctx ∧
        (∃ s : ℕ,
          (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
            (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
              (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
          (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
            ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
              ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
          (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
            (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
              (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
          (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
            ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
              ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) ∧
        ∃ C ∈ corrContrastSpan ctx, C ≠ 0) ∨
      (∃ W ∈ ctx.G, ∃ i j : Label B, i.1 ≠ j.1 ∧ ∃ s : ℕ,
        let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
        let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
        let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
        (∃ r : Label B, (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
        (∑ r : Label B, matterBlock W r i * Mp * (matterBlock W r j)ᴴ ≠ 0) ∨
        (∃ r : Label B, (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
        (∑ r : Label B, matterBlock W r i * Mm * (matterBlock W r j)ᴴ ≠ 0)) ∨
      -- Inherited Module #183 One-Site Contrast Exits & Actual-Density Margin:
      (∀ b₁ b₂ : Qubit, tracelessQ (siteASlice ctx.ω.matrix b₁ b₂) ∈ siteAContrastSpan ctx) ∨
      (∀ a₁ a₂ : Qubit, tracelessQ (siteBSlice ctx.ω.matrix a₁ a₂) ∈ siteBContrastSpan ctx) ∨
      2 ≤ Module.finrank ℂ (siteAContrastSpan ctx) ∨
      2 ≤ Module.finrank ℂ (siteBContrastSpan ctx) ∨
      (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteACommutant ctx.ω.matrix) ∨
      (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteBCommutant ctx.ω.matrix) ∨
      (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧
        ∃ s : ℕ, ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
                 ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) ∨
      (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧
        ∃ s : ℕ, ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
                 ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) ∨
      (∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
        0 ≤ (∑ i : Label B, (ρ.matrix i i).re * diagQuadCoeff ctx i v) +
          (phaseCoord H ρ.matrix).re * phaseQuadCoeff ctx H v)) :
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  have hSplit := card_ge_three_and_both_signs_of_strict_H_nocross ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare
  rcases hExit hSplit with
    ⟨hScK, hHp, hHm⟩ | ⟨hScK, hNoCoarr⟩ | hMatNe |
    hFNC | hNR2 | hNR4 | hNRCorr | hWD | hMod183
  · exact (ctx_false_of_scalarK_twoSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare
      hScK hHp hHm).elim
  · exact (ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival ctx H hH hd hne hKern
      K f hf hOpp hK hComm hSq hCompare hScK hNoCoarr).elim
  · exact (ctx_false_of_twoSign_H_X0_matter_ne_zero ctx H hd hKern K f hf hK hComm hSq hCompare
      hMatNe).elim
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => Or.inl hFNC)
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => Or.inr (Or.inl hNR2))
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => Or.inr (Or.inr (Or.inl hNR4)))
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => Or.inr (Or.inr (Or.inr (Or.inl hNRCorr))))
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hWD)))))
  · exact phaseDetF_nonneg_of_vanishing_contrast_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hMod183))))))

/-- **ROUND-3 HEADLINE SAME-LAYOUT CONSUMER EXPORT (`iggi_nocross_twosign_close`):**
Extracts the SAME layout `(rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters)`
and exact reached comparison `(K, f)` on that layout, returning
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` at literal `11 / 1000`
via frozen Module #147 (`ctx_not_gie_of_phaseDetF_nonneg`)! -/
theorem iggi_nocross_twosign_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∀ (K : Matter) (f : Qubit × Fin rest → ℂ),
          (∀ i, f i = 1 ∨ f i = -1) →
          (∀ b, f (0, b) = -f (1, b)) →
          K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
          reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
          ∃ (H : BusMat (Fin rest)),
            H.IsHermitian ∧
            (∀ i, H i i = 0) ∧ H ≠ 0 ∧
            (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
              (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
            (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
            ((3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
              ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
                HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
              ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
                ¬ ∃ (r i j : Label (Fin rest)),
                  i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
                  compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
                  compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) ∨
              (((HNeg f H * HNeg f H).trace) • terminalMatter ctx (HPos f H) ≠
                ((HPos f H * HPos f H).trace) • terminalMatter ctx (HNeg f H)) ∨
              (∃ F ∈ fullContrastSpan ctx, ∃ s : ℕ,
                ¬ Commute (signedClockPowPos ctx s) F ∨ ¬ Commute (signedClockPowNeg ctx s) F) ∨
              (ClocksNonResonant ctx ∧ 2 ≤ Module.finrank ℂ (corrContrastSpan ctx)) ∨
              (ClocksNonResonant ctx ∧ 4 ≤ Module.finrank ℂ (fullContrastSpan ctx)) ∨
              (ClocksNonResonant ctx ∧
                (∃ s : ℕ,
                  (¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∧
                    (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0 ∨
                      (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ) ∧
                    ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0 ∨
                      ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∧
                    (((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s).trace ≠ 0 ∨
                      (((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s).trace ≠ 0))) ∨
                  (¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ) ∧
                    ((ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ).trace ≠ 0 ∨
                      ((ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ).trace ≠ 0)))) ∧
                ∃ C ∈ corrContrastSpan ctx, C ≠ 0) ∨
              (∃ W ∈ ctx.G, ∃ i j : Label (Fin rest), i.1 ≠ j.1 ∧ ∃ s : ℕ,
                let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
                let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
                let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
                (∃ r : Label (Fin rest), (matterBlock W r i * Mp * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
                (∑ r : Label (Fin rest), matterBlock W r i * Mp * (matterBlock W r j)ᴴ ≠ 0) ∨
                (∃ r : Label (Fin rest), (matterBlock W r i * Mm * (matterBlock W r j)ᴴ).trace ≠ 0) ∨
                (∑ r : Label (Fin rest), matterBlock W r i * Mm * (matterBlock W r j)ᴴ ≠ 0)) ∨
              (∀ b₁ b₂ : Qubit, tracelessQ (siteASlice ctx.ω.matrix b₁ b₂) ∈ siteAContrastSpan ctx) ∨
              (∀ a₁ a₂ : Qubit, tracelessQ (siteBSlice ctx.ω.matrix a₁ a₂) ∈ siteBContrastSpan ctx) ∨
              2 ≤ Module.finrank ℂ (siteAContrastSpan ctx) ∨
              2 ≤ Module.finrank ℂ (siteBContrastSpan ctx) ∨
              (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteACommutant ctx.ω.matrix) ∨
              (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧ Z ∈ siteBCommutant ctx.ω.matrix) ∨
              (∃ Z ∈ siteAContrastSpan ctx, Z ≠ 0 ∧
                ∃ s : ℕ, ¬ Commute (relativeClockA ctx) ((ctx.LA 1 ^ s)ᴴ * ctx.LA 0 ^ s) ∨
                         ¬ Commute (relativeClockA ctx) (ctx.LA 1 ^ s * (ctx.LA 0 ^ s)ᴴ)) ∨
              (∃ Z ∈ siteBContrastSpan ctx, Z ≠ 0 ∧
                ∃ s : ℕ, ¬ Commute (relativeClockB ctx) ((ctx.LB 1 ^ s)ᴴ * ctx.LB 0 ^ s) ∨
                         ¬ Commute (relativeClockB ctx) (ctx.LB 1 ^ s * (ctx.LB 0 ^ s)ᴴ)) ∨
              (∀ v : Path → ℂ, star v ⬝ᵥ v = 1 →
                0 ≤ (∑ i : Label (Fin rest),
                    ((m.point.mediator.reindex e).matrix i i).re * diagQuadCoeff ctx i v) +
                  (phaseCoord H (m.point.mediator.reindex e).matrix).re *
                    phaseQuadCoeff ctx H v))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, _hSing, hPrim, hWmap, hTmap, _hWMem, _hTMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hNoCross, hExit⟩ :=
    hBranch rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
      hω hPrim hWmap hTmap hCirc hTempCirc hT K f hf hOpp hK hComm hSq hCompare
  have hF := phaseDetF_nonneg_of_twosign_close ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
    (fun hSplit => hExit ⟨by simpa [Fintype.card_fin] using hSplit.1, hSplit.2⟩)
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose
