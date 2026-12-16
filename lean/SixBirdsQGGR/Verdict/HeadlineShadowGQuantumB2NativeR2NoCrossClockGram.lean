import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMyDom

/-!
# Clock-Orbit Commutant Obstructions, Reached-Comparison Output Support, and
Mixed-Gram Cauchy–Schwarz Margin Return for Non-Factored No-Cross `IG`/`GI`
(`ROUTE-B2-R2-IGGI-NOCROSS-CLOCK-ORBIT-SIGNED-GRAM`)

This module mechanizes the arbitrary-finite-bus (`{B : Type}`) uniform theorems for the
remaining non-factored `ctx.T` branch of `V2.V.ROWS.Q.2.IGGI_NOCROSS` (all output-uniform
factored terminals are already unconditionally refuted in Module #104
`ctx_no_strict_nocross_of_output_uniform_factored_T`):

1. **Exact Two-Qubit Schmidt Decomposition & Mixed-Gram Cauchy–Schwarz Margin Return (§1):**
   - `two_qubit_schmidt_decomp`: For every unit `y : Path → ℂ`, constructs local `2 × 2` unitaries
     `U_A, U_B : QMat` and real Schmidt coefficients `s₀, s₁ ≥ 0` (`s₀² + s₁² = 1`) giving
     `(|y⟩⟨y|)^\Gamma = (U_A ⊗ U_B) (s₀² |00⟩⟨00| + s₁² |11⟩⟨11| + s₀ s₁ (|01⟩⟨10| + |10⟩⟨01|)) (U_A ⊗ U_B)ᴴ`.
   - `terminalAmp` & `quadForm_mediatorMatrix_eq_schmidt_mixedGram`: Proves the exact identity
     `(xᴴ M_y x).re = s₀² ‖b₀₀(x)‖² + s₁² ‖b₁₁(x)‖² + 2 s₀ s₁ Re⟨b₀₁(x), b₁₀(x)⟩`
     with the **same** mediator vector `x` throughout.
   - `shiftedMarginPencilComp_posSemidef_of_mixedGram_bound`: Proves via the `2 × 2` PSD
     criterion that the mixed Gram Cauchy–Schwarz bound
     `‖⟨b₀₁(x), b₁₀(x)⟩‖² ≤ (‖b₀₀(x)‖² + δ ‖x‖²)(‖b₁₁(x)‖² + δ ‖x‖²)`
     for every local product frame `(U_A, V_B)` and every component-supported `x` implies
     `(δ • 1 + M_y^+|_c - M_y^-|_c).PosSemidef` for EVERY unit `y`.
   - Wires directly into BOTH Module #104 `quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_gramDom_margin`
     at `δ = 11 / 1000` (`quantum_strict_b2_r2_iggi_nocross_not_gie_of_mixedGram_margin`) AND
     `B2NativeR12ActiveClose.ctx_not_gie_of_weighted_component_ppt_shifts` for weighted component
     shifts `∑_c w_c δ_c ≤ 11 / 1000` (`ctx_not_gie_of_weighted_component_mixedGram_bounds`).
   - `matterBlock_mul_eigenvector_eq_zero_of_sign_mismatch` & `terminalAmp_eq_zero_of_sign_mismatch`:
     Proves from the weighted reached comparison `J(ω ⊗ 1) = (K ω) ⊗ diag f` that each positive
     simultaneous eigenvector `|ψ_α⟩` of `(ω, K)` with `K |ψ_α⟩ = σ_α |ψ_α⟩` has `T_{r, k} |ψ_α⟩ = 0`
     whenever `(-1)^{r.1} ≠ f k * σ_α` (enforcing disjoint physical output orders across opposite
     `K`-signs on every component!).

2. **Exact Signed Clock-Orbit Equations (`Tᴴ D^s`, `D^{s₁} Tᴴ D^{s₂}`, `T²`), `s < 16` Span
   Stabilization, and Relative-Clock Commutant Laws (§2):**
   - `clockOrbitSpan_eq_span_fin16`: Proves by finite-dimensionality (`dim_ℂ M₄(ℂ) = 16`) that the
     first `16` powers `s < 16` span the ENTIRE clock orbit `span_ℂ {C_a^s ω (C_bᴴ)^s | s : ℕ}`.
   - `ctx_Tadj_clockOrbit_span_ann`: Exact matter & population annihilation of `Z ↦ ∑_k T_{r_a, k}ᴴ Z T_{r_b, k}`
     and `Z ↦ tr(T_{r_a, k}ᴴ Z T_{r_b, k})` across the entire `clockOrbitSpan ctx r_a.1 r_b.1` on every
     non-edge `H r_a r_b = 0`.
   - `ctx_Dpow_Tadj_Dpow_order_split_commutant`: **Two-Sided Clock-Orbit Relative-Clock Commutant Law**
     (curing degenerate `L_{A, 0} = Z` / `C_0 = Z ⊗ X` orbits where `Tᴴ D^s` vanishes!):
     For every non-edge `H r_a r_b = 0` and every `s₁, s₂ : ℕ`, the order-0 adjoint pullback
     `A₀(r_a, r_b; s₂) = ∑_{k.1 = 0} T_{r_a, k}ᴴ (C_{r_a.1}^{s₂} ω (C_{r_b.1}ᴴ)^{s₂}) T_{r_b, k}`
     satisfies `A₁ = -A₀`, `C₀^{s₁} A₀ (C₀ᴴ)^{s₁} = C₁^{s₁} A₀ (C₁ᴴ)^{s₁}`, and in particular
     **commutes with the relative clock `R_A ⊗ R_B`**!
   - `ctx_false_of_nonedge_commutator_clockOrbit_scalar`: Uniform arbitrary-`B` generalization of
     Codex's `W T_opp` scalar-commutant obstruction.
   - `ctx_T_sq_nonedge_explicit`: Exact `T²` matter & individual-label population annihilation on
     every non-edge `H r_a r_b = 0`, retaining all intermediate labels `m₁, m₂ : Label B`.

3. **Unified No-Cross Factored + Non-Factored Consumer (§3):**
   - `quantum_strict_b2_r2_iggi_nocross_not_gie_of_nonfactored_clockGram`: Unconditionally closes
     all output-uniform factored `ctx.T` via Module #104 and dispatches all remaining non-factored
     `ctx.T` through Exits NF1 (uniform `11/1000` mixed Gram), NF2 (weighted component mixed Gram),
     or NF3 (`D^{s₁} Tᴴ D^{s₂}` relative-clock commutant / scalar clock-orbit commutant / `T²` nonedge
     contradiction).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossClockGram

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossBlock
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2NoCrossMyDom

open private matterBlock terminalMatter_positive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Exact Two-Qubit Schmidt Decomposition & Mixed-Gram Cauchy–Schwarz Margin Return -/

/-- Canonical `4 × 4` partial-transposed Schmidt core:
`s₀² |00⟩⟨00| + s₁² |11⟩⟨11| + s₀ s₁ (|01⟩⟨10| + |10⟩⟨01|)`. -/
def schmidtPTCore (s₀ s₁ : ℝ) : Matter :=
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then ((s₀ * s₀ : ℝ) : ℂ)
    else if p = (1, 1) ∧ q = (1, 1) then ((s₁ * s₁ : ℝ) : ℂ)
    else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then ((s₀ * s₁ : ℝ) : ℂ)
    else 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_sum_eq_add (f : Qubit → ℂ) :
    (∑ q : Qubit, f q) = f 0 + f 1 := by
  have hU : (Finset.univ : Finset Qubit) = {0, 1} := by decide
  rw [hU, Finset.sum_pair (by decide : (0 : Qubit) ≠ 1)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_sum_real_eq_add (f : Qubit → ℝ) :
    (∑ q : Qubit, f q) = f 0 + f 1 := by
  have hU : (Finset.univ : Finset Qubit) = {0, 1} := by decide
  rw [hU, Finset.sum_pair (by decide : (0 : Qubit) ≠ 1)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Exact Two-Qubit Schmidt Decomposition (`(|y⟩⟨y|)^\Gamma` in Local Product Frame `U_A ⊗ U_B`):**
For every unit vector `y : Path → ℂ`, there exist local `2 × 2` unitaries `U_A, U_B : QMat`
and real Schmidt coefficients `s₀, s₁ ≥ 0` with `s₀² + s₁² = 1` such that
`(|y⟩⟨y|)^\Gamma = (U_A ⊗ₖ U_B) * schmidtPTCore s₀ s₁ * (U_A ⊗ₖ U_B)ᴴ`. -/
theorem two_qubit_schmidt_decomp (y : Path → ℂ)
    (hy : ∑ p : Path, star (y p) * y p = 1) :
    ∃ (U_A U_B : QMat) (s₀ s₁ : ℝ),
      U_Aᴴ * U_A = 1 ∧ U_Bᴴ * U_B = 1 ∧
      0 ≤ s₀ ∧ 0 ≤ s₁ ∧ s₀ ^ 2 + s₁ ^ 2 = 1 ∧
      Classification.partialTranspose (Matrix.vecMulVec y (star y)) =
        (U_A ⊗ₖ U_B) * schmidtPTCore s₀ s₁ * (U_A ⊗ₖ U_B)ᴴ := by
  let Y : QMat := fun a b => y (a, b)
  let G : QMat := Yᴴ * Y
  have hGPos : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  have hGh : G.IsHermitian := hGPos.isHermitian
  let U_B : QMat := hGh.eigenvectorUnitary
  let lam : Qubit → ℝ := hGh.eigenvalues
  have hUB_l : U_Bᴴ * U_B = 1 := Unitary.coe_star_mul_self hGh.eigenvectorUnitary
  have hUB_r : U_B * U_Bᴴ = 1 := Unitary.coe_mul_star_self hGh.eigenvectorUnitary
  have hSpec : G = U_B * Matrix.diagonal (fun q => (lam q : ℂ)) * U_Bᴴ := by
    simpa only [U_B, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hGh.spectral_theorem
  have hDiag : U_Bᴴ * G * U_B = Matrix.diagonal (fun q => (lam q : ℂ)) := by
    calc
      U_Bᴴ * G * U_B
          = (U_Bᴴ * U_B) * Matrix.diagonal (fun q => (lam q : ℂ)) * (U_Bᴴ * U_B) := by
            rw [hSpec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q => (lam q : ℂ)) := by
            rw [hUB_l, Matrix.one_mul, Matrix.mul_one]
  have hLamNN (q : Qubit) : 0 ≤ lam q := hGPos.eigenvalues_nonneg q
  have hGTrace : G.trace = 1 := by
    have h1 : G.trace = ∑ p : Path, star (y p) * y p := by
      simp only [Matrix.trace, Matrix.diag_apply, G, Matrix.mul_apply, Matrix.conjTranspose_apply, Y]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1, hy]
  have hLamSum : lam 0 + lam 1 = 1 := by
    have hTrD : (Matrix.diagonal (fun q => (lam q : ℂ))).trace = 1 := by
      rw [← hDiag, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUB_r,
        Matrix.mul_one, hGTrace]
    have hTrC : ((lam 0 + lam 1 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← qubit_sum_eq_add (fun q => (lam q : ℂ))]
      simpa [Matrix.trace, Matrix.diag_apply] using hTrD
    exact_mod_cast hTrC
  let s : Qubit → ℝ := fun q => Real.sqrt (lam q)
  have hs0NN : 0 ≤ s 0 := Real.sqrt_nonneg _
  have hs1NN : 0 ≤ s 1 := Real.sqrt_nonneg _
  have hsSq (q : Qubit) : s q ^ 2 = lam q := Real.sq_sqrt (hLamNN q)
  have hsSum : s 0 ^ 2 + s 1 ^ 2 = 1 := by rw [hsSq 0, hsSq 1, hLamSum]
  let M : QMat := Y * U_B
  have hMgram : Mᴴ * M = Matrix.diagonal (fun q => (lam q : ℂ)) := by
    calc
      Mᴴ * M = U_Bᴴ * (Yᴴ * Y) * U_B := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q => (lam q : ℂ)) := hDiag
  have hMcol_norm (q : Qubit) : (∑ a : Qubit, star (M a q) * M a q) = (lam q : ℂ) := by
    have h := congrFun (congrFun hMgram q) q
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hMcol_orth : (∑ a : Qubit, star (M a 0) * M a 1) = 0 := by
    have h := congrFun (congrFun hMgram 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, (by decide : (0 : Qubit) ≠ 1)] using h
  -- Construct unitary `U_A : QMat` with `U_A * diag(s) = M`:
  have hExistsUA : ∃ U_A : QMat, U_Aᴴ * U_A = 1 ∧
      ∀ a q : Qubit, M a q = U_A a q * (s q : ℂ) := by
    -- Helper: from a unit vector `u : Qubit → ℂ`, build its orthogonal complement `u⊥`
    have hCompl (u : Qubit → ℂ) (hu : ∑ a : Qubit, star (u a) * u a = 1) :
        let v : Qubit → ℂ := fun a => if a = 0 then -star (u 1) else star (u 0)
        (∑ a : Qubit, star (v a) * v a = 1) ∧ (∑ a : Qubit, star (u a) * v a = 0) := by
      intro v
      constructor
      · rw [qubit_sum_eq_add]
        simp only [v, ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_neg, star_star]
        rw [qubit_sum_eq_add] at hu
        calc
          (-u 1) * (-star (u 1)) + u 0 * star (u 0)
              = star (u 0) * u 0 + star (u 1) * u 1 := by ring
          _ = 1 := hu
      · rw [qubit_sum_eq_add]
        simp only [v, ↓reduceIte, (by decide : (1 : Qubit) ≠ 0)]
        ring
    -- Helper: zero-norm vector is identically zero
    have hZeroOfNorm0 (c : Qubit → ℂ) (hc : ∑ a : Qubit, star (c a) * c a = 0) (a : Qubit) :
        c a = 0 := by
      have hRe : ∑ x : Qubit, Complex.normSq (c x) = 0 := by
        have hEq : (∑ x : Qubit, (Complex.normSq (c x) : ℂ)) = 0 := by
          rw [← hc]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        exact_mod_cast hEq
      have h0 : Complex.normSq (c a) = 0 := by
        have hGe := Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (c x)) (Finset.mem_univ a)
        linarith [Complex.normSq_nonneg (c a)]
      exact Complex.normSq_eq_zero.mp h0
    -- Helper: build unitary from two orthonormal columns `u0, u1`
    have hMakeU (u0 u1 : Qubit → ℂ)
        (h00 : ∑ a : Qubit, star (u0 a) * u0 a = 1)
        (h11 : ∑ a : Qubit, star (u1 a) * u1 a = 1)
        (h01 : ∑ a : Qubit, star (u0 a) * u1 a = 0) :
        let U : QMat := fun a q => if q = 0 then u0 a else u1 a
        Uᴴ * U = 1 := by
      intro U
      ext p q
      fin_cases p <;> fin_cases q
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using h00
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using h01
      · have h10 : ∑ a : Qubit, star (u1 a) * u0 a = 0 := by
          have hs := congrArg star h01
          simp only [star_sum, star_mul', star_star, star_zero] at hs
          simpa only [mul_comm] using hs
        simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using h10
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using h11
    by_cases hs0 : s 0 = 0
    · -- `s 0 = 0`, so `lam 0 = 0`, `lam 1 = 1`, `s 1 = 1`
      have hL0 : lam 0 = 0 := by rw [← hsSq 0, hs0]; ring
      have hL1 : lam 1 = 1 := by linarith
      have hs1 : s 1 = 1 := by simp [s, hL1]
      have hM0 (a : Qubit) : M a 0 = 0 := hZeroOfNorm0 (fun a => M a 0) (by rw [hMcol_norm 0, hL0]; simp) a
      let u1 : Qubit → ℂ := fun a => M a 1
      have hu1 : ∑ a : Qubit, star (u1 a) * u1 a = 1 := by simpa [u1, hL1] using hMcol_norm 1
      obtain ⟨hu0, h10⟩ := hCompl u1 hu1
      let u0 : Qubit → ℂ := fun a => if a = 0 then -star (u1 1) else star (u1 0)
      have h01 : ∑ a : Qubit, star (u0 a) * u1 a = 0 := by
        have hs := congrArg star h10
        simp only [star_sum, star_mul', star_star, star_zero] at hs
        simpa only [mul_comm] using hs
      refine ⟨fun a q => if q = 0 then u0 a else u1 a, hMakeU u0 u1 hu0 hu1 h01, fun a q => ?_⟩
      fin_cases q
      · simp [hM0 a, hs0]
      · simp [u1, hs1]
    · by_cases hs1 : s 1 = 0
      · -- `s 0 ≠ 0`, `s 1 = 0`, so `lam 1 = 0`, `M · 1 = 0`
        have hL1 : lam 1 = 0 := by rw [← hsSq 1, hs1]; ring
        have hM1 (a : Qubit) : M a 1 = 0 := hZeroOfNorm0 (fun a => M a 1) (by rw [hMcol_norm 1, hL1]; simp) a
        let u0 : Qubit → ℂ := fun a => (s 0 : ℂ)⁻¹ * M a 0
        have hu0 : ∑ a : Qubit, star (u0 a) * u0 a = 1 := by
          have hC : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          have h1 : (∑ a : Qubit, star (u0 a) * u0 a) =
              ((s 0 : ℂ)⁻¹ * (s 0 : ℂ)⁻¹) * (∑ a : Qubit, star (M a 0) * M a 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [u0, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
            ring
          rw [h1, hMcol_norm 0, ← hsSq 0]
          push_cast
          field_simp [hC]
        obtain ⟨hu1, h01⟩ := hCompl u0 hu0
        let u1 : Qubit → ℂ := fun a => if a = 0 then -star (u0 1) else star (u0 0)
        refine ⟨fun a q => if q = 0 then u0 a else u1 a, hMakeU u0 u1 hu0 hu1 h01, fun a q => ?_⟩
        fin_cases q
        · have hC : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          change M a 0 = (if (0 : Qubit) = 0 then u0 a else u1 a) * (s 0 : ℂ)
          simp only [↓reduceIte, u0]; field_simp [hC]
        · simp [hM1 a, hs1]
      · -- Both `s 0 ≠ 0` and `s 1 ≠ 0`
        have hC0 : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
        have hC1 : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1
        let u0 : Qubit → ℂ := fun a => (s 0 : ℂ)⁻¹ * M a 0
        let u1 : Qubit → ℂ := fun a => (s 1 : ℂ)⁻¹ * M a 1
        have hu0 : ∑ a : Qubit, star (u0 a) * u0 a = 1 := by
          have h1 : (∑ a : Qubit, star (u0 a) * u0 a) =
              ((s 0 : ℂ)⁻¹ * (s 0 : ℂ)⁻¹) * (∑ a : Qubit, star (M a 0) * M a 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [u0, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]; ring
          rw [h1, hMcol_norm 0, ← hsSq 0]; push_cast; field_simp [hC0]
        have hu1 : ∑ a : Qubit, star (u1 a) * u1 a = 1 := by
          have h1 : (∑ a : Qubit, star (u1 a) * u1 a) =
              ((s 1 : ℂ)⁻¹ * (s 1 : ℂ)⁻¹) * (∑ a : Qubit, star (M a 1) * M a 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [u1, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]; ring
          rw [h1, hMcol_norm 1, ← hsSq 1]; push_cast; field_simp [hC1]
        have h01 : ∑ a : Qubit, star (u0 a) * u1 a = 0 := by
          have h1 : (∑ a : Qubit, star (u0 a) * u1 a) =
              ((s 0 : ℂ)⁻¹ * (s 1 : ℂ)⁻¹) * (∑ a : Qubit, star (M a 0) * M a 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [u0, u1, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]; ring
          rw [h1, hMcol_orth, mul_zero]
        refine ⟨fun a q => if q = 0 then u0 a else u1 a, hMakeU u0 u1 hu0 hu1 h01, fun a q => ?_⟩
        fin_cases q
        · change M a 0 = (if (0 : Qubit) = 0 then u0 a else u1 a) * (s 0 : ℂ)
          simp only [↓reduceIte, u0]; field_simp [hC0]
        · change M a 1 = (if (1 : Qubit) = 0 then u0 a else u1 a) * (s 1 : ℂ)
          simp only [(by decide : (1 : Qubit) ≠ 0), ↓reduceIte, u1]; field_simp [hC1]
  obtain ⟨U_A, hUA, hMeq⟩ := hExistsUA
  -- Recover `y (a, b) = ∑ q, U_A a q * (s q : ℂ) * star (U_B b q)`:
  have hyEq (a b : Qubit) : y (a, b) = ∑ q : Qubit, U_A a q * (s q : ℂ) * star (U_B b q) := by
    have h1 : Y = M * U_Bᴴ := by rw [show M = Y * U_B from rfl, Matrix.mul_assoc, hUB_r, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 a) b
    simp only [Y, Matrix.mul_apply, Matrix.conjTranspose_apply] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun q _ => by rw [hMeq a q]
  refine ⟨U_A, U_B, s 0, s 1, hUA, hUB_l, hs0NN, hs1NN, hsSum, ?_⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [hyEq a1 b2, hyEq a2 b1, star_sum]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  -- Expand both 2-element sums on LHS and 4-element double sum on RHS
  rw [qubit_sum_eq_add, qubit_sum_eq_add, qubit_sum_eq_add]
  simp only [qubit_sum_eq_add, schmidtPTCore]
  simp only [show ¬(((0 : Qubit), (0 : Qubit)) = (1, 1)) by decide,
    show ¬(((0 : Qubit), (0 : Qubit)) = (0, 1)) by decide,
    show ¬(((0 : Qubit), (0 : Qubit)) = (1, 0)) by decide,
    show ¬(((0 : Qubit), (1 : Qubit)) = (0, 0)) by decide,
    show ¬(((0 : Qubit), (1 : Qubit)) = (1, 1)) by decide,
    show ¬(((0 : Qubit), (1 : Qubit)) = (1, 0)) by decide,
    show ¬(((1 : Qubit), (0 : Qubit)) = (0, 0)) by decide,
    show ¬(((1 : Qubit), (0 : Qubit)) = (1, 1)) by decide,
    show ¬(((1 : Qubit), (0 : Qubit)) = (0, 1)) by decide,
    show ¬(((1 : Qubit), (1 : Qubit)) = (0, 0)) by decide,
    show ¬(((1 : Qubit), (1 : Qubit)) = (0, 1)) by decide,
    show ¬(((1 : Qubit), (1 : Qubit)) = (1, 0)) by decide,
    and_self, and_false, false_and, or_false, or_true, ↓reduceIte,
    mul_zero, add_zero, zero_add, Complex.ofReal_mul]
  ring

/-- **Local-Product-Frame Terminal Amplitude Vector `b_{pq}(x)`:**
Collects the terminal amplitudes `√(λ_α) ⟨pq| (U_A ⊗ V_B)ᴴ (∑_k x_k T_{r, k}) |ψ_α⟩`
over all output labels `r : Label B` and source eigenvectors `α : Path` (where `ctx.ω.matrix`
is spectrally decomposed as `∑_α λ_α |ψ_α⟩⟨ψ_α|`). -/
def terminalAmp (ctx : QuantumContext B) (U_A V_B : QMat) (p q : Qubit)
    (x : Label B → ℂ) : Label B × Path → ℂ := fun ⟨r, α⟩ =>
  let hωh := ctx.ω.positive.isHermitian
  let S : Matter := hωh.eigenvectorUnitary
  let lam : Path → ℝ := hωh.eigenvalues
  ((Real.sqrt (lam α) : ℝ) : ℂ) *
    (∑ u : Path, ∑ v : Path,
      star (U_A u.1 p * V_B u.2 q) *
        (∑ k : Label B, x k * matterBlock ctx.T r k u v) * S v α)

/-- Squared Euclidean norm `‖b‖²` of a terminal amplitude vector as a real number. -/
def ampNormSq (b : Label B × Path → ℂ) : ℝ :=
  ∑ idx : Label B × Path, Complex.normSq (b idx)

omit [DecidableEq B] [Nonempty B] in
lemma ampNormSq_nonneg (b : Label B × Path → ℂ) : 0 ≤ ampNormSq b :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq B] [Nonempty B] in
private lemma ampNormSq_cast (b : Label B × Path → ℂ) :
    (ampNormSq b : ℂ) = ∑ idx : Label B × Path, star (b idx) * b idx := by
  simp only [ampNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- **Exact Frame Matrix-Element Formula for `terminalAmp`:**
For any local product frame `(U_A, V_B)`, basis indices `(p₁, q₁), (p₂, q₂)`, and mediator vector `x`:
`⟨b_{p₁, q₁}(x), b_{p₂, q₂}(x)⟩ = ⟨p₂, q₂| (U_A ⊗ V_B)ᴴ terminalMatter(ctx, |x⟩⟨x|) (U_A ⊗ V_B) |p₁, q₁⟩`. -/
theorem inner_terminalAmp_eq_frame_entry (ctx : QuantumContext B) (U_A V_B : QMat)
    (p₁ q₁ p₂ q₂ : Qubit) (x : Label B → ℂ) :
    (∑ idx : Label B × Path,
      star (terminalAmp ctx U_A V_B p₁ q₁ x idx) * terminalAmp ctx U_A V_B p₂ q₂ x idx) =
    ((U_A ⊗ₖ V_B)ᴴ * terminalMatter ctx (Matrix.vecMulVec x (star x)) * (U_A ⊗ₖ V_B))
      (p₂, q₂) (p₁, q₁) := by
  let hωh := ctx.ω.positive.isHermitian
  let S : Matter := hωh.eigenvectorUnitary
  let lam : Path → ℝ := hωh.eigenvalues
  have hωSpec : ctx.ω.matrix = S * Matrix.diagonal (fun α => (lam α : ℂ)) * Sᴴ := by
    simpa only [S, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hωh.spectral_theorem
  have hωEntry (v₁ v₂ : Path) :
      ctx.ω.matrix v₁ v₂ = ∑ α : Path, (lam α : ℂ) * S v₁ α * star (S v₂ α) := by
    rw [hωSpec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun α _ => by ring
  let W : Matter := U_A ⊗ₖ V_B
  let Kx : Label B → Matter := fun r => ∑ k : Label B, x k • matterBlock ctx.T r k
  have hTM : terminalMatter ctx (Matrix.vecMulVec x (star x)) =
      ∑ r : Label B, Kx r * ctx.ω.matrix * (Kx r)ᴴ := by
    ext u₁ u₂
    simp only [terminalMatter, partialTraceRight, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.conjTranspose_apply, Kx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      matterBlock, Matrix.submatrix_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun v₁ _ => by ring
  -- Expand RHS using `hTM` and `hωEntry`
  have hRHS :
      (Wᴴ * terminalMatter ctx (Matrix.vecMulVec x (star x)) * W) (p₂, q₂) (p₁, q₁) =
      ∑ r : Label B, ∑ α : Path, (lam α : ℂ) *
        (∑ u₂ : Path, ∑ v₂ : Path, star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
        star (∑ u₁ : Path, ∑ v₁ : Path, star (W u₁ (p₁, q₁)) * Kx r u₁ v₁ * S v₁ α) := by
    rw [hTM, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hIn : (Wᴴ * (Kx r * ctx.ω.matrix * (Kx r)ᴴ) * W) (p₂, q₂) (p₁, q₁) =
        ∑ u₂ : Path, ∑ v₂ : Path, ∑ v₁ : Path, ∑ u₁ : Path,
          star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * ctx.ω.matrix v₂ v₁ *
            star (Kx r u₁ v₁) * W u₁ (p₁, q₁) := by
      have h1 : (Wᴴ * (Kx r * ctx.ω.matrix * (Kx r)ᴴ) * W) (p₂, q₂) (p₁, q₁) =
          ∑ u₁ : Path, (Wᴴ * (Kx r * ctx.ω.matrix * (Kx r)ᴴ)) (p₂, q₂) u₁ * W u₁ (p₁, q₁) :=
        Matrix.mul_apply
      rw [h1]
      have h2 (u₁ : Path) : (Wᴴ * (Kx r * ctx.ω.matrix * (Kx r)ᴴ)) (p₂, q₂) u₁ =
          ∑ u₂ : Path, star (W u₂ (p₂, q₂)) * (Kx r * ctx.ω.matrix * (Kx r)ᴴ) u₂ u₁ := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [h2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      have h3 (u₁ : Path) : (Kx r * ctx.ω.matrix * (Kx r)ᴴ) u₂ u₁ =
          ∑ v₁ : Path, ∑ v₂ : Path, Kx r u₂ v₂ * ctx.ω.matrix v₂ v₁ * star (Kx r u₁ v₁) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      simp_rw [h3, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ v₁ : Path, ∑ v₂ : Path, ∑ u₁ : Path,
          star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * ctx.ω.matrix v₂ v₁ * star (Kx r u₁ v₁) * W u₁ (p₁, q₁)
      · refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun u₁ _ => by ring
      · exact Finset.sum_comm
    rw [hIn]
    simp_rw [hωEntry]
    simp only [star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    trans ∑ α : Path, ∑ u₂ : Path, ∑ v₂ : Path, ∑ v₁ : Path, ∑ u₁ : Path,
        (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
          (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
    · trans ∑ u₂ : Path, ∑ v₂ : Path, ∑ v₁ : Path, ∑ α : Path, ∑ u₁ : Path,
          (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
            (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
      · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ =>
          Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun u₁ _ => by ring
      · trans ∑ u₂ : Path, ∑ v₂ : Path, ∑ α : Path, ∑ v₁ : Path, ∑ u₁ : Path,
            (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
              (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
        · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => Finset.sum_comm
        · trans ∑ u₂ : Path, ∑ α : Path, ∑ v₂ : Path, ∑ v₁ : Path, ∑ u₁ : Path,
              (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
                (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
          · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
          · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun α _ => ?_
      trans ∑ u₁ : Path, ∑ v₁ : Path, ∑ u₂ : Path, ∑ v₂ : Path,
          (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
            (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
      · trans ∑ u₂ : Path, ∑ v₂ : Path, ∑ u₁ : Path, ∑ v₁ : Path,
            (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
              (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
        · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => Finset.sum_comm
        · trans ∑ u₂ : Path, ∑ u₁ : Path, ∑ v₂ : Path, ∑ v₁ : Path,
              (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
                (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
          · refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            trans ∑ v₂ : Path, ∑ v₁ : Path, ∑ u₂ : Path,
                (lam α : ℂ) * (star (W u₂ (p₂, q₂)) * Kx r u₂ v₂ * S v₂ α) *
                  (star (S v₁ α) * (star (Kx r u₁ v₁) * W u₁ (p₁, q₁)))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ =>
          Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by ring
  change _ = (Wᴴ * terminalMatter ctx (Matrix.vecMulVec x (star x)) * W) (p₂, q₂) (p₁, q₁)
  rw [hRHS, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => ?_
  have hLamNN : 0 ≤ lam α := ctx.ω.positive.eigenvalues_nonneg α
  have hSqrtSq : ((Real.sqrt (lam α) : ℝ) : ℂ) * ((Real.sqrt (lam α) : ℝ) : ℂ) = (lam α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hLamNN]
  have hKxEntry (u v : Path) : Kx r u v = ∑ k : Label B, x k * matterBlock ctx.T r k u v := by
    simp [Kx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [terminalAmp]
  simp only [W, Matrix.kroneckerMap_apply, hKxEntry, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  calc
    (Real.sqrt (lam α) : ℂ) *
        (starRingEnd ℂ) (∑ u : Path, ∑ v : Path,
          (starRingEnd ℂ) (U_A u.1 p₁) * (starRingEnd ℂ) (V_B u.2 q₁) *
            (∑ k : Label B, x k * matterBlock ctx.T r k u v) * S v α) *
        ((Real.sqrt (lam α) : ℂ) *
          (∑ u : Path, ∑ v : Path,
            (starRingEnd ℂ) (U_A u.1 p₂) * (starRingEnd ℂ) (V_B u.2 q₂) *
              (∑ k : Label B, x k * matterBlock ctx.T r k u v) * S v α))
        = ((Real.sqrt (lam α) : ℂ) * (Real.sqrt (lam α) : ℂ)) *
          (∑ u : Path, ∑ v : Path,
            (starRingEnd ℂ) (U_A u.1 p₂) * (starRingEnd ℂ) (V_B u.2 q₂) *
              (∑ k : Label B, x k * matterBlock ctx.T r k u v) * S v α) *
          (starRingEnd ℂ) (∑ u : Path, ∑ v : Path,
            (starRingEnd ℂ) (U_A u.1 p₁) * (starRingEnd ℂ) (V_B u.2 q₁) *
              (∑ k : Label B, x k * matterBlock ctx.T r k u v) * S v α) := by
          ring
    _ = _ := by rw [hSqrtSq]

/-- **Exact Schmidt Mixed-Gram Quadratic Form Identity (Same `x` Throughout):**
For every Strict B2 `QuantumContext B`, every unit `y : Path → ℂ` with Schmidt decomposition
`(|y⟩⟨y|)^\Gamma = (U_A ⊗ U_B) * schmidtPTCore s₀ s₁ * (U_A ⊗ U_B)ᴴ`, and every mediator
vector `x : Label B → ℂ`:
`(xᴴ M_y x).re = s₀² ‖b₀₀(x)‖² + s₁² ‖b₁₁(x)‖² + 2 s₀ s₁ Re⟨b₀₁(x), b₁₀(x)⟩`. -/
theorem quadForm_mediatorMatrix_eq_schmidt_mixedGram (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) (U_A U_B : QMat) (s₀ s₁ : ℝ)
    (hSch : Classification.partialTranspose (Matrix.vecMulVec y (star y)) =
      (U_A ⊗ₖ U_B) * schmidtPTCore s₀ s₁ * (U_A ⊗ₖ U_B)ᴴ)
    (x : Label B → ℂ) :
    (star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x).re =
      s₀ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 0 0 x) +
      s₁ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 1 1 x) +
      2 * s₀ * s₁ *
        (∑ idx : Label B × Path,
          star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx).re := by
  let X : BusMat B := Matrix.vecMulVec x (star x)
  have hQuad : star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x =
      (mediatorMatrix ctx H y * X).trace := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, X, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hQuad, mediatorMatrix_eq_compressedMatterEffect_pt ctx H hH hd hn hk y,
    trace_compressedMatterEffect_mul, hSch]
  let W : Matter := U_A ⊗ₖ U_B
  let R : Matter := Wᴴ * terminalMatter ctx X * W
  have hTrR : (W * schmidtPTCore s₀ s₁ * Wᴴ * terminalMatter ctx X).trace =
      (schmidtPTCore s₀ s₁ * R).trace := by
    dsimp only [R]
    calc
      (W * schmidtPTCore s₀ s₁ * Wᴴ * terminalMatter ctx X).trace
          = (schmidtPTCore s₀ s₁ * Wᴴ * terminalMatter ctx X * W).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (schmidtPTCore s₀ s₁ * (Wᴴ * terminalMatter ctx X * W)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hTrR]
  have hTrEval : (schmidtPTCore s₀ s₁ * R).trace =
      ((s₀ * s₀ : ℝ) : ℂ) * R (0, 0) (0, 0) +
      ((s₁ * s₁ : ℝ) : ℂ) * R (1, 1) (1, 1) +
      ((s₀ * s₁ : ℝ) : ℂ) * (R (1, 0) (0, 1) + R (0, 1) (1, 0)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [qubit_sum_eq_add]
    simp only [qubit_sum_eq_add, schmidtPTCore]
    simp only [show ¬(((0 : Qubit), (0 : Qubit)) = (1, 1)) by decide,
      show ¬(((0 : Qubit), (0 : Qubit)) = (0, 1)) by decide,
      show ¬(((0 : Qubit), (0 : Qubit)) = (1, 0)) by decide,
      show ¬(((0 : Qubit), (1 : Qubit)) = (0, 0)) by decide,
      show ¬(((0 : Qubit), (1 : Qubit)) = (1, 1)) by decide,
      show ¬(((0 : Qubit), (1 : Qubit)) = (1, 0)) by decide,
      show ¬(((1 : Qubit), (0 : Qubit)) = (0, 0)) by decide,
      show ¬(((1 : Qubit), (0 : Qubit)) = (1, 1)) by decide,
      show ¬(((1 : Qubit), (0 : Qubit)) = (0, 1)) by decide,
      show ¬(((1 : Qubit), (1 : Qubit)) = (0, 0)) by decide,
      show ¬(((1 : Qubit), (1 : Qubit)) = (0, 1)) by decide,
      show ¬(((1 : Qubit), (1 : Qubit)) = (1, 0)) by decide,
      and_self, and_false, false_and, or_false, or_true, ↓reduceIte,
      zero_mul, add_zero, zero_add]
    ring
  rw [hTrEval]
  have h00 : R (0, 0) (0, 0) = (ampNormSq (terminalAmp ctx U_A U_B 0 0 x) : ℂ) := by
    rw [ampNormSq_cast]
    exact (inner_terminalAmp_eq_frame_entry ctx U_A U_B 0 0 0 0 x).symm
  have h11 : R (1, 1) (1, 1) = (ampNormSq (terminalAmp ctx U_A U_B 1 1 x) : ℂ) := by
    rw [ampNormSq_cast]
    exact (inner_terminalAmp_eq_frame_entry ctx U_A U_B 1 1 1 1 x).symm
  have h10 : R (1, 0) (0, 1) = ∑ idx : Label B × Path,
      star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx :=
    (inner_terminalAmp_eq_frame_entry ctx U_A U_B 0 1 1 0 x).symm
  have h01 : R (0, 1) (1, 0) = star (R (1, 0) (0, 1)) := by
    rw [h10]
    change ((U_A ⊗ₖ U_B)ᴴ * terminalMatter ctx (Matrix.vecMulVec x (star x)) * (U_A ⊗ₖ U_B))
      (0, 1) (1, 0) = _
    rw [← inner_terminalAmp_eq_frame_entry ctx U_A U_B 1 0 0 1 x]
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun idx _ => by ring
  rw [h00, h11, h01, h10]
  set z : ℂ := ∑ idx : Label B × Path,
      star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx
  have hAddStar : (z + star z).re = 2 * z.re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hAddStar]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **`2 × 2` Hermitian PSD Criterion for the Shifted Mixed-Gram Form:**
If `0 ≤ a`, `0 ≤ d`, `0 ≤ s₀`, `0 ≤ s₁`, and `Complex.normSq c ≤ a * d`, then
`0 ≤ s₀² a + s₁² d + 2 s₀ s₁ c.re`. -/
theorem two_by_two_psd_from_mixedGram_bound {a d s₀ s₁ : ℝ} {c : ℂ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hBound : Complex.normSq c ≤ a * d) :
    0 ≤ s₀ ^ 2 * a + s₁ ^ 2 * d + 2 * s₀ * s₁ * c.re := by
  have hReLe : |c.re| ≤ Real.sqrt (a * d) := by
    have h1 : c.re ^ 2 ≤ Complex.normSq c := by
      rw [Complex.normSq_apply]; nlinarith
    have h2 : |c.re| ^ 2 ≤ a * d := by rw [sq_abs]; linarith
    have h3 : Real.sqrt (|c.re| ^ 2) ≤ Real.sqrt (a * d) := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (abs_nonneg _)] at h3
  have hNeg : -(Real.sqrt a * Real.sqrt d) ≤ c.re := by
    rw [← Real.sqrt_mul ha d]
    exact (abs_le.mp hReLe).1
  have hSq : 0 ≤ (s₀ * Real.sqrt a - s₁ * Real.sqrt d) ^ 2 := sq_nonneg _
  have hProd : 0 ≤ 2 * s₀ * s₁ := by positivity
  have hStep : 2 * s₀ * s₁ * (-(Real.sqrt a * Real.sqrt d)) ≤ 2 * s₀ * s₁ * c.re :=
    mul_le_mul_of_nonneg_left hNeg hProd
  have hExpand :
      (s₀ * Real.sqrt a - s₁ * Real.sqrt d) ^ 2 =
        s₀ ^ 2 * a + s₁ ^ 2 * d + 2 * s₀ * s₁ * (-(Real.sqrt a * Real.sqrt d)) := by
    have hA : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hD : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    nlinarith
  linarith

/-- Component support lift: extends a vector on component `c` by zero outside `c`. -/
def compLift (H : BusMat B) (hH : H.IsHermitian) (c : GraphComp H hH)
    (v : {i : Label B // compOf H hH i = c} → ℂ) : Label B → ℂ :=
  fun i => if h : compOf H hH i = c then v ⟨i, h⟩ else 0

/-- **Mixed-Gram Cauchy–Schwarz Bound → Shifted Component Pencil PSD (Arbitrary `δ ≥ 0`):**
If for a component `c : GraphComp H hH` and shift `δ ≥ 0`, every local product frame `(U_A, V_B)`
(`U_Aᴴ U_A = 1`, `V_Bᴴ V_B = 1`) and every vector `x` supported in component `c` satisfy
`‖⟨b₀₁(x), b₁₀(x)⟩‖² ≤ (‖b₀₀(x)‖² + δ ‖x‖²)(‖b₁₁(x)‖² + δ ‖x‖²)`,
then for EVERY unit `y : Path → ℂ`,
`(δ • 1 + M_y^+|_c - M_y^-|_c).PosSemidef`! -/
theorem shiftedMarginPencilComp_posSemidef_of_mixedGram_bound (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c : GraphComp H hH) (δ : ℝ) (hδ : 0 ≤ δ)
    (hMG : ∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
      ∀ (x : Label B → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
        Complex.normSq (∑ idx : Label B × Path,
          star (terminalAmp ctx U_A V_B 0 1 x idx) * terminalAmp ctx U_A V_B 1 0 x idx) ≤
        (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) + δ * ∑ i : Label B, Complex.normSq (x i)) *
        (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) + δ * ∑ i : Label B, Complex.normSq (x i)))
    (y : Path → ℂ) (hy : ∑ p : Path, star (y p) * y p = 1) :
    ((δ : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
        {i : Label B // compOf H hH i = c}) +
      mediatorMatrixPosComp ctx H hH y c -
      mediatorMatrixNegComp ctx H hH y c).PosSemidef := by
  let Mc : CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
    (δ : ℂ) • 1 + mediatorMatrixPosComp ctx H hH y c - mediatorMatrixNegComp ctx H hH y c
  have hSubEq : Mc = (δ : ℂ) • 1 + mediatorMatrixComp ctx H hH y c := by
    ext i j
    simp only [Mc, mediatorMatrixComp, mediatorMatrixPosComp, mediatorMatrixNegComp,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [mediatorMatrix_eq_pos_sub_neg ctx H hH hd hn hk y, Matrix.sub_apply]
    ring
  have hMcH : Mc.IsHermitian := by
    rw [hSubEq]
    have hId : ((δ : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
        {i : Label B // compOf H hH i = c})).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have hMC : (mediatorMatrixComp ctx H hH y c).IsHermitian :=
      (mediatorMatrix_isHermitian ctx H hH y).submatrix Subtype.val
    exact hId.add hMC
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hMcH, fun v => ?_⟩
  let x : Label B → ℂ := compLift H hH c v
  have hxSupp : ∀ i : Label B, compOf H hH i ≠ c → x i = 0 := by
    intro i hi; simp [x, compLift, hi]
  have hFilter (g : Label B → ℂ) (hg : ∀ i, compOf H hH i ≠ c → g i = 0) :
      (∑ a : {i : Label B // compOf H hH i = c}, g a.1) = ∑ i : Label B, g i := by
    have hSub : (∑ a : {i : Label B // compOf H hH i = c}, g a.1) =
        ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c), g i :=
      (Finset.sum_subtype (Finset.univ.filter (fun i : Label B => compOf H hH i = c))
        (fun _ => by simp) g).symm
    rw [hSub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiNot => ?_
    exact hg i (by simpa using hiNot)
  have hNormEq : star v ⬝ᵥ v = ((∑ i : Label B, Complex.normSq (x i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    change (∑ i : {i : Label B // compOf H hH i = c}, star (v i) * v i) = _
    have h1 : (∑ i : {i : Label B // compOf H hH i = c}, star (v i) * v i) =
        ∑ i : {i : Label B // compOf H hH i = c}, (Complex.normSq (x i.1) : ℂ) := by
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp only [x, compLift, hi, ↓reduceDIte, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h1]
    exact hFilter (fun i => (Complex.normSq (x i) : ℂ)) fun i hi => by simp [hxSupp i hi]
  have hQuadComp :
      star v ⬝ᵥ (mediatorMatrixComp ctx H hH y c).mulVec v =
        star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mediatorMatrixComp, Matrix.submatrix_apply,
      Finset.mul_sum]
    have hInner (a : {i : Label B // compOf H hH i = c}) :
        (∑ b : {i : Label B // compOf H hH i = c},
          star (v a) * (mediatorMatrix ctx H y a.1 b.1 * v b)) =
        ∑ j : Label B, star (x a.1) * (mediatorMatrix ctx H y a.1 j * x j) := by
      have h1 : ∀ b : {i : Label B // compOf H hH i = c},
          star (v a) * (mediatorMatrix ctx H y a.1 b.1 * v b) =
            star (x a.1) * (mediatorMatrix ctx H y a.1 b.1 * x b.1) := fun b => by
        simp [x, compLift, a.2, b.2]
      simp_rw [h1]
      exact hFilter (fun j => star (x a.1) * (mediatorMatrix ctx H y a.1 j * x j)) fun j hj => by
        dsimp only; rw [hxSupp j hj, mul_zero, mul_zero]
    simp_rw [hInner]
    exact hFilter (fun i => ∑ j : Label B, star (x i) * (mediatorMatrix ctx H y i j * x j)) fun i hi =>
      Finset.sum_eq_zero fun j _ => by rw [hxSupp i hi, star_zero, zero_mul]
  have hQuadTotal :
      star v ⬝ᵥ Mc.mulVec v =
        ((δ * ∑ i : Label B, Complex.normSq (x i) : ℝ) : ℂ) +
          star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x := by
    rw [hSubEq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hNormEq, hQuadComp, Complex.ofReal_mul]
  -- Hermitian quadratic form is real (`im = 0`), so suffice to show `0 ≤ re`:
  have hIm : (star v ⬝ᵥ Mc.mulVec v).im = 0 := by
    have hConj : star (star v ⬝ᵥ Mc.mulVec v) = star v ⬝ᵥ Mc.mulVec v := by
      calc
        star (star v ⬝ᵥ Mc.mulVec v)
            = star v ⬝ᵥ Mcᴴ.mulVec v := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                star_sum, star_mul', star_star, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = star v ⬝ᵥ Mc.mulVec v := by rw [hMcH.eq]
    have hImEq := congrArg Complex.im hConj
    simp only [Complex.star_def, Complex.conj_im] at hImEq
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, hIm.symm⟩
  rw [hQuadTotal, Complex.add_re, Complex.ofReal_re]
  obtain ⟨U_A, U_B, s₀, s₁, hUA, hUB, hs₀, hs₁, hsSum, hSch⟩ := two_qubit_schmidt_decomp y hy
  rw [quadForm_mediatorMatrix_eq_schmidt_mixedGram ctx H hH hd hn hk y U_A U_B s₀ s₁ hSch x]
  have hBound := hMG U_A U_B hUA hUB x hxSupp
  have hNormNN : 0 ≤ ∑ i : Label B, Complex.normSq (x i) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hA : 0 ≤ ampNormSq (terminalAmp ctx U_A U_B 0 0 x) + δ * ∑ i : Label B, Complex.normSq (x i) :=
    add_nonneg (ampNormSq_nonneg _) (mul_nonneg hδ hNormNN)
  have hD : 0 ≤ ampNormSq (terminalAmp ctx U_A U_B 1 1 x) + δ * ∑ i : Label B, Complex.normSq (x i) :=
    add_nonneg (ampNormSq_nonneg _) (mul_nonneg hδ hNormNN)
  have hPSD := two_by_two_psd_from_mixedGram_bound hA hD hs₀ hs₁ hBound
  have hEq :
      δ * (∑ i : Label B, Complex.normSq (x i)) +
        (s₀ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 0 0 x) +
         s₁ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 1 1 x) +
         2 * s₀ * s₁ *
           (∑ idx : Label B × Path,
             star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx).re) =
      s₀ ^ 2 * (ampNormSq (terminalAmp ctx U_A U_B 0 0 x) + δ * ∑ i : Label B, Complex.normSq (x i)) +
      s₁ ^ 2 * (ampNormSq (terminalAmp ctx U_A U_B 1 1 x) + δ * ∑ i : Label B, Complex.normSq (x i)) +
      2 * s₀ * s₁ *
        (∑ idx : Label B × Path,
          star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx).re := by
    calc
      _ = (s₀ ^ 2 + s₁ ^ 2) * (δ * ∑ i : Label B, Complex.normSq (x i)) +
            (s₀ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 0 0 x) +
             s₁ ^ 2 * ampNormSq (terminalAmp ctx U_A U_B 1 1 x) +
             2 * s₀ * s₁ *
               (∑ idx : Label B × Path,
                 star (terminalAmp ctx U_A U_B 0 1 x idx) * terminalAmp ctx U_A U_B 1 0 x idx).re) := by
            rw [hsSum, one_mul]
      _ = _ := by ring
  linarith

/-- **Direct Consumer Return #1 (Uniform `δ = 11 / 1000` Mixed Gram → Module #104 L573 → `¬ GIE+`):**
Feeds `shiftedMarginPencilComp_posSemidef_of_mixedGram_bound` at `δ = 11 / 1000` directly into
Module #104's `quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_gramDom_margin` (L573). -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_mixedGram_margin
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
          (∀ c : GraphComp H hH,
            ∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
              ∀ (x : Label (Fin rest) → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
                Complex.normSq (∑ idx : Label (Fin rest) × Path,
                  star (terminalAmp ctx U_A V_B 0 1 x idx) *
                    terminalAmp ctx U_A V_B 1 0 x idx) ≤
                (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) +
                  (11 / 1000 : ℝ) * ∑ i : Label (Fin rest), Complex.normSq (x i)) *
                (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) +
                  (11 / 1000 : ℝ) * ∑ i : Label (Fin rest), Complex.normSq (x i)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_gramDom_margin kappa m hB hG hBg
  intro rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hMG⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  refine ⟨H, hH, hd, hn, hk, fun y hy c => ?_⟩
  have hCast : ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) := by norm_num
  rw [← hCast]
  exact shiftedMarginPencilComp_posSemidef_of_mixedGram_bound ctx H hH hd hn hk c
    (11 / 1000 : ℝ) (by norm_num) (hMG c) y hy

/-- **Direct Consumer Return #2 (Weighted Component Mixed-Gram Shifts → `B2NativeR12ActiveClose.lean:1991`):**
Even when full-cone `11/1000` domination fails on a low-weight component, component-dependent
mixed-Gram bounds with `∑_c w_c δ_c ≤ 11 / 1000` on the actual native mediator density `ρ`
directly discharge `¬ thresholdCompatible` via `ctx_not_gie_of_weighted_component_ppt_shifts`. -/
theorem ctx_not_gie_of_weighted_component_mixedGram_bounds
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (δ : GraphComp H hH → ℝ) (hδ : ∀ c, 0 ≤ δ c)
    (hMG : ∀ c : GraphComp H hH, 0 < componentWeight H hH ρ c →
      ∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
        ∀ (x : Label B → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
          Complex.normSq (∑ idx : Label B × Path,
            star (terminalAmp ctx U_A V_B 0 1 x idx) *
              terminalAmp ctx U_A V_B 1 0 x idx) ≤
          (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) +
            δ c * ∑ i : Label B, Complex.normSq (x i)) *
          (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) +
            δ c * ∑ i : Label B, Complex.normSq (x i)))
    (hBudget : ∑ c : GraphComp H hH, componentWeight H hH ρ c * δ c ≤ 11 / 1000) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply ctx_not_gie_of_weighted_component_ppt_shifts m ctx H hH hk ρ hOut δ hδ _ hBudget
  intro c hc
  let Y := normalizedComponent H hH ρ c hc
  have hYsupp (i j : Label B) (hNot : ¬ (compOf H hH i = c ∧ compOf H hH j = c)) :
      Y.matrix i j = 0 := by
    simp only [Y, normalizedComponent, Matrix.smul_apply,
      HeadlineShadowGQuantumB2R3.componentBlock_apply]
    simp [hNot]
  have hPT_H : (Classification.partialTranspose (terminalMatter ctx Y.matrix) +
      δ c • (1 : Matter)).IsHermitian := by
    have hTM_H : (terminalMatter ctx Y.matrix).IsHermitian :=
      (terminalMatter_positive ctx Y.positive).isHermitian
    have hPTH : (Classification.partialTranspose (terminalMatter ctx Y.matrix)).IsHermitian := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun hTM_H.eq (a1, b2)) (a2, b1)
    have hId : (δ c • (1 : Matter)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    exact hPTH.add hId
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPT_H, fun v => ?_⟩
  by_cases hv0 : ∑ p : Path, star (v p) * v p = 0
  · have hvz : v = 0 := by
      funext p
      have hRe : ∑ q : Path, Complex.normSq (v q) = 0 := by
        have hEq : (∑ q : Path, (Complex.normSq (v q) : ℂ)) = 0 := by
          rw [← hv0]
          refine Finset.sum_congr rfl fun q _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
        exact_mod_cast hEq
      have h0 : Complex.normSq (v p) = 0 := by
        have hGe := Finset.single_le_sum (fun q _ => Complex.normSq_nonneg (v q)) (Finset.mem_univ p)
        linarith [Complex.normSq_nonneg (v p)]
      exact Complex.normSq_eq_zero.mp h0
    simp [hvz]
  · -- Normalize `v` to unit vector `y`
    have hNpos : 0 < ∑ p : Path, Complex.normSq (v p) := by
      have hGe : 0 ≤ ∑ p : Path, Complex.normSq (v p) :=
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      rcases lt_or_eq_of_le hGe with hlt | heq
      · exact hlt
      · exfalso; apply hv0
        have hEq : (∑ p : Path, star (v p) * v p) = (∑ p : Path, (Complex.normSq (v p) : ℂ)) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hEq, ← Complex.ofReal_sum, ← heq, Complex.ofReal_zero]
    let nrm : ℝ := Real.sqrt (∑ p : Path, Complex.normSq (v p))
    have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNpos
    let y : Path → ℂ := fun p => (nrm : ℂ)⁻¹ * v p
    have hyUnit : ∑ p : Path, star (y p) * y p = 1 := by
      have hC : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnrmPos.ne'
      have h1 : (∑ p : Path, star (y p) * y p) =
          ((nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹) * (∑ p : Path, (Complex.normSq (v p) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [y, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
        calc
          (nrm : ℂ)⁻¹ * (starRingEnd ℂ) (v p) * ((nrm : ℂ)⁻¹ * v p)
              = (nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹ * (v p * (starRingEnd ℂ) (v p)) := by ring
          _ = (nrm : ℂ)⁻¹ * (nrm : ℂ)⁻¹ * (Complex.normSq (v p) : ℂ) := by rw [Complex.mul_conj]
      rw [h1, ← Complex.ofReal_sum]
      have hSq : (nrm : ℂ) * (nrm : ℂ) = ((∑ p : Path, Complex.normSq (v p) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]
      rw [← hSq]; field_simp [hC]
    have hCompPos := shiftedMarginPencilComp_posSemidef_of_mixedGram_bound ctx H hH hd hn hk c
      (δ c) (hδ c) (hMG c hc) y hyUnit
    -- Pair `hCompPos` against the component restriction `Y_c ⪰ 0`!
    let Yc : CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
      Y.matrix.submatrix Subtype.val Subtype.val
    have hYcPos : Yc.PosSemidef := Y.positive.submatrix Subtype.val
    have hTrNonneg : 0 ≤ (((δ c : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
        {i : Label B // compOf H hH i = c}) +
        mediatorMatrixPosComp ctx H hH y c -
        mediatorMatrixNegComp ctx H hH y c) * Yc).trace := by
      have hYcNN : (0 : CMatrix _ _) ≤ Yc := Matrix.nonneg_iff_posSemidef.mpr hYcPos
      have hSq : CFC.sqrt Yc * CFC.sqrt Yc = Yc := CFC.sqrt_mul_sqrt_self Yc hYcNN
      have hSqrtP : (CFC.sqrt Yc).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Yc)
      let Pc : CMatrix {i : Label B // compOf H hH i = c} {i : Label B // compOf H hH i = c} :=
        (δ c : ℂ) • 1 + mediatorMatrixPosComp ctx H hH y c - mediatorMatrixNegComp ctx H hH y c
      have hConj : (CFC.sqrt Yc * Pc * CFC.sqrt Yc).PosSemidef := by
        have h1 := hCompPos.mul_mul_conjTranspose_same (CFC.sqrt Yc)
        rwa [hSqrtP.isHermitian.eq] at h1
      have hTrEq : (Pc * Yc).trace = (CFC.sqrt Yc * Pc * CFC.sqrt Yc).trace := by
        conv_lhs => rw [← hSq, ← Matrix.mul_assoc]
        rw [Matrix.trace_mul_cycle]
      change 0 ≤ (Pc * Yc).trace
      rw [hTrEq]; exact hConj.trace_nonneg
    -- Match the component trace to `star y ⬝ᵥ (partialTranspose (terminalMatter ctx Y.matrix) + δ c • 1) *ᵥ y`!
    have hTrMatch :
        (((δ c : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
          {i : Label B // compOf H hH i = c}) +
          mediatorMatrixPosComp ctx H hH y c -
          mediatorMatrixNegComp ctx H hH y c) * Yc).trace =
        star y ⬝ᵥ ((Classification.partialTranspose (terminalMatter ctx Y.matrix) +
          δ c • (1 : Matter)).mulVec y) := by
      have hSubEq :
          (δ c : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
            {i : Label B // compOf H hH i = c}) +
            mediatorMatrixPosComp ctx H hH y c -
            mediatorMatrixNegComp ctx H hH y c =
          (δ c : ℂ) • 1 + mediatorMatrixComp ctx H hH y c := by
        ext i j
        simp only [mediatorMatrixComp, mediatorMatrixPosComp, mediatorMatrixNegComp,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
        rw [mediatorMatrix_eq_pos_sub_neg ctx H hH hd hn hk y, Matrix.sub_apply]; ring
      rw [hSubEq, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
      have hF (g : Label B → ℂ) (hg : ∀ i, compOf H hH i ≠ c → g i = 0) :
          (∑ a : {i : Label B // compOf H hH i = c}, g a.1) = ∑ i : Label B, g i := by
        have hSub : (∑ a : {i : Label B // compOf H hH i = c}, g a.1) =
            ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c), g i :=
          (Finset.sum_subtype (Finset.univ.filter (fun i : Label B => compOf H hH i = c))
            (fun _ => by simp) g).symm
        rw [hSub]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiNot => hg i (by simpa using hiNot)
      have hTrYc : Yc.trace = 1 := by
        rw [← Y.trace_one]
        simp only [Matrix.trace, Matrix.diag_apply, Yc, Matrix.submatrix_apply]
        exact hF (fun i => Y.matrix i i) fun i hi => hYsupp i i (fun h => hi h.1)
      have hTrMid : (mediatorMatrixComp ctx H hH y c * Yc).trace =
          (mediatorMatrix ctx H y * Y.matrix).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mediatorMatrixComp, Yc,
          Matrix.submatrix_apply]
        have hIn (a : {i : Label B // compOf H hH i = c}) :
            (∑ b : {i : Label B // compOf H hH i = c},
              mediatorMatrix ctx H y a.1 b.1 * Y.matrix b.1 a.1) =
            ∑ j : Label B, mediatorMatrix ctx H y a.1 j * Y.matrix j a.1 :=
          hF (fun j => mediatorMatrix ctx H y a.1 j * Y.matrix j a.1) fun j hj => by
            dsimp only; rw [hYsupp j a.1 (fun h => hj h.1), mul_zero]
        simp_rw [hIn]
        exact hF (fun i => ∑ j : Label B, mediatorMatrix ctx H y i j * Y.matrix j i) fun i hi =>
          Finset.sum_eq_zero fun j _ => by rw [hYsupp j i (fun h => hi h.2), mul_zero]
      have hTrMed : (mediatorMatrix ctx H y * Y.matrix).trace =
          star y ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx Y.matrix)).mulVec y := by
        rw [mediatorMatrix_eq_compressedMatterEffect_pt ctx H hH hd hn hk y,
          trace_compressedMatterEffect_mul]
        -- `Tr(PT(|y⟩⟨y|) * M) = Tr(|y⟩⟨y| * PT(M)) = yᴴ PT(M) y`
        have hPTswap (A C : Matter) :
            (Classification.partialTranspose A * C).trace =
              (A * Classification.partialTranspose C).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Classification.partialTranspose, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
        rw [hPTswap]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have hDeltaTerm : star y ⬝ᵥ (δ c • (1 : Matter)).mulVec y = (δ c : ℂ) := by
        have hSm : (δ c • (1 : Matter)) = (δ c : ℂ) • (1 : Matter) := by
          ext p q; simp [Complex.real_smul]
        rw [hSm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        change (δ c : ℂ) * (∑ p : Path, star (y p) * y p) = (δ c : ℂ)
        rw [hyUnit, mul_one]
      rw [hTrYc, mul_one, hTrMid, hTrMed, Matrix.add_mulVec, dotProduct_add, hDeltaTerm, add_comm]
    rw [hTrMatch] at hTrNonneg
    -- Rescale `v = nrm • y`!
    have hVeq : v = (nrm : ℂ) • y := by
      funext p
      have hC : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnrmPos.ne'
      simp only [Pi.smul_apply, smul_eq_mul, y]; field_simp [hC]
    have hScale : star v ⬝ᵥ ((Classification.partialTranspose (terminalMatter ctx Y.matrix) +
        δ c • (1 : Matter)).mulVec v) =
        ((nrm * nrm : ℝ) : ℂ) * (star y ⬝ᵥ ((Classification.partialTranspose (terminalMatter ctx Y.matrix) +
          δ c • (1 : Matter)).mulVec y)) := by
      rw [hVeq, Matrix.mulVec_smul, dotProduct_smul]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hScale]
    have hNN : (0 : ℂ) ≤ ((nrm * nrm : ℝ) : ℂ) := by
      exact_mod_cast mul_nonneg hnrmPos.le hnrmPos.le
    exact mul_nonneg hNN hTrNonneg

/-- **Weighted Reached-Comparison Output-Order Support Restriction on `T_{r, k}`:**
From `J (ω ⊗ 1) = (K ω) ⊗ diag f` (`ctx_reached_comparison_matter_sign_all_bus`), every
positive simultaneous eigenvector `|ψ⟩` of `(ω, K)` (`ω |ψ⟩ = λ |ψ⟩` with `λ ≠ 0`, `K |ψ⟩ = σ |ψ⟩`)
satisfies `T_{r, k} |ψ⟩ = 0` whenever the output order sign `(-1)^{r.1}` disagrees with `f k * σ`!
In particular, when `K` has opposite eigenvalues `±1` on the two positive eigenvectors of `ω`,
they land in **disjoint physical output orders** (`r.1 = 0` vs `r.1 = 1`) on every fixed sign sector. -/
theorem matterBlock_mulVec_eq_zero_of_sign_mismatch (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ψ : Path → ℂ) (lam σ : ℂ) (hlam : lam ≠ 0)
    (hωEig : ctx.ω.matrix.mulVec ψ = lam • ψ)
    (hKEig : K.mulVec ψ = σ • ψ)
    (r k : Label B)
    (hMismatch : (if r.1 = 0 then (1 : ℂ) else -1) ≠ f k * σ) :
    (matterBlock ctx.T r k).mulVec ψ = 0 := by
  have hLeft : outputOrderSign (M := Label B) Prod.fst * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    have hMul := congrArg (fun Z => ctx.T * Z) hCompare
    dsimp only at hMul
    rw [← Matrix.mul_assoc, reachedOrderReflection, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul] at hMul
    exact hMul
  have hBlk : ((if r.1 = 0 then (1 : ℂ) else -1) • matterBlock ctx.T r k) * ctx.ω.matrix =
      f k • (matterBlock ctx.T r k * (K * ctx.ω.matrix)) := by
    have hE := congrArg (fun Z => matterBlock Z r k) hLeft
    ext p q
    have hEntry := congrFun (congrFun hE p) q
    dsimp only at hEntry
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, outputOrderSign,
      Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at hEntry
    rw [Fintype.sum_prod_type] at hEntry
    conv_rhs at hEntry => rw [Fintype.sum_prod_type]
    have hLHS :
        (∑ u : Path, ∑ l : Label B,
          (∑ x : Whole (Label B),
            (if (p, r) = x then (if r.1 = 0 then (1 : ℂ) else -1) else 0) * ctx.T x (u, l)) *
          (ctx.ω.matrix u q * if l = k then 1 else 0)) =
        (((if r.1 = 0 then (1 : ℂ) else -1) • matterBlock ctx.T r k) * ctx.ω.matrix) p q := by
      simp only [matterBlock, Matrix.mul_apply, Matrix.smul_apply, Matrix.submatrix_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (p, r)]
        · simp
        · intro x _ hxr; simp [Ne.symm hxr]
        · simp
      · intro l _ hlk; simp [hlk]
      · simp
    have hRHS :
        (∑ u : Path, ∑ l : Label B,
          ctx.T (p, r) (u, l) *
            ((K * ctx.ω.matrix) u q * (if l = k then f l else 0))) =
        (f k • (matterBlock ctx.T r k * (K * ctx.ω.matrix))) p q := by
      simp only [matterBlock, Matrix.smul_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · intro l _ hlk; simp [hlk]
      · simp
    rw [← hLHS, ← hRHS]
    exact hEntry
  -- Apply `hBlk` to `ψ`!
  have hVec := congrArg (fun M => M.mulVec ψ) hBlk
  dsimp only at hVec
  rw [← Matrix.mulVec_mulVec, hωEig, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hωEig,
    Matrix.mulVec_smul, hKEig, Matrix.mulVec_smul, Matrix.mulVec_smul] at hVec
  simp only [smul_smul] at hVec
  have hDiff : ((if r.1 = 0 then (1 : ℂ) else -1) * lam - f k * (lam * σ)) •
      (matterBlock ctx.T r k).mulVec ψ = 0 := by
    rw [sub_smul, sub_eq_zero]
    have hComm : f k * (lam * σ) = f k * (σ * lam) := by ring
    simpa only [← mul_assoc, hComm] using hVec
  have hCoeffNe : (if r.1 = 0 then (1 : ℂ) else -1) * lam - f k * (lam * σ) ≠ 0 := by
    have hFac : (if r.1 = 0 then (1 : ℂ) else -1) * lam - f k * (lam * σ) =
        ((if r.1 = 0 then (1 : ℂ) else -1) - f k * σ) * lam := by ring
    rw [hFac]
    exact mul_ne_zero (sub_ne_zero.mpr hMismatch) hlam
  exact (smul_eq_zero.mp hDiff).resolve_left hCoeffNe

/-! ## Section 2: Signed Clock-Orbit Equations (`Tᴴ D^s`, `D^{s₁} Tᴴ D^{s₂}`, `T²`),
`s < 16` Finite-Dimensional Span Stabilization, and Relative-Clock Commutant Laws -/

/-- Exact clock-orbit linear subspace `span_ℂ {C_a^s ω (C_bᴴ)^s | s : ℕ}` in `M₄(ℂ)`. -/
def clockOrbitSpan (ctx : QuantumContext B) (a b : Qubit) : Submodule ℂ Matter :=
  let Ca : Matter := ctx.LA a ⊗ₖ ctx.LB a
  let Cb : Matter := ctx.LA b ⊗ₖ ctx.LB b
  Submodule.span ℂ (Set.range fun s : ℕ => Ca ^ s * ctx.ω.matrix * (Cbᴴ) ^ s)

/-- The first `16` powers (`s : Fin 16`) span of the `(a, b)` clock orbit in `M₄(ℂ)`. -/
def clockOrbitSpan16 (ctx : QuantumContext B) (a b : Qubit) : Submodule ℂ Matter :=
  let Ca : Matter := ctx.LA a ⊗ₖ ctx.LB a
  let Cb : Matter := ctx.LA b ⊗ₖ ctx.LB b
  Submodule.span ℂ (Set.range fun s : Fin 16 => Ca ^ s.val * ctx.ω.matrix * (Cbᴴ) ^ s.val)

/-- **Exact Finite-Dimensional Orbit Stabilization (`s < 16` Spans All `s : ℕ`):**
Since `dim_ℂ M₄(ℂ) = 16`, the first `16` powers `C_a^s ω (C_bᴴ)^s` (`s = 0, …, 15`) span the
entire clock orbit `{C_a^s ω (C_bᴴ)^s | s : ℕ}`. -/
theorem clockOrbitSpan_eq_span_fin16 (ctx : QuantumContext B) (a b : Qubit) :
    clockOrbitSpan ctx a b = clockOrbitSpan16 ctx a b := by
  let Ca : Matter := ctx.LA a ⊗ₖ ctx.LB a
  let Cb : Matter := ctx.LA b ⊗ₖ ctx.LB b
  let F : Matter →ₗ[ℂ] Matter :=
    { toFun := fun Z => Ca * Z * Cbᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have hIter (s : ℕ) : F^[s] ctx.ω.matrix = Ca ^ s * ctx.ω.matrix * (Cbᴴ) ^ s := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', pow_succ]
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  let S : ℕ → Submodule ℂ Matter :=
    fun k => Submodule.span ℂ (Set.range fun i : Fin k => F^[i.val] ctx.ω.matrix)
  have hMono : ∀ k : ℕ, S k ≤ S (k + 1) := by
    intro k
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, rfl⟩
  have hFinrankMatter : Module.finrank ℂ Matter = 16 := by
    simp [Module.finrank_matrix, Fintype.card_prod]
  -- There must exist `k ≤ 16` with `S k = S (k + 1)` (otherwise `finrank` increases 17 times past 16!)
  have hStab : ∃ k : ℕ, k ≤ 16 ∧ S k = S (k + 1) := by
    by_contra hNo
    push_neg at hNo
    have hStrict (k : ℕ) (hk : k ≤ 16) : Module.finrank ℂ (S k) < Module.finrank ℂ (S (k + 1)) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hMono k) (hNo k hk))
    have hGe (k : ℕ) (hk : k ≤ 17) : k ≤ Module.finrank ℂ (S k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hStrict n (Nat.le_of_succ_le_succ hk)
        omega
    have h17 : 17 ≤ Module.finrank ℂ (S 17) := hGe 17 le_rfl
    have hLe16 : Module.finrank ℂ (S 17) ≤ 16 := by
      calc
        Module.finrank ℂ (S 17) ≤ Module.finrank ℂ Matter := Submodule.finrank_le _
        _ = 16 := hFinrankMatter
    omega
  obtain ⟨k, hk16, hSkEq⟩ := hStab
  -- `S k` is `F`-invariant because `F (S k) ≤ S (k + 1) = S k`!
  have hFInv : ∀ Z ∈ S k, F Z ∈ S k := by
    intro Z hZ
    rw [hSkEq]
    have hMap : Submodule.map F (S k) ≤ S (k + 1) := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
        by dsimp only; rw [Function.iterate_succ_apply']⟩
    exact hMap ⟨Z, hZ, rfl⟩
  have hAllInSk (s : ℕ) : F^[s] ctx.ω.matrix ∈ S k := by
    induction s with
    | zero =>
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · rw [hSkEq]
        exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨0, hkPos⟩, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hFInv _ ih
  have hSkLe16 : S k ≤ clockOrbitSpan16 ctx a b := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hIter i.val]
    exact Submodule.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hk16⟩, rfl⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    dsimp only
    change Ca ^ s * ctx.ω.matrix * (Cbᴴ) ^ s ∈ clockOrbitSpan16 ctx a b
    rw [← hIter s]
    exact hSkLe16 (hAllInSk s)
  · refine Submodule.span_mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s.val, rfl⟩

/-- Every two-sided clock-dressed adjoint `D^{s₁} * ctx.Tᴴ * D^{s₂}` lies in `ctx.G`. -/
theorem ctx_Dpow_Tadj_Dpow_mem (ctx : QuantumContext B) (s₁ s₂ : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s₁ * ctx.Tᴴ *
      (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s₂ ∈ ctx.G :=
  ctx.hG_mul _ (ctx.hG_mul _ (ctx_clock_pow_mem ctx s₁) _ (ctx.hG_adj _ ctx.hT_mem)) _
    (ctx_clock_pow_mem ctx s₂)

/-- `ctx.T * ctx.T ∈ ctx.G`. -/
theorem ctx_T_sq_mem (ctx : QuantumContext B) : ctx.T * ctx.T ∈ ctx.G :=
  ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem

omit [Nonempty B] in
/-- Exact block formula for powers of `sharedTemporalOp`:
`(sharedTemporalOp LA LB)^s` is block-diagonal with `(k, k)` block `(LA k.1 ⊗ LB k.1)^s`. -/
theorem sharedTemporalOp_pow_apply (LA LB : Qubit → QMat) (s : ℕ)
    (p q : Path) (i j : Label B) :
    ((sharedTemporalOp (B := B) LA LB) ^ s) (p, i) (q, j) =
      if i = j then ((LA i.1 ⊗ₖ LB i.1) ^ s) p q else 0 := by
  induction s generalizing p q i j with
  | zero =>
    by_cases hij : i = j
    · subst hij
      simp only [pow_zero, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
    · simp only [pow_zero, hij, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_false]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    have hDentry (u : Path) (l : Label B) :
        sharedTemporalOp (B := B) LA LB (u, l) (q, j) =
          if l = j then (LA j.1 ⊗ₖ LB j.1) u q else 0 := by
      simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
        Matrix.diagonal_apply]
      by_cases hlj : l = j
      · subst hlj
        rw [Finset.sum_eq_single l.1]
        · simp
        · intro c _ hcl; simp [Ne.symm hcl]
        · simp
      · simp only [hlj, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ => by simp
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [ih p u i i, hDentry u i]; simp
      · intro l _ hli; rw [hDentry u l]; simp [hli]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun l _ => ?_
      rw [ih p u i l, hDentry u l]
      by_cases hil : i = l
      · subst hil; simp [hij]
      · simp [hil]

omit [Nonempty B] in
/-- Exact block formula for `D^{s₁} * Tᴴ * D^{s₂}`:
`(D^{s₁} * Tᴴ * D^{s₂})_{k, r} = (C_{k.1})^{s₁} * T_{r, k}ᴴ * (C_{r.1})^{s₂}`. -/
theorem matterBlock_Dpow_Tadj_Dpow (T : Gate B) (LA LB : Qubit → QMat)
    (s₁ s₂ : ℕ) (k r : Label B) :
    matterBlock ((sharedTemporalOp (B := B) LA LB) ^ s₁ * Tᴴ *
        (sharedTemporalOp (B := B) LA LB) ^ s₂) k r =
      (LA k.1 ⊗ₖ LB k.1) ^ s₁ * (matterBlock T r k)ᴴ * (LA r.1 ⊗ₖ LB r.1) ^ s₂ := by
  let D := sharedTemporalOp (B := B) LA LB
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have h1 (u : Path) :
      (∑ l : Label B,
        (∑ x : Whole (Label B), (D ^ s₁) (p, k) x * Tᴴ x (u, l)) *
          (D ^ s₂) (u, l) (q, r)) =
      (∑ u' : Path, ((LA k.1 ⊗ₖ LB k.1) ^ s₁) p u' * (matterBlock T r k)ᴴ u' u) *
        ((LA r.1 ⊗ₖ LB r.1) ^ s₂) u q := by
    rw [Finset.sum_eq_single r]
    · rw [sharedTemporalOp_pow_apply LA LB s₂ u q r r, if_pos rfl]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [sharedTemporalOp_pow_apply LA LB s₁ p u' k k, if_pos rfl]
        rfl
      · intro l' _ hlk; rw [sharedTemporalOp_pow_apply LA LB s₁ p u' k l', if_neg (Ne.symm hlk), zero_mul]
      · simp
    · intro l _ hlr; rw [sharedTemporalOp_pow_apply LA LB s₂ u q l r, if_neg hlr, mul_zero]
    · simp
  exact Finset.sum_congr rfl fun u _ => h1 u

omit [Nonempty B] in
private lemma partialTraceRight_single_eq (W : Gate B) (ω : Matter) (r_a r_b : Label B) :
    partialTraceRight (W * (ω ⊗ₖ Matrix.single r_a r_b 1) * Wᴴ) =
      ∑ k : Label B, matterBlock W k r_a * ω * (matterBlock W k r_b)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single r_b]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single r_a]
    · simp
    · intro m _ hma; simp [Matrix.single, Ne.symm hma]
    · simp
  · intro l _ hlb
    have h0 : (∑ x : Whole (Label B),
        W (p, k) x * (ω x.1 u * (Matrix.single r_a r_b (1 : ℂ) : BusMat B) x.2 l)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.single, Ne.symm hlb]
    rw [h0, zero_mul]
  · simp

/-- **Exact `Tᴴ * D^s` Non-Edge Pullback Equations (Explicit Matter & Population Formulas):**
For ANY Strict B2 `QuantumContext B` (completely arbitrary, non-factored `ctx.T`), ANY non-edge
`r_a ≠ r_b` with `H r_a r_b = 0`, and ANY `s : ℕ`, with `Z_s := C_{r_a.1}^s ω (C_{r_b.1}ᴴ)^s`:
1. `∑_k T_{r_a, k}ᴴ Z_s T_{r_b, k} = 0` (exact matter silence),
2. `∀ k, tr(T_{r_a, k}ᴴ Z_s T_{r_b, k}) = 0` (exact individual-label population silence). -/
theorem ctx_Tadj_Dpow_nonedge_explicit (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : ℕ) (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0) :
    let Zs : Matter :=
      (ctx.LA r_a.1 ⊗ₖ ctx.LB r_a.1) ^ s * ctx.ω.matrix *
        ((ctx.LA r_b.1 ⊗ₖ ctx.LB r_b.1)ᴴ) ^ s
    (∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k) = 0 ∧
      ∀ k : Label B, ((matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k).trace = 0 := by
  have hAnn := ctx_Tadj_clockPow_nonedge_ann ctx H hH hk s r_a r_b hne he
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W : Gate B := ctx.Tᴴ * D ^ s
  have hBlk (k r : Label B) :
      matterBlock W k r = (matterBlock ctx.T r k)ᴴ * (ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s := by
    have h := matterBlock_Dpow_Tadj_Dpow ctx.T ctx.LA ctx.LB 0 s k r
    simpa only [pow_zero, Matrix.one_mul, W, D] using h
  have hMatEq :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single r_a r_b 1) * Wᴴ) =
        ∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ *
          ((ctx.LA r_a.1 ⊗ₖ ctx.LB r_a.1) ^ s * ctx.ω.matrix *
            ((ctx.LA r_b.1 ⊗ₖ ctx.LB r_b.1)ᴴ) ^ s) * matterBlock ctx.T r_b k := by
    rw [partialTraceRight_single_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBlk k r_a, hBlk k r_b, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_pow]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [← hMatEq]; exact hAnn.1
  · intro k
    have hHer : H r_b r_a = 0 := star_eq_zero.mp ((hH.apply r_a r_b).trans he)
    have hAnnSwap := ctx_Tadj_clockPow_nonedge_ann ctx H hH hk s r_b r_a hne.symm hHer
    have hPop := hAnnSwap.2 k
    rw [population_block_trace] at hPop
    change (matterBlock W k r_a * ctx.ω.matrix * (matterBlock W k r_b)ᴴ).trace = 0 at hPop
    rw [hBlk k r_a, hBlk k r_b, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_pow] at hPop
    simpa only [Matrix.mul_assoc] using hPop

/-- **Exact Linear-Span Annihilation Across `clockOrbitSpan ctx r_a.1 r_b.1`:**
By linearity, BOTH `Z ↦ ∑_k T_{r_a, k}ᴴ Z T_{r_b, k}` AND every individual-label trace
`Z ↦ tr(T_{r_a, k}ᴴ Z T_{r_b, k})` vanish identically on the ENTIRE `clockOrbitSpan ctx r_a.1 r_b.1`
(which equals the `16`-power span `clockOrbitSpan16 ctx r_a.1 r_b.1` by `clockOrbitSpan_eq_span_fin16`). -/
theorem ctx_Tadj_clockOrbit_span_ann (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0)
    (Z : Matter) (hZ : Z ∈ clockOrbitSpan ctx r_a.1 r_b.1) :
    (∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k) = 0 ∧
      ∀ k : Label B, ((matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k).trace = 0 := by
  let Lmat : Matter →ₗ[ℂ] Matter :=
    { toFun := fun X => ∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * X * matterBlock ctx.T r_b k
      map_add' := fun X Y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  let Lpop (k : Label B) : Matter →ₗ[ℂ] ℂ :=
    { toFun := fun X => ((matterBlock ctx.T r_a k)ᴴ * X * matterBlock ctx.T r_b k).trace
      map_add' := fun X Y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  have hKerMat : clockOrbitSpan ctx r_a.1 r_b.1 ≤ LinearMap.ker Lmat := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact (ctx_Tadj_Dpow_nonedge_explicit ctx H hH hk s r_a r_b hne he).1
  have hKerPop (k : Label B) : clockOrbitSpan ctx r_a.1 r_b.1 ≤ LinearMap.ker (Lpop k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact (ctx_Tadj_Dpow_nonedge_explicit ctx H hH hk s r_a r_b hne he).2 k
  exact ⟨hKerMat hZ, fun k => hKerPop k hZ⟩

/-- Order-resolved adjoint non-edge pullback at physical output order `q : Qubit` and clock step `s₂`:
`orderSplitAdjointPullback ctx r_a r_b q s₂ = ∑_{k : k.1 = q} T_{r_a, k}ᴴ (C_{r_a.1}^{s₂} ω (C_{r_b.1}ᴴ)^{s₂}) T_{r_b, k}`. -/
def orderSplitAdjointPullback (ctx : QuantumContext B) (r_a r_b : Label B)
    (q : Qubit) (s₂ : ℕ) : Matter :=
  let Zs : Matter :=
    (ctx.LA r_a.1 ⊗ₖ ctx.LB r_a.1) ^ s₂ * ctx.ω.matrix *
      ((ctx.LA r_b.1 ⊗ₖ ctx.LB r_b.1)ᴴ) ^ s₂
  ∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = q),
    (matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k

/-- **Two-Sided Clock-Orbit Relative-Clock Commutant Law (`D^{s₁} * Tᴴ * D^{s₂}`):**
Cures degenerate clock-orbit fibers (`L_{A, 0} = Z` or even `C_0 = Z ⊗ X` where `Tᴴ D^s` vanishes!):
For ANY Strict B2 `QuantumContext B` (completely arbitrary, non-factored `ctx.T`), ANY non-edge
`r_a ≠ r_b` with `H r_a r_b = 0`, and ANY `s₁, s₂ : ℕ`, let
`A₀ := orderSplitAdjointPullback ctx r_a r_b 0 s₂` and `A₁ := orderSplitAdjointPullback ctx r_a r_b 1 s₂`.
Then UNCONDITIONALLY:
1. `A₁ = -A₀` (order-0 and order-1 adjoint pullbacks cancel at `s₁ = 0`),
2. `(C₀)^s₁ * A₀ * (C₀ᴴ)^s₁ = (C₁)^s₁ * A₀ * (C₁ᴴ)^s₁` for ALL `s₁ : ℕ`,
3. `A₀` **commutes with the relative clock** `((ctx.LA 1)ᴴ * ctx.LA 0) ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0)`! -/
theorem ctx_Dpow_Tadj_Dpow_order_split_commutant (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0) (s₂ : ℕ) :
    let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    let A0 : Matter := orderSplitAdjointPullback ctx r_a r_b 0 s₂
    let A1 : Matter := orderSplitAdjointPullback ctx r_a r_b 1 s₂
    A1 = -A0 ∧
    (∀ s₁ : ℕ, C0 ^ s₁ * A0 * (C0ᴴ) ^ s₁ = C1 ^ s₁ * A0 * (C1ᴴ) ^ s₁) ∧
    Commute (((ctx.LA 1)ᴴ * ctx.LA 0) ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0)) A0 := by
  let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  let Zs : Matter :=
    (ctx.LA r_a.1 ⊗ₖ ctx.LB r_a.1) ^ s₂ * ctx.ω.matrix *
      ((ctx.LA r_b.1 ⊗ₖ ctx.LB r_b.1)ᴴ) ^ s₂
  let A0 : Matter := orderSplitAdjointPullback ctx r_a r_b 0 s₂
  let A1 : Matter := orderSplitAdjointPullback ctx r_a r_b 1 s₂
  -- Helper: exact matter annihilation of `D^{s₁} * Tᴴ * D^{s₂}` on `E_{r_a, r_b}`:
  have hStep (s₁ : ℕ) :
      C0 ^ s₁ * A0 * (C0ᴴ) ^ s₁ + C1 ^ s₁ * A1 * (C1ᴴ) ^ s₁ = 0 := by
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let W : Gate B := D ^ s₁ * ctx.Tᴴ * D ^ s₂
    have hAnn : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single r_a r_b 1) * Wᴴ) = 0 :=
      ((ctx_strict_nonedge_unit_ann ctx H hH hk r_a r_b hne he).2.2 W
        (ctx_Dpow_Tadj_Dpow_mem ctx s₁ s₂)).1
    have hPT :
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single r_a r_b 1) * Wᴴ) =
          ∑ k : Label B, (ctx.LA k.1 ⊗ₖ ctx.LB k.1) ^ s₁ *
            ((matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k) *
            ((ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ) ^ s₁ := by
      rw [partialTraceRight_single_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matterBlock_Dpow_Tadj_Dpow ctx.T ctx.LA ctx.LB s₁ s₂ k r_a,
        matterBlock_Dpow_Tadj_Dpow ctx.T ctx.LA ctx.LB s₁ s₂ k r_b,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_pow, Matrix.conjTranspose_pow]
      simp only [Zs, Matrix.mul_assoc]
    rw [hPT] at hAnn
    -- Split `∑ k : Label B` by `k.1 = 0` vs `k.1 = 1`
    have hSplit :
        (∑ k : Label B, (ctx.LA k.1 ⊗ₖ ctx.LB k.1) ^ s₁ *
          ((matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k) *
          ((ctx.LA k.1 ⊗ₖ ctx.LB k.1)ᴴ) ^ s₁) =
        C0 ^ s₁ * A0 * (C0ᴴ) ^ s₁ + C1 ^ s₁ * A1 * (C1ᴴ) ^ s₁ := by
      have hDisj : Disjoint (Finset.univ.filter fun k : Label B => k.1 = 0)
          (Finset.univ.filter fun k : Label B => k.1 = 1) := by
        rw [Finset.disjoint_filter]
        intro k _ h0 h1
        exact (by decide : (0 : Qubit) ≠ 1) (h0.symm.trans h1)
      have hUnion : (Finset.univ.filter fun k : Label B => k.1 = 0) ∪
          (Finset.univ.filter fun k : Label B => k.1 = 1) = Finset.univ := by
        ext ⟨q, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases q
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [← hUnion, Finset.sum_union hDisj]
      congr 1
      · simp only [A0, orderSplitAdjointPullback, Zs, C0, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      · simp only [A1, orderSplitAdjointPullback, Zs, C1, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
    rwa [hSplit] at hAnn
  have hA1 : A1 = -A0 := by
    have h0 := hStep 0
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hPowEq (s₁ : ℕ) : C0 ^ s₁ * A0 * (C0ᴴ) ^ s₁ = C1 ^ s₁ * A0 * (C1ᴴ) ^ s₁ := by
    have hs := hStep s₁
    rw [hA1, Matrix.mul_neg, Matrix.neg_mul] at hs
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hs)
  refine ⟨hA1, hPowEq, ?_⟩
  -- At `s₁ = 1`: `C0 * A0 * C0ᴴ = C1 * A0 * C1ᴴ` ⇒ `(C1ᴴ * C0) * A0 = A0 * (C1ᴴ * C0)`!
  have h1 := hPowEq 1
  simp only [pow_one] at h1
  have hC0_unit : C0ᴴ * C0 = 1 := by
    have hA : (ctx.LA 0)ᴴ * ctx.LA 0 = 1 := (ctx.hLA_unit 0).1
    have hB : (ctx.LB 0)ᴴ * ctx.LB 0 = 1 := (ctx.hLB_unit 0).1
    simp only [C0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
      Matrix.one_kronecker_one]
  have hC1_unit : C1ᴴ * C1 = 1 := by
    have hA : (ctx.LA 1)ᴴ * ctx.LA 1 = 1 := (ctx.hLA_unit 1).1
    have hB : (ctx.LB 1)ᴴ * ctx.LB 1 = 1 := (ctx.hLB_unit 1).1
    simp only [C1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
      Matrix.one_kronecker_one]
  have hComm : (C1ᴴ * C0) * A0 = A0 * (C1ᴴ * C0) := by
    calc
      (C1ᴴ * C0) * A0
          = C1ᴴ * (C0 * A0 * C0ᴴ) * C0 := by
            simp only [Matrix.mul_assoc, hC0_unit, Matrix.mul_one]
      _ = C1ᴴ * (C1 * A0 * C1ᴴ) * C0 := by rw [h1]
      _ = (C1ᴴ * C1) * A0 * (C1ᴴ * C0) := by simp only [Matrix.mul_assoc]
      _ = A0 * (C1ᴴ * C0) := by rw [hC1_unit, Matrix.one_mul]
  have hRelEq : C1ᴴ * C0 = ((ctx.LA 1)ᴴ * ctx.LA 0) ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0) := by
    simp only [C1, C0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [← hRelEq]
  exact hComm

/-- **Scalar Clock-Orbit Commutant Obstruction (Uniform Arbitrary-`B` Generalization of Codex's
`W T_opp` Obstruction):**
If on some non-edge `r_a ≠ r_b` with `H r_a r_b = 0`, the adjoint matter pullback
`Z ↦ ∑_k T_{r_a, k}ᴴ Z T_{r_b, k}` acts as `c • Wᴴ * (P * Z - Z * P) * W` for some nonzero
`c : ℂ`, unitary `W : Matter`, and non-scalar matrix `P : Matter` (`∀ μ : ℂ, P ≠ μ • 1`),
AND the clock orbit `clockOrbitSpan ctx r_a.1 r_b.1` has scalar commutant, then `False`! -/
theorem ctx_false_of_nonedge_commutator_clockOrbit_scalar (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0)
    (c : ℂ) (hc : c ≠ 0) (W : Matter) (hWr : W * Wᴴ = 1)
    (P : Matter) (hP_nonscalar : ∀ μ : ℂ, P ≠ μ • (1 : Matter))
    (hPull : ∀ Z ∈ clockOrbitSpan ctx r_a.1 r_b.1,
      (∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k) =
        c • (Wᴴ * (P * Z - Z * P) * W))
    (hScalarComm : ∀ X : Matter,
      (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_b.1, Commute X Z) → ∃ μ : ℂ, X = μ • (1 : Matter)) :
    False := by
  have hPcomm : ∀ Z ∈ clockOrbitSpan ctx r_a.1 r_b.1, Commute P Z := by
    intro Z hZ
    have hZero := (ctx_Tadj_clockOrbit_span_ann ctx H hH hk r_a r_b hne he Z hZ).1
    rw [hPull Z hZ] at hZero
    have h1 : Wᴴ * (P * Z - Z * P) * W = 0 := (smul_eq_zero.mp hZero).resolve_left hc
    have h2 : P * Z - Z * P = 0 := by
      calc
        P * Z - Z * P = (W * Wᴴ) * (P * Z - Z * P) * (W * Wᴴ) := by
          rw [hWr, Matrix.one_mul, Matrix.mul_one]
        _ = W * (Wᴴ * (P * Z - Z * P) * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp h2
  obtain ⟨μ, hPeq⟩ := hScalarComm P hPcomm
  exact hP_nonscalar μ hPeq

omit [DecidableEq B] [Nonempty B] in
private lemma matterBlock_mul_eq (W₁ W₂ : Gate B) (r i : Label B) :
    matterBlock (W₁ * W₂) r i = ∑ m : Label B, matterBlock W₁ r m * matterBlock W₂ m i := by
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Exact `T²` Non-Edge Pullback Equations (Retaining All Intermediate Labels `m₁, m₂`):**
For ANY Strict B2 `QuantumContext B` (arbitrary non-factored `ctx.T`) and ANY non-edge
`r_a ≠ r_b` with `H r_a r_b = 0`:
1. Matter silence: `∑ r, (∑ m₁, T_{r, m₁} T_{m₁, r_a}) * ω * (∑ m₂, T_{r, m₂} T_{m₂, r_b})ᴴ = 0`,
2. Individual-label population silence: for every outcome label `r : Label B`,
   `tr((∑ m₁, T_{r, m₁} T_{m₁, r_a}) * ω * (∑ m₂, T_{r, m₂} T_{m₂, r_b})ᴴ) = 0`. -/
theorem ctx_T_sq_nonedge_explicit (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (he : H r_a r_b = 0) :
    (∑ r : Label B,
      (∑ m₁ : Label B, matterBlock ctx.T r m₁ * matterBlock ctx.T m₁ r_a) *
        ctx.ω.matrix *
      (∑ m₂ : Label B, matterBlock ctx.T r m₂ * matterBlock ctx.T m₂ r_b)ᴴ) = 0 ∧
    ∀ r : Label B,
      ((∑ m₁ : Label B, matterBlock ctx.T r m₁ * matterBlock ctx.T m₁ r_a) *
        ctx.ω.matrix *
      (∑ m₂ : Label B, matterBlock ctx.T r m₂ * matterBlock ctx.T m₂ r_b)ᴴ).trace = 0 := by
  let W : Gate B := ctx.T * ctx.T
  have hAnn := (ctx_strict_nonedge_unit_ann ctx H hH hk r_a r_b hne he).2.2 W (ctx_T_sq_mem ctx)
  constructor
  · have h1 := hAnn.1
    rw [partialTraceRight_single_eq] at h1
    simpa only [W, matterBlock_mul_eq] using h1
  · intro r
    have hHer : H r_b r_a = 0 := star_eq_zero.mp ((hH.apply r_a r_b).trans he)
    have hPop := ((ctx_strict_nonedge_unit_ann ctx H hH hk r_b r_a hne.symm hHer).2.2 W
      (ctx_T_sq_mem ctx)).2 r
    rw [population_block_trace] at hPop
    simpa only [W, matterBlock_mul_eq] using hPop

/-! ## Section 3: Unified No-Cross Factored + Non-Factored Consumer (`¬ GIE+`) -/

/-- **Unified Strict B2 No-Cross Master Consumer (`ROUTE-B2-R2-IGGI-NOCROSS-CLOCK-ORBIT-SIGNED-GRAM`):**
For ANY arbitrary finite nonempty bus `B = Fin rest` Strict B2 no-cross `IG`/`GI` model:
- **Factored Branch:** Every output-uniform factored terminal `matterBlock ctx.T r k = V r k • (Wout * U k)`
  is **unconditionally** refuted (`False`) by Module #104 `ctx_no_strict_nocross_of_output_uniform_factored_T`!
- **Non-Factored Branch:** Discharged into `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
  by ANY of four explicit exits:
  - **Exit NF1 (Uniform `11/1000` Mixed Gram):** Componentwise mixed Gram Cauchy–Schwarz bound
    at `δ = 11/1000` (wired directly via `shiftedMarginPencilComp_posSemidef_of_mixedGram_bound`
    into Module #104 `quantum_strict_b2_r2_iggi_nocross_not_gie_of_component_gramDom_margin`!).
  - **Exit NF2 (Weighted Component Mixed Gram):** Component-dependent mixed Gram bounds `δ_c ≥ 0`
    with `∑_c w_c δ_c ≤ 11/1000` on the actual native mediator density `ρ` (wired directly into
    `B2NativeR12ActiveClose.ctx_not_gie_of_weighted_component_ppt_shifts`!).
  - **Exit NF3a (Two-Sided Clock-Orbit Commutant Violation):** Some non-edge `H r_a r_b = 0` and
    step `s₂ : ℕ` whose order-0 adjoint pullback fails to commute with the relative clock `R_A ⊗ R_B`!
  - **Exit NF3b (Scalar Clock-Orbit Commutant Obstruction):** Some non-edge `H r_a r_b = 0`
    satisfying the scalar-commutant obstruction `ctx_false_of_nonedge_commutator_clockOrbit_scalar`!
  - **Exit NF3c (`T²` Non-Edge Population Violation):** Some non-edge `H r_a r_b = 0` and outcome
    `r` with nonzero `T²` individual-label population trace! -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_nonfactored_clockGram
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
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ( -- Branch 1: Output-uniform factored terminal (unconditionally closed!)
            (∃ (Wout : Matter) (_ : Woutᴴ * Wout = 1)
              (V : BusMat (Fin rest)) (_ : Vᴴ * V = 1) (_ : V * Vᴴ = 1)
              (U : Label (Fin rest) → Matter) (_ : ∀ k, (U k)ᴴ * U k = 1),
              ∀ r k, matterBlock ctx.T r k = V r k • (Wout * U k)) ∨
            -- Branch 2, Exit NF1: Uniform `11/1000` componentwise mixed-Gram bound
            (∀ c : GraphComp H hH,
              ∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
                ∀ (x : Label (Fin rest) → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
                  Complex.normSq (∑ idx : Label (Fin rest) × Path,
                    star (terminalAmp ctx U_A V_B 0 1 x idx) *
                      terminalAmp ctx U_A V_B 1 0 x idx) ≤
                  (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) +
                    (11 / 1000 : ℝ) * ∑ i : Label (Fin rest), Complex.normSq (x i)) *
                  (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) +
                    (11 / 1000 : ℝ) * ∑ i : Label (Fin rest), Complex.normSq (x i))) ∨
            -- Branch 2, Exit NF2: Weighted component mixed-Gram bounds on actual native density
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             ∃ (δ : GraphComp H hH → ℝ), (∀ c, 0 ≤ δ c) ∧
               (∀ c : GraphComp H hH, 0 < componentWeight H hH ρ c →
                 ∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
                   ∀ (x : Label (Fin rest) → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
                     Complex.normSq (∑ idx : Label (Fin rest) × Path,
                       star (terminalAmp ctx U_A V_B 0 1 x idx) *
                         terminalAmp ctx U_A V_B 1 0 x idx) ≤
                     (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) +
                       δ c * ∑ i : Label (Fin rest), Complex.normSq (x i)) *
                     (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) +
                       δ c * ∑ i : Label (Fin rest), Complex.normSq (x i))) ∧
               (∑ c : GraphComp H hH, componentWeight H hH ρ c * δ c ≤ 11 / 1000)) ∨
            -- Branch 2, Exit NF3a: Two-sided clock-orbit relative-clock non-commutation
            (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ H r_a r_b = 0 ∧
              ∃ s₂ : ℕ, ¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) ⊗ₖ ((ctx.LB 1)ᴴ * ctx.LB 0))
                (orderSplitAdjointPullback ctx r_a r_b 0 s₂)) ∨
            -- Branch 2, Exit NF3b: Scalar clock-orbit commutant obstruction
            (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ H r_a r_b = 0 ∧
              ∃ (c : ℂ) (_ : c ≠ 0) (W : Matter) (_ : W * Wᴴ = 1)
                (P : Matter) (_ : ∀ μ : ℂ, P ≠ μ • (1 : Matter)),
                (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_b.1,
                  (∑ k : Label (Fin rest), (matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k) =
                    c • (Wᴴ * (P * Z - Z * P) * W)) ∧
                (∀ X : Matter, (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_b.1, Commute X Z) →
                  ∃ μ : ℂ, X = μ • (1 : Matter))) ∨
            -- Branch 2, Exit NF3c: `T²` non-edge individual-label population violation
            (∃ (r_a r_b r : Label (Fin rest)), r_a ≠ r_b ∧ H r_a r_b = 0 ∧
              ((∑ m₁ : Label (Fin rest), matterBlock ctx.T r m₁ * matterBlock ctx.T m₁ r_a) *
                ctx.ω.matrix *
              (∑ m₂ : Label (Fin rest), matterBlock ctx.T r m₂ * matterBlock ctx.T m₂ r_b)ᴴ).trace ≠ 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hOrder, hω, hWord, hCirc, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hCross, hExit⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  rcases hExit with hFact | hNF1 | hNF2 | hNF3a | hNF3b | hNF3c
  · -- Branch 1: Output-uniform factored terminal → unconditional `False` via Module #104!
    obtain ⟨Wout, hWout, V, hVl, hVr, U, hU, hF⟩ := hFact
    exact False.elim (ctx_no_strict_nocross_of_output_uniform_factored_T ctx H hH hd hn hk hCross
      Wout hWout V hVl hVr U hU hF)
  · -- Exit NF1: Uniform `11/1000` mixed Gram bound (via weighted shifts with constant `δ c = 11/1000`!)
    let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
    have hBudget : ∑ c : GraphComp H hH, componentWeight H hH ρ c * (11 / 1000 : ℝ) ≤ 11 / 1000 := by
      rw [← Finset.sum_mul, sum_componentWeight H hH ρ, one_mul]
    exact ctx_not_gie_of_weighted_component_mixedGram_bounds m ctx H hH hd hn hk ρ hOut.symm
      (fun _ => 11 / 1000) (fun _ => by norm_num) (fun c _ => hNF1 c) hBudget
  · -- Exit NF2: Weighted component mixed Gram bounds on actual native density `ρ`!
    let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
    obtain ⟨δ, hδ, hMG, hBudget⟩ := hNF2
    exact ctx_not_gie_of_weighted_component_mixedGram_bounds m ctx H hH hd hn hk ρ hOut.symm
      δ hδ hMG hBudget
  · -- Exit NF3a: Two-sided clock-orbit relative-clock commutant contradiction!
    obtain ⟨r_a, r_b, hne, he, s₂, hNotComm⟩ := hNF3a
    exact False.elim (hNotComm (ctx_Dpow_Tadj_Dpow_order_split_commutant ctx H hH hk r_a r_b hne he s₂).2.2)
  · -- Exit NF3b: Scalar clock-orbit commutant contradiction!
    obtain ⟨r_a, r_b, hne, he, c, hc, W, hWr, P, hPns, hPull, hSc⟩ := hNF3b
    exact False.elim (ctx_false_of_nonedge_commutator_clockOrbit_scalar ctx H hH hk r_a r_b hne he
      c hc W hWr P hPns hPull hSc)
  · -- Exit NF3c: `T²` non-edge individual-label population contradiction!
    obtain ⟨r_a, r_b, r, hne, he, hNz⟩ := hNF3c
    exact False.elim (hNz ((ctx_T_sq_nonedge_explicit ctx H hH hk r_a r_b hne he).2 r))

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossClockGram

