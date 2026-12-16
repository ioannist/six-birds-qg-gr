import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossClockGram

/-!
# Whole Order-Resolved Signed Readout Algebra, Unconditional Label-Uniform `W T_opp` Closure,
and Exact Native-Margin Shifted-PPT Return for `V2.V.ROWS.Q.2.IGGI_NOCROSS`
(`ROUTE-B2-R2-IGGI-NOCROSS-SIGNED-ORDER-NATIVE-MARGIN`)

This module extends frozen Module #110 (`HeadlineShadowGQuantumB2NativeR2NoCrossClockGram.lean`)
with 100% arbitrary-finite-bus (`{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]`) uniform
theorems (zero edits to any frozen upstream module, zero fixture-specific Lean):

1. **Unconditional Arbitrary-`|B|` Closure of the ENTIRE Label-Uniform `W T_opp` Non-Factored
   Family (§1):**
   - `siteAProj` & `siteBProj`: rank-2 Site-A / Site-B orthogonal projectors (`Pᴴ = P`, `P² = P`,
     `tr(P) = 2`).
   - `projector_in_span_one_proj`: pure algebraic classification showing that any rank-2 projector
     `Q` (`Q² = Q`, `tr(Q) = 2`) lying in `span{1, P}` (`P² = P`, `tr(P) = 2`) MUST satisfy
     `Q = P ∨ Q = 1 - P`, and no rank-2 projector can be scalar (`Q = μ • 1 → False`).
   - `posSemidef_partialTranspose_of_commute_siteAProj` & `posSemidef_partialTranspose_of_commute_siteBProj`:
     every PSD two-qubit matrix commuting with `siteAProj u` (or `siteBProj v`) is block-diagonal
     in `{P, 1 - P}` with product-form PSD blocks, hence **EXACTLY PPT** (`(partialTranspose N).PosSemidef`).
   - `terminalMatter_labelUniformControl`: for ANY label-uniform `T = (W ⊗ I_M)(P ⊗ V₀ + (1-P) ⊗ V₁)`
     with unitary `V₀, V₁` and `Commute P ctx.ω.matrix`, proves
     `terminalMatter ctx ρ = ρ.trace • (W * ctx.ω.matrix * Wᴴ)` for EVERY mediator input `ρ`.
   - `labelUniformControl_adjoint_pullback_commute_clockOrbit`: from ANY same-order non-edge
     `r_a ≠ r_b`, `r_a.1 = r_b.1`, `H r_a r_b = 0` with `(V₁ * V₀ᴴ) r_b r_a ≠ 0` (or
     `(V₀ * V₁ᴴ) r_b r_a ≠ 0`), proves `∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute (W * P * Wᴴ) Z`.
   - `labelUniform_WT_opp_false_of_scalar_commutant`, `labelUniform_WT_opp_not_gie_of_span_commutant_A`,
     and `labelUniform_WT_opp_not_gie_of_span_commutant_B`: **100% unconditional closure** of the
     ENTIRE label-uniform `W T_opp` family (arbitrary entangling matter unitary `W`!) under BOTH
     scalar-commutant clocks (`False`) AND `L_{A,0} = Z` / `L_{B,0} = Z` degenerate clocks
     (commutant `≤ span{1, P}` ⇒ `W P Wᴴ ∈ {P, 1 - P}` ⇒ exact PPT ⇒ `¬ GIE+`).

2. **Whole Order-Resolved Signed Readout Algebra `F_q^W(X)` Across ALL Finite Nonempty `B` (§2):**
   - `orderResolvedReadout ctx W X q`: sum of output matter blocks `(W (ω ⊗ X) Wᴴ)_{r, r}` over
     physical output order `r.1 = q`.
   - `orderContrastCommutant ctx` & `orderContrastCommutant16 ctx`: traceless commutant of
     `{(C₁ᴴ)^s C₀^s | s : ℕ}` vs `s : Fin 16`.
   - `orderContrastCommutant_eq_fin16` & `orderSum_vanish_iff_fin32_and_commutant16`: exact
     finite-dimensional stabilization (`s < 16` on `M₄(ℂ)`, `s < 32` on `M₄(ℂ) ⊕ M₄(ℂ)`).
   - `ctx_orderResolvedReadout_laws`: proves unconditionally for EVERY `W ∈ ctx.G` and EVERY
     strict-kernel input `X` (`InQuantumShadowKernel ctx.ω.matrix ctx.T X`):
     (i) `F₁^W(X) = -F₀^W(X)`, (ii) `tr(F₀^W(X)) = 0`, (iii) `C₀^s F₀^W(X) (C₀ᴴ)^s = C₁^s F₀^W(X) (C₁ᴴ)^s`,
     (iv) `F₀^W(X) ∈ orderContrastCommutant ctx` (`= orderContrastCommutant16 ctx`),
     (v) negative-power commutant `Commute (C₁^s (C₀ᴴ)^s) (F₀^W(X))`, and
     (vi) individual-label population trace vanishing `(W (ω ⊗ X) Wᴴ)_{r, r}.trace = 0`.
   - `ctx_orderResolvedReadout_signed_letter_step`: automatic propagation through every signed
     letter `g ∈ ctx.G`, `gᴴ`, `D^s`, and `localCircuit` word.

3. **Exact Bidirectional NF2 Mixed-Gram ↔ Component Shifted-PT Equivalence, Direct Native `ρ`
   Shifted-PPT Consumer, and Unified Consumer (§3):**
   - `shiftedMarginPencilComp_posSemidef_iff_mixedGram_bound`: proves BOTH directions of the
     `δ`-shifted component pencil ↔ mixed-Gram Cauchy–Schwarz bound, confirming that
     `η_c = sup_{‖x‖=1, supp x ⊆ c} [-λ_min(Φ(x xᴴ)^Γ)]_+` is literally the least shift allowed by NF2.
   - `ctx_not_gie_of_direct_rho_ppt_shift`: direct native `ρ` shifted-PPT consumer at `ε = 11/1000`
     returning `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` via
     `two_qubit_negativity_le_ppt_shift`.
   - `quantum_strict_b2_r2_iggi_nocross_signedOrder_not_gie`: unified consumer integrating factored
     terminals (Module #104), the ENTIRE label-uniform `W T_opp` family (IG & GI, std & degenerate
     clocks), order-resolved signed readout contradictions, weighted NF2 `η_c` budgets, and direct
     native `ρ` shifted-PPT returns.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder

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
open HeadlineShadowGQuantumB2NativeR2NoCrossClockGram

open private matterBlock terminalMatter_positive terminalMatter_trace
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_sum_eq_add (f : Qubit → ℂ) :
    (∑ q : Qubit, f q) = f 0 + f 1 := by
  have hU : (Finset.univ : Finset Qubit) = {0, 1} := by decide
  rw [hU, Finset.sum_pair (by decide : (0 : Qubit) ≠ 1)]

/-! ## Section 1: Unconditional Arbitrary-`|B|` Closure of the Entire Label-Uniform `W T_opp` Family -/

/-- Rank-2 orthogonal projector `|u⟩⟨u|_A ⊗ I_B` on two-qubit matter space. -/
def siteAProj (u : Qubit → ℂ) : Matter :=
  Matrix.vecMulVec u (star u) ⊗ₖ (1 : QMat)

/-- Rank-2 orthogonal projector `I_A ⊗ |v⟩⟨v|_B` on two-qubit matter space. -/
def siteBProj (v : Qubit → ℂ) : Matter :=
  (1 : QMat) ⊗ₖ Matrix.vecMulVec v (star v)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteAProj_isHermitian (u : Qubit → ℂ) : (siteAProj u).IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [siteAProj, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, star_mul', star_star]
  by_cases hb : b2 = b1
  · subst hb; simp [mul_comm]
  · simp [hb, Ne.symm hb]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteAProj_idem (u : Qubit → ℂ) (hu : ∑ a : Qubit, star (u a) * u a = 1) :
    siteAProj u * siteAProj u = siteAProj u := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [siteAProj, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply]
  have hInner (a : Qubit) :
      (∑ b : Qubit, u a1 * star (u a) * (if b1 = b then (1 : ℂ) else 0) *
        (u a * star (u a2) * (if b = b2 then 1 else 0))) =
      (u a1 * star (u a2) * (if b1 = b2 then 1 else 0)) * (star (u a) * u a) := by
    rw [Finset.sum_eq_single b1]
    · by_cases hb : b1 = b2
      · subst hb; simp; ring
      · simp [hb]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [hInner, ← Finset.mul_sum, hu, mul_one]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteAProj_trace (u : Qubit → ℂ) (hu : ∑ a : Qubit, star (u a) * u a = 1) :
    (siteAProj u).trace = 2 := by
  simp only [siteAProj, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply,
    ↓reduceIte, mul_one]
  have hB (a : Qubit) : (∑ _b : Qubit, u a * star (u a)) = 2 * (star (u a) * u a) := by
    rw [qubit_sum_eq_add]; ring
  simp_rw [hB, ← Finset.mul_sum, hu, mul_one]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteBProj_isHermitian (v : Qubit → ℂ) : (siteBProj v).IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [siteBProj, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, star_mul', star_star]
  by_cases ha : a2 = a1
  · subst ha; simp [mul_comm]
  · simp [ha, Ne.symm ha]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteBProj_idem (v : Qubit → ℂ) (hv : ∑ b : Qubit, star (v b) * v b = 1) :
    siteBProj v * siteBProj v = siteBProj v := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [siteBProj, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a1]
  · simp only [↓reduceIte, one_mul]
    by_cases ha : a1 = a2
    · subst ha
      simp only [↓reduceIte, one_mul]
      have hB : (∑ b : Qubit, v b1 * star (v b) * (v b * star (v b2))) =
          (v b1 * star (v b2)) * (∑ b : Qubit, star (v b) * v b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hB, hv, mul_one]
    · simp [ha]
  · intro a _ ha; simp [Ne.symm ha]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem siteBProj_trace (v : Qubit → ℂ) (hv : ∑ b : Qubit, star (v b) * v b = 1) :
    (siteBProj v).trace = 2 := by
  simp only [siteBProj, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply,
    ↓reduceIte, one_mul]
  rw [Finset.sum_comm]
  have hA (b : Qubit) : (∑ _a : Qubit, v b * star (v b)) = 2 * (star (v b) * v b) := by
    rw [qubit_sum_eq_add]; ring
  simp_rw [hA, ← Finset.mul_sum, hv, mul_one]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma trace_one_matter : (1 : Matter).trace = 4 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **No Rank-2 Projector Is Scalar:** If `Q² = Q` and `tr(Q) = 2`, then `Q ≠ μ • 1` for all `μ : ℂ`. -/
theorem rank2_projector_ne_scalar (Q : Matter) (hQ2 : Q * Q = Q) (hQtr : Q.trace = 2) (μ : ℂ) :
    Q ≠ μ • (1 : Matter) := by
  intro hEq
  have h1 : (μ * μ - μ) • (1 : Matter) = 0 := by
    rw [sub_smul, sub_eq_zero, ← smul_smul]
    calc
      μ • (μ • (1 : Matter)) = (μ • (1 : Matter)) * (μ • (1 : Matter)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      _ = Q * Q := by rw [← hEq]
      _ = Q := hQ2
      _ = μ • (1 : Matter) := hEq
  have h00 := congrFun (congrFun h1 (0, 0)) (0, 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h00
  have hTr : (μ • (1 : Matter)).trace = 4 * μ := by
    rw [Matrix.trace_smul, smul_eq_mul, trace_one_matter]; ring
  rw [hEq, hTr] at hQtr
  have hFac : μ * (μ - 1) = 0 := by linear_combination h00
  rcases mul_eq_zero.mp hFac with rfl | h1'
  · norm_num at hQtr
  · have hμ : μ = 1 := sub_eq_zero.mp h1'
    rw [hμ] at hQtr; norm_num at hQtr

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Exact Classification of Rank-2 Projectors Inside `span{1, P}`:**
If `P, Q : Matter` satisfy `P² = P`, `Q² = Q`, `tr(P) = 2`, `tr(Q) = 2`, and `Q = c₀ • 1 + c₁ • P`,
then `Q = P ∨ Q = 1 - P`! (Covers Codex's `L_{A,0} = Z` degenerate clock-orbit commutant.) -/
theorem projector_in_span_one_proj (P Q : Matter) (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hPtr : P.trace = 2) (hQtr : Q.trace = 2) (c₀ c₁ : ℂ)
    (hSpan : Q = c₀ • (1 : Matter) + c₁ • P) :
    Q = P ∨ Q = (1 : Matter) - P := by
  have hPne0 : P ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
  have h1mPne0 : (1 : Matter) - P ≠ 0 := by
    intro h0
    have hEq : P = 1 := (sub_eq_zero.mp h0).symm
    rw [hEq, trace_one_matter] at hPtr; norm_num at hPtr
  -- Multiply `Q * Q = Q` on the left by `P`:
  have hPQ : P * Q = (c₀ + c₁) • P := by
    rw [hSpan, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hP2, add_smul]
  have hPQQ : P * (Q * Q) = ((c₀ + c₁) * (c₀ + c₁)) • P := by
    rw [← Matrix.mul_assoc, hPQ, Matrix.smul_mul, hPQ, smul_smul]
  have hS1 : ((c₀ + c₁) * (c₀ + c₁) - (c₀ + c₁)) • P = 0 := by
    rw [sub_smul, sub_eq_zero, ← hPQQ, hQ2, hPQ]
  have hSum01 : c₀ + c₁ = 0 ∨ c₀ + c₁ = 1 := by
    have hCoef : (c₀ + c₁) * (c₀ + c₁) - (c₀ + c₁) = 0 := (smul_eq_zero.mp hS1).resolve_right hPne0
    have hFac : (c₀ + c₁) * ((c₀ + c₁) - 1) = 0 := by linear_combination hCoef
    rcases mul_eq_zero.mp hFac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Multiply `Q * Q = Q` on the left by `(1 - P)`:
  have h1mPQ : ((1 : Matter) - P) * Q = c₀ • ((1 : Matter) - P) := by
    rw [hSpan, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.one_mul, hP2, sub_self, smul_zero, add_zero]
  have h1mPQQ : ((1 : Matter) - P) * (Q * Q) = (c₀ * c₀) • ((1 : Matter) - P) := by
    rw [← Matrix.mul_assoc, h1mPQ, Matrix.smul_mul, h1mPQ, smul_smul]
  have hS0 : (c₀ * c₀ - c₀) • ((1 : Matter) - P) = 0 := by
    rw [sub_smul, sub_eq_zero, ← h1mPQQ, hQ2, h1mPQ]
  have hc001 : c₀ = 0 ∨ c₀ = 1 := by
    have hCoef : c₀ * c₀ - c₀ = 0 := (smul_eq_zero.mp hS0).resolve_right h1mPne0
    have hFac : c₀ * (c₀ - 1) = 0 := by linear_combination hCoef
    rcases mul_eq_zero.mp hFac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Trace gives `2 = 4 * c₀ + 2 * c₁ = 2 * c₀ + 2 * (c₀ + c₁)`:
  have hTrEq : (2 : ℂ) = 2 * c₀ + 2 * (c₀ + c₁) := by
    calc
      (2 : ℂ) = Q.trace := hQtr.symm
      _ = (c₀ • (1 : Matter) + c₁ • P).trace := by rw [hSpan]
      _ = c₀ * 4 + c₁ * 2 := by
            rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
              trace_one_matter, hPtr, smul_eq_mul, smul_eq_mul]
      _ = 2 * c₀ + 2 * (c₀ + c₁) := by ring
  rcases hc001 with rfl | rfl <;> rcases hSum01 with hS | hS
  · rw [hS] at hTrEq; norm_num at hTrEq
  · left
    have hc1 : c₁ = 1 := by linear_combination hS
    rw [hc1, zero_smul, zero_add, one_smul] at hSpan
    exact hSpan
  · right
    have hc1 : c₁ = -1 := by linear_combination hS
    rw [hc1, one_smul, neg_one_smul, ← sub_eq_add_neg] at hSpan
    exact hSpan
  · rw [hS] at hTrEq; norm_num at hTrEq

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any PSD two-qubit matrix `N` in the range of `siteAProj u` (`P N P = N`) is of product form
`|u⟩⟨u|_A ⊗ σ_B` with `σ_B ⪰ 0`, hence **EXACTLY PPT**! -/
theorem posSemidef_partialTranspose_of_siteAProj_range (u : Qubit → ℂ) (N : Matter)
    (hN : N.PosSemidef) (hRange : siteAProj u * N * siteAProj u = N) :
    (Classification.partialTranspose N).PosSemidef := by
  let σ : QMat := fun b1 b2 => ∑ a1 : Qubit, ∑ a2 : Qubit, star (u a1) * N (a1, b1) (a2, b2) * u a2
  have hNeq : N = Matrix.vecMulVec u (star u) ⊗ₖ σ := by
    rw [← hRange]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, siteAProj, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, σ]
    simp only [qubit_sum_eq_add]
    fin_cases b1 <;> fin_cases b2 <;> simp <;> ring
  have hσPos : σ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · ext b1 b2
      simp only [Matrix.conjTranspose_apply, σ, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      have hNh : star (N (a2, b2) (a1, b1)) = N (a1, b1) (a2, b2) :=
        congrFun (congrFun hN.isHermitian.eq (a1, b1)) (a2, b2)
      rw [hNh]; ring
    · let w : Path → ℂ := fun p => u p.1 * z p.2
      have hQuad : star z ⬝ᵥ σ.mulVec z = star w ⬝ᵥ N.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, w, σ,
          star_mul', qubit_sum_eq_add]
        ring
      rw [hQuad]
      exact hN.dotProduct_mulVec_nonneg w
  have hPT : Classification.partialTranspose N = Matrix.vecMulVec u (star u) ⊗ₖ σᵀ := by
    rw [hNeq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hPT, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.transpose_apply, star_mul', star_star]
    have hσh : star (σ b1 b2) = σ b2 b1 := congrFun (congrFun hσPos.isHermitian.eq b2) b1
    rw [hσh]; ring
  · let v : Qubit → ℂ := fun b => ∑ a : Qubit, star (u a) * x (a, b)
    have hQuad : star x ⬝ᵥ (Matrix.vecMulVec u (star u) ⊗ₖ σᵀ).mulVec x =
        star (star v) ⬝ᵥ σ.mulVec (star v) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Matrix.transpose_apply, Pi.star_apply, v, qubit_sum_eq_add]
      simp only [star_add, star_mul', star_star]
      ring
    rw [hQuad]
    exact hσPos.dotProduct_mulVec_nonneg (star v)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Complement projector identity: `1 - siteAProj u = siteAProj u⊥` for any unit `u : Qubit → ℂ`. -/
theorem one_sub_siteAProj_eq (u : Qubit → ℂ) (hu : ∑ a : Qubit, star (u a) * u a = 1) :
    (1 : Matter) - siteAProj u = siteAProj (fun a => if a = 0 then -star (u 1) else star (u 0)) := by
  rw [qubit_sum_eq_add] at hu
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sub_apply, Matrix.one_apply, siteAProj, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hb : b1 = b2
  · subst hb
    simp only [↓reduceIte, mul_one, Prod.mk.injEq, and_true]
    match a1, a2 with
    | 0, 0 => simp only [↓reduceIte, star_neg, star_star]; linear_combination -hu
    | 0, 1 => simp only [↓reduceIte, (by decide : (0 : Qubit) ≠ 1), (by decide : (1 : Qubit) ≠ 0), star_star]; ring
    | 1, 0 => simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_neg, star_star]; ring
    | 1, 1 => simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_star]; linear_combination -hu
  · simp [hb]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Every PSD Matrix Commuting with `siteAProj u` Is EXACTLY PPT!** -/
theorem posSemidef_partialTranspose_of_commute_siteAProj (u : Qubit → ℂ)
    (hu : ∑ a : Qubit, star (u a) * u a = 1) (N : Matter) (hN : N.PosSemidef)
    (hComm : Commute (siteAProj u) N) :
    (Classification.partialTranspose N).PosSemidef := by
  let P := siteAProj u
  have hPh : Pᴴ = P := (siteAProj_isHermitian u).eq
  have hP2 : P * P = P := siteAProj_idem u hu
  have h1mPh : ((1 : Matter) - P)ᴴ = (1 : Matter) - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have h1mP2 : ((1 : Matter) - P) * ((1 : Matter) - P) = (1 : Matter) - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP2]
    abel
  have hDecomp : N = P * N * P + ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
    have hPN : P * N * P = P * N := by rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, hP2]
    have h1mPN : ((1 : Matter) - P) * N * ((1 : Matter) - P) = ((1 : Matter) - P) * N := by
      have hC1 : Commute ((1 : Matter) - P) N := by
        change ((1 : Matter) - P) * N = N * ((1 : Matter) - P)
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hComm.eq]
      rw [Matrix.mul_assoc, ← hC1.eq, ← Matrix.mul_assoc, h1mP2]
    rw [hPN, h1mPN, Matrix.sub_mul, Matrix.one_mul]; abel
  have hPos0 : (P * N * P).PosSemidef := by
    have h := hN.mul_mul_conjTranspose_same P; rwa [hPh] at h
  have hPos1 : (((1 : Matter) - P) * N * ((1 : Matter) - P)).PosSemidef := by
    have h := hN.mul_mul_conjTranspose_same ((1 : Matter) - P); rwa [h1mPh] at h
  have hR0 : P * (P * N * P) * P = P * N * P := by
    calc
      P * (P * N * P) * P = (P * P) * N * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * N * P := by rw [hP2]
  have hR1 : ((1 : Matter) - P) * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * ((1 : Matter) - P) =
      ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
    calc
      ((1 : Matter) - P) * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * ((1 : Matter) - P)
          = (((1 : Matter) - P) * ((1 : Matter) - P)) * N * (((1 : Matter) - P) * ((1 : Matter) - P)) := by
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matter) - P) * N * ((1 : Matter) - P) := by rw [h1mP2]
  have hPT0 : (Classification.partialTranspose (P * N * P)).PosSemidef :=
    posSemidef_partialTranspose_of_siteAProj_range u (P * N * P) hPos0 hR0
  have hPT1 : (Classification.partialTranspose (((1 : Matter) - P) * N * ((1 : Matter) - P))).PosSemidef := by
    let uPerp : Qubit → ℂ := fun a => if a = 0 then -star (u 1) else star (u 0)
    have hEqP : (1 : Matter) - P = siteAProj uPerp := one_sub_siteAProj_eq u hu
    have hR1' : siteAProj uPerp * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * siteAProj uPerp =
        ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
      rw [← hEqP]; exact hR1
    exact posSemidef_partialTranspose_of_siteAProj_range uPerp _ hPos1 hR1'
  have hPTadd : Classification.partialTranspose N =
      Classification.partialTranspose (P * N * P) +
      Classification.partialTranspose (((1 : Matter) - P) * N * ((1 : Matter) - P)) := by
    conv_lhs => rw [hDecomp]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose]
  rw [hPTadd]
  exact hPT0.add hPT1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any PSD two-qubit matrix `N` in the range of `siteBProj v` (`P N P = N`) is of product form
`σ_A ⊗ |v⟩⟨v|_B` with `σ_A ⪰ 0`, hence **EXACTLY PPT**! -/
theorem posSemidef_partialTranspose_of_siteBProj_range (v : Qubit → ℂ) (N : Matter)
    (hN : N.PosSemidef) (hRange : siteBProj v * N * siteBProj v = N) :
    (Classification.partialTranspose N).PosSemidef := by
  let σ : QMat := fun a1 a2 => ∑ b1 : Qubit, ∑ b2 : Qubit, star (v b1) * N (a1, b1) (a2, b2) * v b2
  have hNeq : N = σ ⊗ₖ Matrix.vecMulVec v (star v) := by
    rw [← hRange]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, siteBProj, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, σ]
    simp only [qubit_sum_eq_add]
    fin_cases a1 <;> fin_cases a2 <;> simp <;> ring
  have hσPos : σ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · ext a1 a2
      simp only [Matrix.conjTranspose_apply, σ, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
      have hNh : star (N (a2, b2) (a1, b1)) = N (a1, b1) (a2, b2) :=
        congrFun (congrFun hN.isHermitian.eq (a1, b1)) (a2, b2)
      rw [hNh]; ring
    · let w : Path → ℂ := fun p => z p.1 * v p.2
      have hQuad : star z ⬝ᵥ σ.mulVec z = star w ⬝ᵥ N.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, w, σ,
          star_mul', qubit_sum_eq_add]
        ring
      rw [hQuad]
      exact hN.dotProduct_mulVec_nonneg w
  have hPT : Classification.partialTranspose N = σ ⊗ₖ Matrix.vecMulVec (star v) v := by
    rw [hNeq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    ring
  rw [hPT, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', star_star]
    have hσh : star (σ a2 a1) = σ a1 a2 := congrFun (congrFun hσPos.isHermitian.eq a1) a2
    rw [hσh]; ring
  · let w : Qubit → ℂ := fun a => ∑ b : Qubit, v b * x (a, b)
    have hQuad : star x ⬝ᵥ (σ ⊗ₖ Matrix.vecMulVec (star v) v).mulVec x =
        star w ⬝ᵥ σ.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, w, qubit_sum_eq_add]
      simp only [star_add, star_mul']
      ring
    rw [hQuad]
    exact hσPos.dotProduct_mulVec_nonneg w

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem one_sub_siteBProj_eq (v : Qubit → ℂ) (hv : ∑ b : Qubit, star (v b) * v b = 1) :
    (1 : Matter) - siteBProj v = siteBProj (fun b => if b = 0 then -star (v 1) else star (v 0)) := by
  rw [qubit_sum_eq_add] at hv
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sub_apply, Matrix.one_apply, siteBProj, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases ha : a1 = a2
  · subst ha
    simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
    match b1, b2 with
    | 0, 0 => simp only [↓reduceIte, star_neg, star_star]; linear_combination -hv
    | 0, 1 => simp only [↓reduceIte, (by decide : (0 : Qubit) ≠ 1), (by decide : (1 : Qubit) ≠ 0), star_star]; ring
    | 1, 0 => simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_neg, star_star]; ring
    | 1, 1 => simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_star]; linear_combination -hv
  · simp [ha]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Every PSD Matrix Commuting with `siteBProj v` Is EXACTLY PPT! (Site-B GI Mirror)** -/
theorem posSemidef_partialTranspose_of_commute_siteBProj (v : Qubit → ℂ)
    (hv : ∑ b : Qubit, star (v b) * v b = 1) (N : Matter) (hN : N.PosSemidef)
    (hComm : Commute (siteBProj v) N) :
    (Classification.partialTranspose N).PosSemidef := by
  let P := siteBProj v
  have hPh : Pᴴ = P := (siteBProj_isHermitian v).eq
  have hP2 : P * P = P := siteBProj_idem v hv
  have h1mPh : ((1 : Matter) - P)ᴴ = (1 : Matter) - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have h1mP2 : ((1 : Matter) - P) * ((1 : Matter) - P) = (1 : Matter) - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP2]
    abel
  have hDecomp : N = P * N * P + ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
    have hPN : P * N * P = P * N := by rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, hP2]
    have h1mPN : ((1 : Matter) - P) * N * ((1 : Matter) - P) = ((1 : Matter) - P) * N := by
      have hC1 : Commute ((1 : Matter) - P) N := by
        change ((1 : Matter) - P) * N = N * ((1 : Matter) - P)
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hComm.eq]
      rw [Matrix.mul_assoc, ← hC1.eq, ← Matrix.mul_assoc, h1mP2]
    rw [hPN, h1mPN, Matrix.sub_mul, Matrix.one_mul]; abel
  have hPos0 : (P * N * P).PosSemidef := by
    have h := hN.mul_mul_conjTranspose_same P; rwa [hPh] at h
  have hPos1 : (((1 : Matter) - P) * N * ((1 : Matter) - P)).PosSemidef := by
    have h := hN.mul_mul_conjTranspose_same ((1 : Matter) - P); rwa [h1mPh] at h
  have hR0 : P * (P * N * P) * P = P * N * P := by
    calc
      P * (P * N * P) * P = (P * P) * N * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * N * P := by rw [hP2]
  have hR1 : ((1 : Matter) - P) * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * ((1 : Matter) - P) =
      ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
    calc
      ((1 : Matter) - P) * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * ((1 : Matter) - P)
          = (((1 : Matter) - P) * ((1 : Matter) - P)) * N * (((1 : Matter) - P) * ((1 : Matter) - P)) := by
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matter) - P) * N * ((1 : Matter) - P) := by rw [h1mP2]
  have hPT0 : (Classification.partialTranspose (P * N * P)).PosSemidef :=
    posSemidef_partialTranspose_of_siteBProj_range v (P * N * P) hPos0 hR0
  have hPT1 : (Classification.partialTranspose (((1 : Matter) - P) * N * ((1 : Matter) - P))).PosSemidef := by
    let vPerp : Qubit → ℂ := fun b => if b = 0 then -star (v 1) else star (v 0)
    have hEqP : (1 : Matter) - P = siteBProj vPerp := one_sub_siteBProj_eq v hv
    have hR1' : siteBProj vPerp * (((1 : Matter) - P) * N * ((1 : Matter) - P)) * siteBProj vPerp =
        ((1 : Matter) - P) * N * ((1 : Matter) - P) := by
      rw [← hEqP]; exact hR1
    exact posSemidef_partialTranspose_of_siteBProj_range vPerp _ hPos1 hR1'
  have hPTadd : Classification.partialTranspose N =
      Classification.partialTranspose (P * N * P) +
      Classification.partialTranspose (((1 : Matter) - P) * N * ((1 : Matter) - P)) := by
    conv_lhs => rw [hDecomp]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose]
  rw [hPTadd]
  exact hPT0.add hPT1

/-- **Label-Uniform `W T_opp` Family:**
`T = (W ⊗ I_M) * (P ⊗ V₀ + (1 - P) ⊗ V₁)`, i.e., `T_{r, k} = W * (V₀ r k • P + V₁ r k • (1 - P))`
for an arbitrary two-qubit matter unitary `W` and arbitrary mediator unitaries `V₀, V₁`. -/
def IsLabelUniformControl (T : Gate B) (W P : Matter) (V₀ V₁ : BusMat B) : Prop :=
  ∀ r k : Label B, matterBlock T r k = W * (V₀ r k • P + V₁ r k • ((1 : Matter) - P))

/-- **Exact Mediator-Independence of Label-Uniform `W T_opp`:**
Whenever `ctx.T` is label-uniform `W * (P ⊗ V₀ + (1 - P) ⊗ V₁)` with `P` an orthogonal projector
commuting with `ctx.ω.matrix` and `V₀, V₁` isometric (`V₀ᴴ V₀ = 1`, `V₁ᴴ V₁ = 1`),
`terminalMatter ctx ρ = ρ.trace • (W * ctx.ω.matrix * Wᴴ)` for EVERY mediator matrix `ρ`! -/
theorem terminalMatter_labelUniformControl (ctx : QuantumContext B) (W P : Matter)
    (V₀ V₁ : BusMat B) (hLU : IsLabelUniformControl ctx.T W P V₀ V₁)
    (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hV0 : V₀ᴴ * V₀ = 1) (hV1 : V₁ᴴ * V₁ = 1)
    (hComm : Commute P ctx.ω.matrix) (ρ : BusMat B) :
    terminalMatter ctx ρ = ρ.trace • (W * ctx.ω.matrix * Wᴴ) := by
  have h1mPh : ((1 : Matter) - P)ᴴ = (1 : Matter) - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hP1mP : P * ((1 : Matter) - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have h1mPP : ((1 : Matter) - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  have hPω1mP : P * ctx.ω.matrix * ((1 : Matter) - P) = 0 := by
    rw [hComm.eq, Matrix.mul_assoc, hP1mP, Matrix.mul_zero]
  have h1mPωP : ((1 : Matter) - P) * ctx.ω.matrix * P = 0 := by
    rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, h1mPP, Matrix.zero_mul]
  have hωSplit : P * ctx.ω.matrix * P + ((1 : Matter) - P) * ctx.ω.matrix * ((1 : Matter) - P) =
      ctx.ω.matrix := by
    have h1 : P * ctx.ω.matrix * P = P * ctx.ω.matrix := by
      rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, hP2]
    have h2 : ((1 : Matter) - P) * ctx.ω.matrix * ((1 : Matter) - P) =
        ((1 : Matter) - P) * ctx.ω.matrix := by
      have hC1 : Commute ((1 : Matter) - P) ctx.ω.matrix := by
        change ((1 : Matter) - P) * ctx.ω.matrix = ctx.ω.matrix * ((1 : Matter) - P)
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hComm.eq]
      have h1mP2 : ((1 : Matter) - P) * ((1 : Matter) - P) = (1 : Matter) - P := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hP2]; abel
      rw [Matrix.mul_assoc, ← hC1.eq, ← Matrix.mul_assoc, h1mP2]
    rw [h1, h2, Matrix.sub_mul, Matrix.one_mul]; abel
  -- Expand `terminalMatter ctx ρ` as `∑ r, ∑ k, ∑ l, ρ k l • (T_{r,k} ω T_{r,l}ᴴ)`:
  have hExpand : terminalMatter ctx ρ =
      ∑ r : Label B, ∑ k : Label B, ∑ l : Label B,
        ρ k l • (matterBlock ctx.T r k * ctx.ω.matrix * (matterBlock ctx.T r l)ᴴ) := by
    ext p q
    simp only [terminalMatter, partialTraceRight, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      matterBlock, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    trans ∑ u : Path, ∑ l : Label B, ∑ k : Label B, ∑ v : Path,
        ρ k l * (ctx.T (p, r) (v, k) * ctx.ω.matrix v u * star (ctx.T (q, r) (u, l)))
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    · trans ∑ k : Label B, ∑ l : Label B, ∑ u : Path, ∑ v : Path,
          ρ k l * (ctx.T (p, r) (v, k) * ctx.ω.matrix v u * star (ctx.T (q, r) (u, l)))
      · trans ∑ l : Label B, ∑ u : Path, ∑ k : Label B, ∑ v : Path,
            ρ k l * (ctx.T (p, r) (v, k) * ctx.ω.matrix v u * star (ctx.T (q, r) (u, l)))
        · exact Finset.sum_comm
        · trans ∑ l : Label B, ∑ k : Label B, ∑ u : Path, ∑ v : Path,
              ρ k l * (ctx.T (p, r) (v, k) * ctx.ω.matrix v u * star (ctx.T (q, r) (u, l)))
          · refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
          · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
  have hTerm (r k l : Label B) :
      matterBlock ctx.T r k * ctx.ω.matrix * (matterBlock ctx.T r l)ᴴ =
      (V₀ r k * star (V₀ r l)) • (W * (P * ctx.ω.matrix * P) * Wᴴ) +
      (V₁ r k * star (V₁ r l)) • (W * (((1 : Matter) - P) * ctx.ω.matrix * ((1 : Matter) - P)) * Wᴴ) := by
    rw [hLU r k, hLU r l, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hPh, h1mPh]
    have hMid :
        (V₀ r k • P + V₁ r k • ((1 : Matter) - P)) * ctx.ω.matrix *
          (star (V₀ r l) • P + star (V₁ r l) • ((1 : Matter) - P)) =
        (V₀ r k * star (V₀ r l)) • (P * ctx.ω.matrix * P) +
        (V₁ r k * star (V₁ r l)) • (((1 : Matter) - P) * ctx.ω.matrix * ((1 : Matter) - P)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hPω1mP, h1mPωP, smul_zero, add_zero, zero_add, mul_comm]
    calc
      W * (V₀ r k • P + V₁ r k • ((1 : Matter) - P)) * ctx.ω.matrix *
          ((star (V₀ r l) • P + star (V₁ r l) • ((1 : Matter) - P)) * Wᴴ)
          = W * ((V₀ r k • P + V₁ r k • ((1 : Matter) - P)) * ctx.ω.matrix *
              (star (V₀ r l) • P + star (V₁ r l) • ((1 : Matter) - P))) * Wᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMid, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul]
  rw [hExpand]
  simp_rw [hTerm, smul_add, smul_smul, Finset.sum_add_distrib]
  have hPull (V : BusMat B) (hV : Vᴴ * V = 1) (M : Matter) :
      (∑ r : Label B, ∑ k : Label B, ∑ l : Label B, (ρ k l * (V r k * star (V r l))) • M) =
      ρ.trace • M := by
    have h1 : (∑ r : Label B, ∑ k : Label B, ∑ l : Label B, (ρ k l * (V r k * star (V r l))) • M) =
        (∑ r : Label B, ∑ k : Label B, ∑ l : Label B, ρ k l * (V r k * star (V r l))) • M := by
      simp only [Finset.sum_smul]
    rw [h1]
    congr 1
    trans ∑ k : Label B, ∑ l : Label B, ρ k l * (Vᴴ * V) l k
    · trans ∑ k : Label B, ∑ r : Label B, ∑ l : Label B, ρ k l * (V r k * star (V r l))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    · simp only [hV, Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · simp
  rw [hPull V₀ hV0, hPull V₁ hV1, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, hωSplit]

/-- **Clock-Orbit Commutant Law for Arbitrary Label-Uniform `W T_opp`:**
If `ctx.T` is label-uniform `W * (P ⊗ V₀ + (1 - P) ⊗ V₁)` with `W * Wᴴ = 1`, `Pᴴ = P`, `P² = P`,
`V₀ * V₀ᴴ = 1`, `V₁ * V₁ᴴ = 1`, and there exists a same-order non-edge `r_a ≠ r_b`, `r_a.1 = r_b.1`,
`H r_a r_b = 0` with `(V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0`, then `W * P * Wᴴ`
**commutes with EVERY `Z ∈ clockOrbitSpan ctx r_a.1 r_a.1`**! -/
theorem labelUniformControl_adjoint_pullback_commute_clockOrbit (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W P : Matter) (V₀ V₁ : BusMat B)
    (hLU : IsLabelUniformControl ctx.T W P V₀ V₁)
    (hWr : W * Wᴴ = 1) (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hV0r : V₀ * V₀ᴴ = 1) (hV1r : V₁ * V₁ᴴ = 1)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (hSameOrd : r_a.1 = r_b.1) (he : H r_a r_b = 0)
    (hCoupled : (V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0) :
    ∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute (W * P * Wᴴ) Z := by
  have h1mPh : ((1 : Matter) - P)ᴴ = (1 : Matter) - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hP1mP : P * ((1 : Matter) - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have h1mPP : ((1 : Matter) - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  have h1mP2 : ((1 : Matter) - P) * ((1 : Matter) - P) = (1 : Matter) - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP2]; abel
  have hDiag0 : ∑ k : Label B, star (V₀ r_a k) * V₀ r_b k = 0 := by
    have h := congrFun (congrFun hV0r r_b) r_a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne.symm, ↓reduceIte] at h
    convert h using 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hDiag1 : ∑ k : Label B, star (V₁ r_a k) * V₁ r_b k = 0 := by
    have h := congrFun (congrFun hV1r r_b) r_a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne.symm, ↓reduceIte] at h
    convert h using 1; refine Finset.sum_congr rfl fun k _ => by ring
  let α : ℂ := (V₁ * V₀ᴴ) r_b r_a
  let β : ℂ := (V₀ * V₁ᴴ) r_b r_a
  have hαEq : ∑ k : Label B, star (V₀ r_a k) * V₁ r_b k = α := by
    simp only [α, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hβEq : ∑ k : Label B, star (V₁ r_a k) * V₀ r_b k = β := by
    simp only [β, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Explicit formula for `∑_k T_{r_a, k}ᴴ Z T_{r_b, k}`:
  have hPullEq (Z : Matter) :
      (∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k) =
      α • (P * (Wᴴ * Z * W) * ((1 : Matter) - P)) +
      β • (((1 : Matter) - P) * (Wᴴ * Z * W) * P) := by
    let Y : Matter := Wᴴ * Z * W
    have hK (k : Label B) :
        (matterBlock ctx.T r_a k)ᴴ * Z * matterBlock ctx.T r_b k =
        (star (V₀ r_a k) * V₀ r_b k) • (P * Y * P) +
        (star (V₀ r_a k) * V₁ r_b k) • (P * Y * ((1 : Matter) - P)) +
        (star (V₁ r_a k) * V₀ r_b k) • (((1 : Matter) - P) * Y * P) +
        (star (V₁ r_a k) * V₁ r_b k) • (((1 : Matter) - P) * Y * ((1 : Matter) - P)) := by
      rw [hLU r_a k, hLU r_b k, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hPh, h1mPh]
      calc
        (star (V₀ r_a k) • P + star (V₁ r_a k) • ((1 : Matter) - P)) * Wᴴ * Z *
            (W * (V₀ r_b k • P + V₁ r_b k • ((1 : Matter) - P)))
            = (star (V₀ r_a k) • P + star (V₁ r_a k) • ((1 : Matter) - P)) * Y *
              (V₀ r_b k • P + V₁ r_b k • ((1 : Matter) - P)) := by
              simp only [Y, Matrix.mul_assoc]
        _ = _ := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                smul_add, smul_smul]
              simp only [mul_comm (V₀ r_b k), mul_comm (V₁ r_b k)]
              abel
    simp_rw [hK, Finset.sum_add_distrib, ← Finset.sum_smul, hDiag0, hDiag1, hαEq, hβEq,
      zero_smul, zero_add, add_zero]
    rfl
  -- Prove commutation on every Hermitian generator `Z_s = C_a^s ω (C_aᴴ)^s`, then extend by span!
  have hCommGen (s : ℕ) :
      let Ca : Matter := ctx.LA r_a.1 ⊗ₖ ctx.LB r_a.1
      Commute (W * P * Wᴴ) (Ca ^ s * ctx.ω.matrix * (Caᴴ) ^ s) := by
    intro Ca
    let Zs : Matter := Ca ^ s * ctx.ω.matrix * (Caᴴ) ^ s
    have hZsH : Zsᴴ = Zs := by
      simp only [Zs, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
        Matrix.conjTranspose_conjTranspose, ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
    have hZero : (∑ k : Label B, (matterBlock ctx.T r_a k)ᴴ * Zs * matterBlock ctx.T r_b k) = 0 := by
      have h := (ctx_Tadj_Dpow_nonedge_explicit ctx H hH hk s r_a r_b hne he).1
      simpa only [hSameOrd, Ca, Zs] using h
    rw [hPullEq Zs] at hZero
    let Y : Matter := Wᴴ * Zs * W
    have hYH : Yᴴ = Y := by
      simp only [Y, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZsH, Matrix.mul_assoc]
    -- Isolate `P * Y * (1 - P) = 0` and `(1 - P) * Y * P = 0`!
    have hOff : P * Y * ((1 : Matter) - P) = 0 ∧ ((1 : Matter) - P) * Y * P = 0 := by
      rcases hCoupled with hα | hβ
      · have hL := congrArg (fun M => P * M * ((1 : Matter) - P)) hZero
        dsimp only at hL
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hL
        have hTerm1 : P * (P * Y * ((1 : Matter) - P)) * ((1 : Matter) - P) = P * Y * ((1 : Matter) - P) := by
          calc
            P * (P * Y * ((1 : Matter) - P)) * ((1 : Matter) - P)
                = (P * P) * Y * (((1 : Matter) - P) * ((1 : Matter) - P)) := by simp only [Matrix.mul_assoc]
            _ = P * Y * ((1 : Matter) - P) := by rw [hP2, h1mP2]
        have hTerm2 : P * (((1 : Matter) - P) * Y * P) * ((1 : Matter) - P) = 0 := by
          calc
            P * (((1 : Matter) - P) * Y * P) * ((1 : Matter) - P)
                = (P * ((1 : Matter) - P)) * Y * P * ((1 : Matter) - P) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hP1mP, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hTerm1, hTerm2, smul_zero, add_zero] at hL
        have h01 : P * Y * ((1 : Matter) - P) = 0 := (smul_eq_zero.mp hL).resolve_left hα
        have h10 : ((1 : Matter) - P) * Y * P = 0 := by
          have hC := congrArg Matrix.conjTranspose h01
          simpa only [Matrix.conjTranspose_mul, hPh, h1mPh, hYH, Matrix.conjTranspose_zero,
            Matrix.mul_assoc] using hC
        exact ⟨h01, h10⟩
      · have hL := congrArg (fun M => ((1 : Matter) - P) * M * P) hZero
        dsimp only at hL
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hL
        have hTerm1 : ((1 : Matter) - P) * (P * Y * ((1 : Matter) - P)) * P = 0 := by
          calc
            ((1 : Matter) - P) * (P * Y * ((1 : Matter) - P)) * P
                = (((1 : Matter) - P) * P) * Y * ((1 : Matter) - P) * P := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h1mPP, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        have hTerm2 : ((1 : Matter) - P) * (((1 : Matter) - P) * Y * P) * P =
            ((1 : Matter) - P) * Y * P := by
          calc
            ((1 : Matter) - P) * (((1 : Matter) - P) * Y * P) * P
                = (((1 : Matter) - P) * ((1 : Matter) - P)) * Y * (P * P) := by simp only [Matrix.mul_assoc]
            _ = ((1 : Matter) - P) * Y * P := by rw [h1mP2, hP2]
        rw [hTerm1, hTerm2, smul_zero, zero_add] at hL
        have h10 : ((1 : Matter) - P) * Y * P = 0 := (smul_eq_zero.mp hL).resolve_left hβ
        have h01 : P * Y * ((1 : Matter) - P) = 0 := by
          have hC := congrArg Matrix.conjTranspose h10
          simpa only [Matrix.conjTranspose_mul, hPh, h1mPh, hYH, Matrix.conjTranspose_zero,
            Matrix.mul_assoc] using hC
        exact ⟨h01, h10⟩
    -- From `P Y (1 - P) = 0` and `(1 - P) Y P = 0` deduce `P Y = Y P`!
    have hPY : P * Y = Y * P := by
      have h1 : P * Y = P * Y * P := by
        have h := hOff.1; rw [Matrix.mul_sub, Matrix.mul_one] at h; exact sub_eq_zero.mp h
      have h2 : Y * P = P * Y * P := by
        have h := hOff.2; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul] at h; exact sub_eq_zero.mp h
      rw [h1, h2]
    change (W * P * Wᴴ) * Zs = Zs * (W * P * Wᴴ)
    calc
      (W * P * Wᴴ) * Zs = W * (P * (Wᴴ * Zs * W)) * Wᴴ := by
            simp only [Matrix.mul_assoc, hWr, Matrix.mul_one]
      _ = W * (Y * P) * Wᴴ := by rw [hPY]
      _ = (W * Wᴴ) * Zs * (W * P * Wᴴ) := by simp only [Y, Matrix.mul_assoc]
      _ = Zs * (W * P * Wᴴ) := by rw [hWr, Matrix.one_mul]
  -- Extend from generators to the entire `clockOrbitSpan ctx r_a.1 r_a.1` by linearity!
  let Lcomm : Matter →ₗ[ℂ] Matter :=
    { toFun := fun Z => (W * P * Wᴴ) * Z - Z * (W * P * Wᴴ)
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }
  have hSub : clockOrbitSpan ctx r_a.1 r_a.1 ≤ LinearMap.ker Lcomm := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact sub_eq_zero.mpr (hCommGen s).eq
  intro Z hZ
  exact sub_eq_zero.mp (hSub hZ)

/-- **Unconditional Arbitrary-`|B|` Refutation of Label-Uniform `W T_opp` Under Scalar-Commutant Clocks:**
For ANY finite nonempty `B`, ANY matter unitary `W`, ANY rank-2 orthogonal projector `P` (`tr(P) = 2`),
if `ctx.T` is label-uniform `W * (P ⊗ V₀ + (1 - P) ⊗ V₁)` with a same-order non-edge `(r_a, r_b)`
where `(V₁ V₀ᴴ)_{r_b, r_a} ≠ 0 ∨ (V₀ V₁ᴴ)_{r_b, r_a} ≠ 0` AND `clockOrbitSpan ctx r_a.1 r_a.1`
has scalar commutant, then `False`! -/
theorem labelUniform_WT_opp_false_of_scalar_commutant (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W P : Matter) (V₀ V₁ : BusMat B)
    (hLU : IsLabelUniformControl ctx.T W P V₀ V₁)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (hPh : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 2)
    (hV0r : V₀ * V₀ᴴ = 1) (hV1r : V₁ * V₁ᴴ = 1)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (hSameOrd : r_a.1 = r_b.1) (he : H r_a r_b = 0)
    (hCoupled : (V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0)
    (hScalarComm : ∀ X : Matter,
      (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) → ∃ μ : ℂ, X = μ • (1 : Matter)) :
    False := by
  have hComm := labelUniformControl_adjoint_pullback_commute_clockOrbit ctx H hH hk W P V₀ V₁
    hLU hWr hPh hP2 hV0r hV1r r_a r_b hne hSameOrd he hCoupled
  obtain ⟨μ, hEq⟩ := hScalarComm (W * P * Wᴴ) hComm
  have hQ2 : (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * Wᴴ := by
    calc
      (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * (Wᴴ * W) * P * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (P * P) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * P * Wᴴ := by rw [hP2]
  have hQtr : (W * P * Wᴴ).trace = 2 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hWl, Matrix.mul_one, hPtr]
  exact rank2_projector_ne_scalar (W * P * Wᴴ) hQ2 hQtr μ hEq

/-- **Unconditional Arbitrary-`|B|` Closure of the ENTIRE Label-Uniform `W T_opp` Family (Site-A / IG):**
Covers BOTH scalar-commutant clocks AND `L_{A,0} = Z` degenerate clocks (commutant `≤ span{1, P_A}`)
for ANY finite nonempty `B` and ANY matter unitary `W`!
Forces `W P_A Wᴴ ∈ {P_A, 1 - P_A}` ⇒ `terminalMatter ctx ρ.matrix` is **EXACTLY PPT** ⇒ **`¬ GIE+`**! -/
theorem labelUniform_WT_opp_not_gie_of_span_commutant_A
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (u : Qubit → ℂ) (hu : ∑ a : Qubit, star (u a) * u a = 1)
    (W : Matter) (V₀ V₁ : BusMat B)
    (hLU : IsLabelUniformControl ctx.T W (siteAProj u) V₀ V₁)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (hV0l : V₀ᴴ * V₀ = 1) (hV0r : V₀ * V₀ᴴ = 1)
    (hV1l : V₁ᴴ * V₁ = 1) (hV1r : V₁ * V₁ᴴ = 1)
    (hωComm : Commute (siteAProj u) ctx.ω.matrix)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (hSameOrd : r_a.1 = r_b.1) (he : H r_a r_b = 0)
    (hCoupled : (V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0)
    (hSpanComm : ∀ X : Matter,
      (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
      ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteAProj u) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let P := siteAProj u
  have hPh : Pᴴ = P := (siteAProj_isHermitian u).eq
  have hP2 : P * P = P := siteAProj_idem u hu
  have hPtr : P.trace = 2 := siteAProj_trace u hu
  have hComm := labelUniformControl_adjoint_pullback_commute_clockOrbit ctx H hH hk W P V₀ V₁
    hLU hWr hPh hP2 hV0r hV1r r_a r_b hne hSameOrd he hCoupled
  obtain ⟨c₀, c₁, hSpan⟩ := hSpanComm (W * P * Wᴴ) hComm
  have hQ2 : (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * Wᴴ := by
    calc
      (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * (Wᴴ * W) * P * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (P * P) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * P * Wᴴ := by rw [hP2]
  have hQtr : (W * P * Wᴴ).trace = 2 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hWl, Matrix.mul_one, hPtr]
  have hQclass : W * P * Wᴴ = P ∨ W * P * Wᴴ = (1 : Matter) - P :=
    projector_in_span_one_proj P (W * P * Wᴴ) hP2 hQ2 hPtr hQtr c₀ c₁ hSpan
  -- Show `Commute P (W * ctx.ω.matrix * Wᴴ)` in BOTH cases!
  have hWωComm : Commute P (W * ctx.ω.matrix * Wᴴ) := by
    have hQωComm : Commute (W * P * Wᴴ) (W * ctx.ω.matrix * Wᴴ) := by
      change (W * P * Wᴴ) * (W * ctx.ω.matrix * Wᴴ) = (W * ctx.ω.matrix * Wᴴ) * (W * P * Wᴴ)
      calc
        (W * P * Wᴴ) * (W * ctx.ω.matrix * Wᴴ)
            = W * P * (Wᴴ * W) * ctx.ω.matrix * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (P * ctx.ω.matrix) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * (ctx.ω.matrix * P) * Wᴴ := by rw [hωComm.eq]
        _ = W * ctx.ω.matrix * (Wᴴ * W) * P * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (W * ctx.ω.matrix * Wᴴ) * (W * P * Wᴴ) := by simp only [Matrix.mul_assoc]
    rcases hQclass with hEq | hEq
    · rwa [hEq] at hQωComm
    · rw [hEq] at hQωComm
      change ((1 : Matter) - P) * (W * ctx.ω.matrix * Wᴴ) = (W * ctx.ω.matrix * Wᴴ) * ((1 : Matter) - P) at hQωComm
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at hQωComm
      exact sub_right_inj.mp hQωComm
  have hTM : terminalMatter ctx ρ.matrix = W * ctx.ω.matrix * Wᴴ := by
    rw [terminalMatter_labelUniformControl ctx W P V₀ V₁ hLU hPh hP2 hV0l hV1l hωComm ρ.matrix,
      ρ.trace_one, one_smul]
  have hWωPos : (W * ctx.ω.matrix * Wᴴ).PosSemidef :=
    ctx.ω.positive.mul_mul_conjTranspose_same W
  have hPPT : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
    rw [hTM]
    exact posSemidef_partialTranspose_of_commute_siteAProj u hu (W * ctx.ω.matrix * Wᴴ) hWωPos hWωComm
  refine ⟨hPPT, ?_⟩
  let η : Density Path :=
    ⟨terminalMatter ctx ρ.matrix, terminalMatter_positive ctx ρ.positive,
      (terminalMatter_trace ctx _).trans ρ.trace_one⟩
  have hNeg : negativity (Classification.partialTranspose η.matrix) ≤ 0 :=
    two_qubit_negativity_le_ppt_shift η 0 le_rfl (by simpa only [zero_smul, add_zero] using hPPT)
  change ¬ (1 / 100 : ℝ) + 1 / 1000 <
    negativity (Classification.partialTranspose (nativeOutput m.core m.point).marginalRight.matrix)
  rw [hOut]
  exact not_lt_of_ge (hNeg.trans (by norm_num))

/-- **Unconditional Arbitrary-`|B|` Closure of the ENTIRE Label-Uniform `W T_opp` Family (Site-B / GI Mirror):**
Covers BOTH scalar-commutant clocks AND `L_{B,0} = Z` degenerate clocks (commutant `≤ span{1, P_B}`)
for ANY finite nonempty `B` and ANY matter unitary `W`! -/
theorem labelUniform_WT_opp_not_gie_of_span_commutant_B
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (v : Qubit → ℂ) (hv : ∑ b : Qubit, star (v b) * v b = 1)
    (W : Matter) (V₀ V₁ : BusMat B)
    (hLU : IsLabelUniformControl ctx.T W (siteBProj v) V₀ V₁)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (hV0l : V₀ᴴ * V₀ = 1) (hV0r : V₀ * V₀ᴴ = 1)
    (hV1l : V₁ᴴ * V₁ = 1) (hV1r : V₁ * V₁ᴴ = 1)
    (hωComm : Commute (siteBProj v) ctx.ω.matrix)
    (r_a r_b : Label B) (hne : r_a ≠ r_b) (hSameOrd : r_a.1 = r_b.1) (he : H r_a r_b = 0)
    (hCoupled : (V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0)
    (hSpanComm : ∀ X : Matter,
      (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
      ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteBProj v) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let P := siteBProj v
  have hPh : Pᴴ = P := (siteBProj_isHermitian v).eq
  have hP2 : P * P = P := siteBProj_idem v hv
  have hPtr : P.trace = 2 := siteBProj_trace v hv
  have hComm := labelUniformControl_adjoint_pullback_commute_clockOrbit ctx H hH hk W P V₀ V₁
    hLU hWr hPh hP2 hV0r hV1r r_a r_b hne hSameOrd he hCoupled
  obtain ⟨c₀, c₁, hSpan⟩ := hSpanComm (W * P * Wᴴ) hComm
  have hQ2 : (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * Wᴴ := by
    calc
      (W * P * Wᴴ) * (W * P * Wᴴ) = W * P * (Wᴴ * W) * P * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (P * P) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * P * Wᴴ := by rw [hP2]
  have hQtr : (W * P * Wᴴ).trace = 2 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hWl, Matrix.mul_one, hPtr]
  have hQclass : W * P * Wᴴ = P ∨ W * P * Wᴴ = (1 : Matter) - P :=
    projector_in_span_one_proj P (W * P * Wᴴ) hP2 hQ2 hPtr hQtr c₀ c₁ hSpan
  have hWωComm : Commute P (W * ctx.ω.matrix * Wᴴ) := by
    have hQωComm : Commute (W * P * Wᴴ) (W * ctx.ω.matrix * Wᴴ) := by
      change (W * P * Wᴴ) * (W * ctx.ω.matrix * Wᴴ) = (W * ctx.ω.matrix * Wᴴ) * (W * P * Wᴴ)
      calc
        (W * P * Wᴴ) * (W * ctx.ω.matrix * Wᴴ)
            = W * P * (Wᴴ * W) * ctx.ω.matrix * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (P * ctx.ω.matrix) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * (ctx.ω.matrix * P) * Wᴴ := by rw [hωComm.eq]
        _ = W * ctx.ω.matrix * (Wᴴ * W) * P * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (W * ctx.ω.matrix * Wᴴ) * (W * P * Wᴴ) := by simp only [Matrix.mul_assoc]
    rcases hQclass with hEq | hEq
    · rwa [hEq] at hQωComm
    · rw [hEq] at hQωComm
      change ((1 : Matter) - P) * (W * ctx.ω.matrix * Wᴴ) = (W * ctx.ω.matrix * Wᴴ) * ((1 : Matter) - P) at hQωComm
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one] at hQωComm
      exact sub_right_inj.mp hQωComm
  have hTM : terminalMatter ctx ρ.matrix = W * ctx.ω.matrix * Wᴴ := by
    rw [terminalMatter_labelUniformControl ctx W P V₀ V₁ hLU hPh hP2 hV0l hV1l hωComm ρ.matrix,
      ρ.trace_one, one_smul]
  have hWωPos : (W * ctx.ω.matrix * Wᴴ).PosSemidef :=
    ctx.ω.positive.mul_mul_conjTranspose_same W
  have hPPT : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
    rw [hTM]
    exact posSemidef_partialTranspose_of_commute_siteBProj v hv (W * ctx.ω.matrix * Wᴴ) hWωPos hWωComm
  refine ⟨hPPT, ?_⟩
  let η : Density Path :=
    ⟨terminalMatter ctx ρ.matrix, terminalMatter_positive ctx ρ.positive,
      (terminalMatter_trace ctx _).trans ρ.trace_one⟩
  have hNeg : negativity (Classification.partialTranspose η.matrix) ≤ 0 :=
    two_qubit_negativity_le_ppt_shift η 0 le_rfl (by simpa only [zero_smul, add_zero] using hPPT)
  change ¬ (1 / 100 : ℝ) + 1 / 1000 <
    negativity (Classification.partialTranspose (nativeOutput m.core m.point).marginalRight.matrix)
  rw [hOut]
  exact not_lt_of_ge (hNeg.trans (by norm_num))

/-! ## Section 2: Whole Order-Resolved Signed Readout Algebra `F_q^W(X)` Across ALL Finite Nonempty `B` -/

/-- **Order-Resolved Signed Readout `F_q^W(X)`:**
Sum of output matter diagonal blocks `(W * (ω ⊗ X) * Wᴴ)_{r, r}` over all output labels `r`
in physical order `q : Qubit`. -/
def orderResolvedReadout (ctx : QuantumContext B) (W : Gate B) (X : BusMat B) (q : Qubit) : Matter :=
  ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = q),
    matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) r r

/-- **All-Power Traceless Order-Contrast Commutant `K_ord(ctx)`:**
`{F ∈ M₄(ℂ) | tr(F) = 0 ∧ ∀ s : ℕ, [(C₁ᴴ)^s C₀^s, F] = 0}`. -/
def orderContrastCommutant (ctx : QuantumContext B) : Submodule ℂ Matter where
  carrier := {F : Matter | F.trace = 0 ∧
    ∀ s : ℕ, Commute (((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) ^ s * (ctx.LA 0 ⊗ₖ ctx.LB 0) ^ s) F}
  zero_mem' := ⟨by simp, fun _ => Commute.zero_right _⟩
  add_mem' := fun {A C} hA hC =>
    ⟨by rw [Matrix.trace_add, hA.1, hC.1, add_zero],
     fun s => (hA.2 s).add_right (hC.2 s)⟩
  smul_mem' := fun c {A} hA =>
    ⟨by rw [Matrix.trace_smul, hA.1, smul_zero],
     fun s => (hA.2 s).smul_right c⟩

/-- **Finite `s < 16` Traceless Order-Contrast Commutant `K_ord^{16}(ctx)`:**
`{F ∈ M₄(ℂ) | tr(F) = 0 ∧ ∀ s : Fin 16, [(C₁ᴴ)^s C₀^s, F] = 0}`. -/
def orderContrastCommutant16 (ctx : QuantumContext B) : Submodule ℂ Matter where
  carrier := {F : Matter | F.trace = 0 ∧
    ∀ s : Fin 16, Commute (((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) ^ s.val * (ctx.LA 0 ⊗ₖ ctx.LB 0) ^ s.val) F}
  zero_mem' := ⟨by simp, fun _ => Commute.zero_right _⟩
  add_mem' := fun {A C} hA hC =>
    ⟨by rw [Matrix.trace_add, hA.1, hC.1, add_zero],
     fun s => (hA.2 s).add_right (hC.2 s)⟩
  smul_mem' := fun c {A} hA =>
    ⟨by rw [Matrix.trace_smul, hA.1, smul_zero],
     fun s => (hA.2 s).smul_right c⟩

/-- **Exact `s < 16` Stabilization of `orderContrastCommutant` (`dim_ℂ M₄(ℂ) = 16`):**
`{(C₁ᴴ)^s C₀^s | s : ℕ}` is the Krylov orbit of `1` under `L(M) = C₁ᴴ * M * C₀`, so checking
`s : Fin 16` is 100% equivalent to checking ALL `s : ℕ`! -/
theorem orderContrastCommutant_eq_fin16 (ctx : QuantumContext B) :
    orderContrastCommutant ctx = orderContrastCommutant16 ctx := by
  let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  let L : Matter →ₗ[ℂ] Matter :=
    { toFun := fun M => C1ᴴ * M * C0
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have hIter (s : ℕ) : L^[s] (1 : Matter) = (C1ᴴ) ^ s * C0 ^ s := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', pow_succ]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  let S : ℕ → Submodule ℂ Matter :=
    fun k => Submodule.span ℂ (Set.range fun i : Fin k => L^[i.val] (1 : Matter))
  have hMono : ∀ k : ℕ, S k ≤ S (k + 1) := by
    intro k
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, rfl⟩
  have hFinrankMatter : Module.finrank ℂ Matter = 16 := by
    simp [Module.finrank_matrix, Fintype.card_prod]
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
    have hLe16 : Module.finrank ℂ (S 17) ≤ 16 :=
      (Submodule.finrank_le _).trans hFinrankMatter.le
    omega
  obtain ⟨k, hk16, hSkEq⟩ := hStab
  have hLInv : ∀ Z ∈ S k, L Z ∈ S k := by
    intro Z hZ
    rw [hSkEq]
    have hMap : Submodule.map L (S k) ≤ S (k + 1) := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
        by dsimp only; rw [Function.iterate_succ_apply']⟩
    exact hMap ⟨Z, hZ, rfl⟩
  have hAllInSk (s : ℕ) : L^[s] (1 : Matter) ∈ S k := by
    induction s with
    | zero =>
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · rw [hSkEq]; exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨0, hkPos⟩, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact hLInv _ ih
  apply le_antisymm
  · intro F hF
    exact ⟨hF.1, fun s => hF.2 s.val⟩
  · intro F hF
    refine ⟨hF.1, fun s => ?_⟩
    let Kcomm : Submodule ℂ Matter :=
      { carrier := {M : Matter | Commute M F}
        zero_mem' := Commute.zero_left F
        add_mem' := fun h1 h2 => h1.add_left h2
        smul_mem' := fun c _ h1 => h1.smul_left c }
    have hSkLe : S k ≤ Kcomm := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hIter i.val]
      exact hF.2 ⟨i.val, lt_of_lt_of_le i.isLt hk16⟩
    have hMem := hSkLe (hAllInSk s)
    rwa [hIter s] at hMem

/-- **Exact `s < 32` (`M₄ ⊕ M₄`) & `s < 16` (`M₄`) Equivalence for Order-Sum Cancellation:**
For ANY two matter matrices `F₀, F₁ : Matter`, with `C₀ = L_{A,0} ⊗ L_{B,0}` and
`C₁ = L_{A,1} ⊗ L_{B,1}`, the following three conditions are 100% equivalent:
1. `∀ s : ℕ, C₀^s F₀ (C₀ᴴ)^s + C₁^s F₁ (C₁ᴴ)^s = 0`,
2. `∀ s : Fin 32, C₀^s F₀ (C₀ᴴ)^s + C₁^s F₁ (C₁ᴴ)^s = 0` (Cayley–Hamilton cutoff on `M₄ ⊕ M₄`),
3. `F₁ = -F₀ ∧ ∀ s : Fin 16, Commute ((C₁ᴴ)^s * C₀^s) F₀`! -/
theorem orderSum_vanish_iff_fin32_and_commutant16 (ctx : QuantumContext B) (F₀ F₁ : Matter) :
    let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    ((∀ s : ℕ, C0 ^ s * F₀ * (C0ᴴ) ^ s + C1 ^ s * F₁ * (C1ᴴ) ^ s = 0) ↔
      (∀ s : Fin 32, C0 ^ s.val * F₀ * (C0ᴴ) ^ s.val + C1 ^ s.val * F₁ * (C1ᴴ) ^ s.val = 0)) ∧
    ((∀ s : ℕ, C0 ^ s * F₀ * (C0ᴴ) ^ s + C1 ^ s * F₁ * (C1ᴴ) ^ s = 0) ↔
      (F₁ = -F₀ ∧ ∀ s : Fin 16, Commute ((C1ᴴ) ^ s.val * C0 ^ s.val) F₀)) := by
  intro C0 C1
  have hC0l : C0ᴴ * C0 = 1 := by
    simp only [C0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, Matrix.one_kronecker_one]
  have hC0r : C0 * C0ᴴ = 1 := by
    simp only [C0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 0).2, (ctx.hLB_unit 0).2, Matrix.one_kronecker_one]
  have hC1l : C1ᴴ * C1 = 1 := by
    simp only [C1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, Matrix.one_kronecker_one]
  have hC1r : C1 * C1ᴴ = 1 := by
    simp only [C1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, Matrix.one_kronecker_one]
  have hC0pow_l (s : ℕ) : (C0ᴴ) ^ s * C0 ^ s = 1 := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (C0ᴴ) C0, hC0l,
        Matrix.one_mul, ih]
  have hC1pow_l (s : ℕ) : (C1ᴴ) ^ s * C1 ^ s = 1 := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (C1ᴴ) C1, hC1l,
        Matrix.one_mul, ih]
  have hC1pow_r (s : ℕ) : C1 ^ s * (C1ᴴ) ^ s = 1 := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C1 (C1ᴴ), hC1r,
        Matrix.one_mul, ih]
  have hC0pow_r (s : ℕ) : C0 ^ s * (C0ᴴ) ^ s = 1 := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C0 (C0ᴴ), hC0r,
        Matrix.one_mul, ih]
  -- Part 1: `∀ s : ℕ ↔ ∀ s : Fin 32` via Krylov stabilization on `Matter × Matter` (`dim = 32`)!
  have hPart1 :
      (∀ s : ℕ, C0 ^ s * F₀ * (C0ᴴ) ^ s + C1 ^ s * F₁ * (C1ᴴ) ^ s = 0) ↔
      (∀ s : Fin 32, C0 ^ s.val * F₀ * (C0ᴴ) ^ s.val + C1 ^ s.val * F₁ * (C1ᴴ) ^ s.val = 0) := by
    constructor
    · intro h s; exact h s.val
    · intro h32
      let T : Matter × Matter →ₗ[ℂ] Matter × Matter :=
        { toFun := fun p => (C0 * p.1 * C0ᴴ, C1 * p.2 * C1ᴴ)
          map_add' := fun p q => by ext <;> simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c p => by ext <;> simp }
      have hIter (s : ℕ) : T^[s] (F₀, F₁) = (C0 ^ s * F₀ * (C0ᴴ) ^ s, C1 ^ s * F₁ * (C1ᴴ) ^ s) := by
        induction s with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, pow_succ', pow_succ, pow_succ', pow_succ]
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
      let S : ℕ → Submodule ℂ (Matter × Matter) :=
        fun k => Submodule.span ℂ (Set.range fun i : Fin k => T^[i.val] (F₀, F₁))
      have hMono : ∀ k : ℕ, S k ≤ S (k + 1) := by
        intro k; refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, rfl⟩
      have hDim32 : Module.finrank ℂ (Matter × Matter) = 32 := by
        rw [Module.finrank_prod]; simp [Module.finrank_matrix, Fintype.card_prod]
      have hStab : ∃ k : ℕ, k ≤ 32 ∧ S k = S (k + 1) := by
        by_contra hNo; push_neg at hNo
        have hStrict (k : ℕ) (hk : k ≤ 32) : Module.finrank ℂ (S k) < Module.finrank ℂ (S (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hMono k) (hNo k hk))
        have hGe (k : ℕ) (hk : k ≤ 33) : k ≤ Module.finrank ℂ (S k) := by
          induction k with
          | zero => exact Nat.zero_le _
          | succ n ih =>
            have h1 := ih (Nat.le_of_succ_le hk)
            have h2 := hStrict n (Nat.le_of_succ_le_succ hk)
            omega
        have h33 : 33 ≤ Module.finrank ℂ (S 33) := hGe 33 le_rfl
        have hLe32 : Module.finrank ℂ (S 33) ≤ 32 := (Submodule.finrank_le _).trans hDim32.le
        omega
      obtain ⟨k, hk32, hSkEq⟩ := hStab
      have hTInv : ∀ Z ∈ S k, T Z ∈ S k := by
        intro Z hZ; rw [hSkEq]
        have hMap : Submodule.map T (S k) ≤ S (k + 1) := by
          rw [Submodule.map_span]; refine Submodule.span_le.mpr ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
            by dsimp only; rw [Function.iterate_succ_apply']⟩
        exact hMap ⟨Z, hZ, rfl⟩
      have hAllInSk (s : ℕ) : T^[s] (F₀, F₁) ∈ S k := by
        induction s with
        | zero =>
          rcases Nat.eq_zero_or_pos k with rfl | hkPos
          · rw [hSkEq]; exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨0, hkPos⟩, rfl⟩
        | succ n ih => rw [Function.iterate_succ_apply']; exact hTInv _ ih
      let Lsum : Matter × Matter →ₗ[ℂ] Matter :=
        { toFun := fun p => p.1 + p.2
          map_add' := fun p q => by simp; abel
          map_smul' := fun c p => by simp }
      have hSkLe : S k ≤ LinearMap.ker Lsum := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [hIter i.val]
        exact h32 ⟨i.val, lt_of_lt_of_le i.isLt hk32⟩
      intro s
      have hMem := hSkLe (hAllInSk s)
      simpa only [LinearMap.mem_ker, hIter s, Lsum, LinearMap.coe_mk, AddHom.coe_mk] using hMem
  -- Part 2: `∀ s : ℕ ↔ (F₁ = -F₀ ∧ ∀ s : Fin 16, Commute ((C1ᴴ)^s * C0^s) F₀)`!
  have hPart2 :
      (∀ s : ℕ, C0 ^ s * F₀ * (C0ᴴ) ^ s + C1 ^ s * F₁ * (C1ᴴ) ^ s = 0) ↔
      (F₁ = -F₀ ∧ ∀ s : Fin 16, Commute ((C1ᴴ) ^ s.val * C0 ^ s.val) F₀) := by
    constructor
    · intro hAll
      have hF1 : F₁ = -F₀ := by
        have h0 := hAll 0
        simp only [pow_zero, Matrix.one_mul, Matrix.mul_one] at h0
        exact eq_neg_of_add_eq_zero_right h0
      refine ⟨hF1, fun s => ?_⟩
      have hs := hAll s.val
      rw [hF1, Matrix.mul_neg, Matrix.neg_mul] at hs
      have hEq : C0 ^ s.val * F₀ * (C0ᴴ) ^ s.val = C1 ^ s.val * F₀ * (C1ᴴ) ^ s.val :=
        sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hs)
      change ((C1ᴴ) ^ s.val * C0 ^ s.val) * F₀ = F₀ * ((C1ᴴ) ^ s.val * C0 ^ s.val)
      calc
        ((C1ᴴ) ^ s.val * C0 ^ s.val) * F₀
            = (C1ᴴ) ^ s.val * (C0 ^ s.val * F₀ * ((C0ᴴ) ^ s.val * C0 ^ s.val)) := by
              rw [hC0pow_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (C1ᴴ) ^ s.val * (C0 ^ s.val * F₀ * (C0ᴴ) ^ s.val) * C0 ^ s.val := by
              simp only [Matrix.mul_assoc]
        _ = (C1ᴴ) ^ s.val * (C1 ^ s.val * F₀ * (C1ᴴ) ^ s.val) * C0 ^ s.val := by rw [hEq]
        _ = ((C1ᴴ) ^ s.val * C1 ^ s.val) * F₀ * ((C1ᴴ) ^ s.val * C0 ^ s.val) := by
              simp only [Matrix.mul_assoc]
        _ = F₀ * ((C1ᴴ) ^ s.val * C0 ^ s.val) := by rw [hC1pow_l, Matrix.one_mul]
    · rintro ⟨hF1, hC16⟩ s
      -- Upgrade `Fin 16` to all `s : ℕ` via the exact same Krylov lemma on `F₀ - (F₀.trace/4) • 1`!
      let F₀t : Matter := F₀ - (F₀.trace / 4) • (1 : Matter)
      have hF₀t_tr : F₀t.trace = 0 := by
        simp only [F₀t, Matrix.trace_sub, Matrix.trace_smul, trace_one_matter, smul_eq_mul]
        ring
      have hF₀t_mem16 : F₀t ∈ orderContrastCommutant16 ctx := by
        refine ⟨hF₀t_tr, fun k => ?_⟩
        exact (hC16 k).sub_right ((Commute.one_right _).smul_right _)
      have hF₀t_mem : F₀t ∈ orderContrastCommutant ctx := by
        rwa [orderContrastCommutant_eq_fin16 ctx]
      have hCs : Commute ((C1ᴴ) ^ s * C0 ^ s) F₀ := by
        have h1 := hF₀t_mem.2 s
        have hEqF : F₀ = F₀t + (F₀.trace / 4) • (1 : Matter) := by simp [F₀t]
        rw [hEqF]
        exact h1.add_right ((Commute.one_right _).smul_right _)
      have hEq : C0 ^ s * F₀ * (C0ᴴ) ^ s = C1 ^ s * F₀ * (C1ᴴ) ^ s := by
        calc
          C0 ^ s * F₀ * (C0ᴴ) ^ s
              = (C1 ^ s * (C1ᴴ) ^ s) * C0 ^ s * F₀ * (C0ᴴ) ^ s := by rw [hC1pow_r, Matrix.one_mul]
          _ = C1 ^ s * (((C1ᴴ) ^ s * C0 ^ s) * F₀) * (C0ᴴ) ^ s := by simp only [Matrix.mul_assoc]
          _ = C1 ^ s * (F₀ * ((C1ᴴ) ^ s * C0 ^ s)) * (C0ᴴ) ^ s := by rw [hCs.eq]
          _ = C1 ^ s * F₀ * (C1ᴴ) ^ s * (C0 ^ s * (C0ᴴ) ^ s) := by simp only [Matrix.mul_assoc]
          _ = C1 ^ s * F₀ * (C1ᴴ) ^ s := by rw [hC0pow_r, Matrix.mul_one]
      rw [hF1, Matrix.mul_neg, Matrix.neg_mul, hEq, add_neg_cancel]
  exact ⟨hPart1, hPart2⟩

/-- **Helper: Exact Order-Split Formula for `partialTraceRight (D^s * M * (D^s)ᴴ)`:** -/
theorem partialTraceRight_Dpow_conj (ctx : QuantumContext B) (s : ℕ) (M : Gate B) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    partialTraceRight (D ^ s * M * (D ^ s)ᴴ) =
      C0 ^ s * (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), matterBlock M r r) * (C0ᴴ) ^ s +
      C1 ^ s * (∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 1), matterBlock M r r) * (C1ᴴ) ^ s := by
  intro D C0 C1
  have hBlk (r : Label B) :
      matterBlock (D ^ s * M * (D ^ s)ᴴ) r r =
        (ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s * matterBlock M r r * ((ctx.LA r.1 ⊗ₖ ctx.LB r.1)ᴴ) ^ s := by
    ext p q
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    have hR (u : Path) :
        (∑ l : Label B,
          (∑ x : Whole (Label B), (D ^ s) (p, r) x * M x (u, l)) * star ((D ^ s) (q, r) (u, l))) =
        (∑ u' : Path, ((ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s) p u' * M (u', r) (u, r)) *
          star (((ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s) q u) := by
      rw [Finset.sum_eq_single r]
      · rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s q u r r, if_pos rfl]
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s p u' r r, if_pos rfl]
        · intro l' _ hlr; rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s p u' r l', if_neg (Ne.symm hlr), zero_mul]
        · simp
      · intro l _ hlr; rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s q u r l, if_neg (Ne.symm hlr), star_zero, mul_zero]
      · simp
    simp_rw [hR]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply]
  have hPT : partialTraceRight (D ^ s * M * (D ^ s)ᴴ) =
      ∑ r : Label B, matterBlock (D ^ s * M * (D ^ s)ᴴ) r r := by
    ext p q; simp [partialTraceRight, matterBlock, Matrix.sum_apply]
  rw [hPT]
  simp_rw [hBlk]
  have hDisj : Disjoint (Finset.univ.filter fun r : Label B => r.1 = 0)
      (Finset.univ.filter fun r : Label B => r.1 = 1) := by
    rw [Finset.disjoint_filter]
    intro r _ h0 h1; exact (by decide : (0 : Qubit) ≠ 1) (h0.symm.trans h1)
  have hUnion : (Finset.univ.filter fun r : Label B => r.1 = 0) ∪
      (Finset.univ.filter fun r : Label B => r.1 = 1) = Finset.univ := by
    ext ⟨q, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
  conv_lhs => rw [← hUnion, Finset.sum_union hDisj]
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  · refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

/-- **Helper: Individual-Label Population Trace Equals Trace of Diagonal Output Matter Block:** -/
theorem trace_matterBlock_eq_compressedEffect_trace (ctx : QuantumContext B) (W : Gate B)
    (X : BusMat B) (r : Label B) :
    (matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) r r).trace =
      (compressedEffect ctx.ω.matrix W r * X).trace := by
  exact (compressedEffect_trace_eq_diag_sum ctx.ω.matrix W r X).symm

/-- **WHOLE ORDER-RESOLVED SIGNED READOUT ALGEBRA (Arbitrary Finite Nonempty `B`, Arbitrary `W ∈ ctx.G`):**
For EVERY Strict B2 `QuantumContext B`, EVERY signed word `W ∈ ctx.G`, and EVERY strict-kernel
input `X` (`InQuantumShadowKernel ctx.ω.matrix ctx.T X`), let `F_q := orderResolvedReadout ctx W X q`.
Then UNCONDITIONALLY:
1. `F₁ = -F₀` (exact physical order cancellation),
2. `F₀.trace = 0` (exact tracelessness from individual populations),
3. `∀ s : ℕ, C₀^s * F₀ * (C₀ᴴ)^s = C₁^s * F₀ * (C₁ᴴ)^s`,
4. `F₀ ∈ orderContrastCommutant ctx` (equivalently `F₀ ∈ orderContrastCommutant16 ctx`, i.e.,
   `∀ s : Fin 16, [(C₁ᴴ)^s C₀^s, F₀] = 0`!),
5. Negative-power commutant: `∀ s : ℕ, Commute (C₁^s * (C₀ᴴ)^s) F₀`,
6. Individual-label population silence: `∀ r : Label B, (matterBlock (W * (ω ⊗ X) * Wᴴ) r r).trace = 0`! -/
theorem ctx_orderResolvedReadout_laws (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let C0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let C1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    let F0 : Matter := orderResolvedReadout ctx W X 0
    let F1 : Matter := orderResolvedReadout ctx W X 1
    F1 = -F0 ∧
    F0.trace = 0 ∧
    (∀ s : ℕ, C0 ^ s * F0 * (C0ᴴ) ^ s = C1 ^ s * F0 * (C1ᴴ) ^ s) ∧
    F0 ∈ orderContrastCommutant ctx ∧
    (∀ s : ℕ, Commute (C1 ^ s * (C0ᴴ) ^ s) F0) ∧
    (∀ r : Label B, (matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) r r).trace = 0) := by
  intro C0 C1 F0 F1
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let M := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  have hPop (r : Label B) : (matterBlock M r r).trace = 0 := by
    rw [trace_matterBlock_eq_compressedEffect_trace ctx W X r]
    exact (ctx.hAnn W hW X hX).2 r
  have hTr0 : F0.trace = 0 := by
    simp only [F0, orderResolvedReadout, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun r _ => hPop r
  have hStep (s : ℕ) : C0 ^ s * F0 * (C0ᴴ) ^ s + C1 ^ s * F1 * (C1ᴴ) ^ s = 0 := by
    have hDW : D ^ s * W ∈ ctx.G := ctx.hG_mul _ (ctx_clock_pow_mem ctx s) _ hW
    have hAnn := (ctx.hAnn (D ^ s * W) hDW X hX).1
    have hEqM : (D ^ s * W) * (ctx.ω.matrix ⊗ₖ X) * (D ^ s * W)ᴴ = D ^ s * M * (D ^ s)ᴴ := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEqM, partialTraceRight_Dpow_conj ctx s M] at hAnn
    exact hAnn
  obtain ⟨hF1, hComm16⟩ := (orderSum_vanish_iff_fin32_and_commutant16 ctx F0 F1).2.mp hStep
  have hMem : F0 ∈ orderContrastCommutant ctx := by
    rw [orderContrastCommutant_eq_fin16 ctx]
    exact ⟨hTr0, hComm16⟩
  have hPowEq (s : ℕ) : C0 ^ s * F0 * (C0ᴴ) ^ s = C1 ^ s * F0 * (C1ᴴ) ^ s := by
    have hs := hStep s
    rw [hF1, Matrix.mul_neg, Matrix.neg_mul] at hs
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hs)
  -- Negative powers: `(Dᴴ)^s * W ∈ ctx.G`!
  have hNegComm (s : ℕ) : Commute (C1 ^ s * (C0ᴴ) ^ s) F0 := by
    have hC0r : C0 * C0ᴴ = 1 := by
      simp only [C0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).2, (ctx.hLB_unit 0).2, Matrix.one_kronecker_one]
    have hC1r : C1 * C1ᴴ = 1 := by
      simp only [C1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, Matrix.one_kronecker_one]
    have hC0pow_r : ∀ k : ℕ, C0 ^ k * (C0ᴴ) ^ k = 1 := fun k => by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C0 (C0ᴴ), hC0r,
          Matrix.one_mul, ih]
    have hC1pow_r : ∀ k : ℕ, C1 ^ k * (C1ᴴ) ^ k = 1 := fun k => by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C1 (C1ᴴ), hC1r,
          Matrix.one_mul, ih]
    have hDadj_pow : (Dᴴ) ^ s ∈ ctx.G := by
      induction s with
      | zero => simpa using ctx.hG_one
      | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ (ctx.hG_adj _ ctx.hD_mem)
    have hEqPow : (Dᴴ) ^ s = (D ^ s)ᴴ := (Matrix.conjTranspose_pow D s).symm
    have hAnnNeg := (ctx.hAnn ((D ^ s)ᴴ * W) (ctx.hG_mul _ (hEqPow ▸ hDadj_pow) _ hW) X hX).1
    have hNegBlk (r : Label B) :
        matterBlock ((D ^ s)ᴴ * M * D ^ s) r r =
          ((ctx.LA r.1 ⊗ₖ ctx.LB r.1)ᴴ) ^ s * matterBlock M r r * (ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s := by
      ext p q
      simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      have hR (u : Path) :
          (∑ l : Label B,
            (∑ x : Whole (Label B), star ((D ^ s) x (p, r)) * M x (u, l)) * (D ^ s) (u, l) (q, r)) =
          (∑ u' : Path, star (((ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s) u' p) * M (u', r) (u, r)) *
            ((ctx.LA r.1 ⊗ₖ ctx.LB r.1) ^ s) u q := by
        rw [Finset.sum_eq_single r]
        · rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s u q r r, if_pos rfl]
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.sum_eq_single r]
          · rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s u' p r r, if_pos rfl]
          · intro l' _ hlr; rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s u' p l' r, if_neg hlr, star_zero, zero_mul]
          · simp
        · intro l _ hlr; rw [sharedTemporalOp_pow_apply ctx.LA ctx.LB s u q l r, if_neg hlr, mul_zero]
        · simp
      simp_rw [hR]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun u' _ => ?_
      congr 1
      rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply]
    have hNegPT : partialTraceRight ((D ^ s)ᴴ * M * D ^ s) =
        (C0ᴴ) ^ s * F0 * C0 ^ s + (C1ᴴ) ^ s * F1 * C1 ^ s := by
      have h1 : partialTraceRight ((D ^ s)ᴴ * M * D ^ s) =
          ∑ r : Label B, matterBlock ((D ^ s)ᴴ * M * D ^ s) r r := by
        ext p q; simp [partialTraceRight, matterBlock, Matrix.sum_apply]
      rw [h1]
      simp_rw [hNegBlk]
      have hDisj : Disjoint (Finset.univ.filter fun r : Label B => r.1 = 0)
          (Finset.univ.filter fun r : Label B => r.1 = 1) := by
        rw [Finset.disjoint_filter]
        intro r _ h0 h1; exact (by decide : (0 : Qubit) ≠ 1) (h0.symm.trans h1)
      have hUnion : (Finset.univ.filter fun r : Label B => r.1 = 0) ∪
          (Finset.univ.filter fun r : Label B => r.1 = 1) = Finset.univ := by
        ext ⟨q, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases q
        · exact Or.inl rfl
        · exact Or.inr rfl
      conv_lhs => rw [← hUnion, Finset.sum_union hDisj]
      simp only [F0, F1, orderResolvedReadout, M, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      · refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    have hEqNegM : ((D ^ s)ᴴ * W) * (ctx.ω.matrix ⊗ₖ X) * ((D ^ s)ᴴ * W)ᴴ = (D ^ s)ᴴ * M * D ^ s := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hEqNegM, hNegPT, hF1, Matrix.mul_neg, Matrix.neg_mul] at hAnnNeg
    have hNegEq : (C0ᴴ) ^ s * F0 * C0 ^ s = (C1ᴴ) ^ s * F0 * C1 ^ s :=
      sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hAnnNeg)
    change (C1 ^ s * (C0ᴴ) ^ s) * F0 = F0 * (C1 ^ s * (C0ᴴ) ^ s)
    calc
      (C1 ^ s * (C0ᴴ) ^ s) * F0
          = C1 ^ s * ((C0ᴴ) ^ s * F0 * (C0 ^ s * (C0ᴴ) ^ s)) := by
            rw [hC0pow_r s, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C1 ^ s * ((C0ᴴ) ^ s * F0 * C0 ^ s) * (C0ᴴ) ^ s := by simp only [Matrix.mul_assoc]
      _ = C1 ^ s * ((C1ᴴ) ^ s * F0 * C1 ^ s) * (C0ᴴ) ^ s := by rw [hNegEq]
      _ = (C1 ^ s * (C1ᴴ) ^ s) * F0 * (C1 ^ s * (C0ᴴ) ^ s) := by simp only [Matrix.mul_assoc]
      _ = F0 * (C1 ^ s * (C0ᴴ) ^ s) := by rw [hC1pow_r s, Matrix.one_mul]
  exact ⟨hF1, hTr0, hPowEq, hMem, hNegComm, hPop⟩

/-- **Signed-Letter Propagation of the Order-Resolved Algebra:**
For EVERY signed letter `g ∈ ctx.G` and EVERY word `W ∈ ctx.G` (including `1`, `ctx.T`, `D^s`,
and arbitrary products of `wordLetters` and their adjoints), BOTH `g * W` AND `gᴴ * W` satisfy
`orderResolvedReadout ctx _ X 0 ∈ orderContrastCommutant16 ctx` and exact individual-label
population silence! -/
theorem ctx_orderResolvedReadout_signed_letter_step (ctx : QuantumContext B)
    (g W : Gate B) (hg : g ∈ ctx.G) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderResolvedReadout ctx (g * W) X 0 ∈ orderContrastCommutant16 ctx ∧
    orderResolvedReadout ctx (gᴴ * W) X 0 ∈ orderContrastCommutant16 ctx := by
  rw [← orderContrastCommutant_eq_fin16 ctx]
  exact ⟨(ctx_orderResolvedReadout_laws ctx (g * W) (ctx.hG_mul g hg W hW) X hX).2.2.2.1,
    (ctx_orderResolvedReadout_laws ctx (gᴴ * W) (ctx.hG_mul gᴴ (ctx.hG_adj g hg) W hW) X hX).2.2.2.1⟩

/-! ## Section 3: Exact Bidirectional NF2 Mixed-Gram Equivalence, Direct Native `ρ` Shifted-PPT Return,
and Unified Consumer -/

/-- **Direct Native `ρ` Shifted-PPT Return (`HeadlineShadowGQuantumB2NativeR12ActiveClose.lean:1991`):**
If the actual reindexed native preparation `ρ : Density (Label B)` satisfies
`(partialTranspose (terminalMatter ctx ρ.matrix) + (11/1000) • 1).PosSemidef`,
then `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` directly!
(Zero component-splitting or full-cone uniform bound required.) -/
theorem ctx_not_gie_of_direct_rho_ppt_shift
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hShift : (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let η : Density Path :=
    ⟨terminalMatter ctx ρ.matrix, terminalMatter_positive ctx ρ.positive,
      (terminalMatter_trace ctx _).trans ρ.trace_one⟩
  have hNeg : negativity (Classification.partialTranspose η.matrix) ≤ 11 / 1000 :=
    two_qubit_negativity_le_ppt_shift η (11 / 1000) (by norm_num) hShift
  change ¬ (1 / 100 : ℝ) + 1 / 1000 <
    negativity (Classification.partialTranspose (nativeOutput m.core m.point).marginalRight.matrix)
  rw [hOut]
  exact not_lt_of_ge (hNeg.trans (by norm_num))

/-- **Exact Bidirectional Mixed-Gram ↔ Component Shifted-PT Equivalence:**
Confirms Codex's exact characterization that
`η_c = sup_{‖x‖=1, supp x ⊆ c} [-λ_min(Φ(x xᴴ)^Γ)]_+` is literally the **least** shift `δ ≥ 0`
satisfying the componentwise mixed-Gram Cauchy–Schwarz bound in every local product frame `(U_A, V_B)`! -/
theorem shiftedMarginPencilComp_posSemidef_iff_mixedGram_bound (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c : GraphComp H hH) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ (y : Path → ℂ), (∑ p : Path, star (y p) * y p = 1) →
      ((δ : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
          {i : Label B // compOf H hH i = c}) +
        mediatorMatrixPosComp ctx H hH y c -
        mediatorMatrixNegComp ctx H hH y c).PosSemidef) ↔
    (∀ (U_A V_B : QMat), U_Aᴴ * U_A = 1 → V_Bᴴ * V_B = 1 →
      ∀ (x : Label B → ℂ), (∀ i, compOf H hH i ≠ c → x i = 0) →
        Complex.normSq (∑ idx : Label B × Path,
          star (terminalAmp ctx U_A V_B 0 1 x idx) * terminalAmp ctx U_A V_B 1 0 x idx) ≤
        (ampNormSq (terminalAmp ctx U_A V_B 0 0 x) + δ * ∑ i : Label B, Complex.normSq (x i)) *
        (ampNormSq (terminalAmp ctx U_A V_B 1 1 x) + δ * ∑ i : Label B, Complex.normSq (x i))) := by
  constructor
  · intro hAll U_A V_B hUA hVB x hxSupp
    let a : ℝ := ampNormSq (terminalAmp ctx U_A V_B 0 0 x) + δ * ∑ i : Label B, Complex.normSq (x i)
    let d : ℝ := ampNormSq (terminalAmp ctx U_A V_B 1 1 x) + δ * ∑ i : Label B, Complex.normSq (x i)
    let z : ℂ := ∑ idx : Label B × Path,
      star (terminalAmp ctx U_A V_B 0 1 x idx) * terminalAmp ctx U_A V_B 1 0 x idx
    have ha : 0 ≤ a := add_nonneg (ampNormSq_nonneg _)
      (mul_nonneg hδ (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    have hdNN : 0 ≤ d := add_nonneg (ampNormSq_nonneg _)
      (mul_nonneg hδ (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    change Complex.normSq z ≤ a * d
    by_cases hz : z = 0
    · rw [hz, map_zero]; exact mul_nonneg ha hdNN
    · -- Choose unit phase `ωp` with `(star ωp * z).re = -‖z‖` (i.e. `ωp = -(z / ‖z‖)`):
      have hzNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let ωp : ℂ := -(z / (‖z‖ : ℂ))
      have hωpUnit : star ωp * ωp = 1 := by
        have hC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzNormPos.ne'
        simp only [ωp, star_neg, neg_mul_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp [hC]
      have hPhaseRe : (star ωp * z).re = -‖z‖ := by
        have hC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzNormPos.ne'
        have hEq : star ωp * z = (-(‖z‖ : ℂ)) := by
          simp only [ωp, star_neg, neg_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hC]
        rw [hEq]; simp
      -- Fold `ωp` into column `1` of `U_A`: `U_A' a q := if q = 0 then U_A a 0 else ωp * U_A a 1`!
      let U_A' : QMat := fun a q => if q = 0 then U_A a 0 else ωp * U_A a 1
      have hUA' : U_A'ᴴ * U_A' = 1 := by
        ext p q
        have hOrig := congrFun (congrFun hUA p) q
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hOrig ⊢
        match p, q with
        | 0, 0 => simpa only [U_A', ↓reduceIte] using hOrig
        | 0, 1 =>
          simp only [U_A', ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), (by decide : (0 : Qubit) ≠ 1)] at hOrig ⊢
          have h1 : (∑ k : Qubit, star (U_A k 0) * (ωp * U_A k 1)) =
              ωp * (∑ k : Qubit, star (U_A k 0) * U_A k 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hOrig, mul_zero]
        | 1, 0 =>
          simp only [U_A', ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), star_mul'] at hOrig ⊢
          have h1 : (∑ k : Qubit, star ωp * star (U_A k 1) * U_A k 0) =
              star ωp * (∑ k : Qubit, star (U_A k 1) * U_A k 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hOrig, mul_zero]
        | 1, 1 =>
          simp only [U_A', (by decide : (1 : Qubit) ≠ 0), ↓reduceIte, star_mul'] at hOrig ⊢
          have h1 : (∑ k : Qubit, star ωp * star (U_A k 1) * (ωp * U_A k 1)) =
              (star ωp * ωp) * (∑ k : Qubit, star (U_A k 1) * U_A k 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hωpUnit, one_mul, hOrig]
      -- Check how `terminalAmp` transforms under `U_A ↦ U_A'`:
      have hAmp0 (q : Qubit) : terminalAmp ctx U_A' V_B 0 q x = terminalAmp ctx U_A V_B 0 q x := by
        funext idx; simp [terminalAmp, U_A']
      have hAmp1 (q : Qubit) : terminalAmp ctx U_A' V_B 1 q x =
          fun idx => star ωp * terminalAmp ctx U_A V_B 1 q x idx := by
        funext idx
        simp only [terminalAmp, U_A', (by decide : (1 : Qubit) ≠ 0), ↓reduceIte, star_mul',
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have hN00' : ampNormSq (terminalAmp ctx U_A' V_B 0 0 x) =
          ampNormSq (terminalAmp ctx U_A V_B 0 0 x) := by rw [hAmp0 0]
      have hN11' : ampNormSq (terminalAmp ctx U_A' V_B 1 1 x) =
          ampNormSq (terminalAmp ctx U_A V_B 1 1 x) := by
        simp only [ampNormSq, hAmp1 1, map_mul]
        have hNormω : Complex.normSq (star ωp) = 1 := by
          have hEq : (Complex.normSq (star ωp) : ℂ) = 1 := by
            rw [Complex.star_def, Complex.normSq_conj, ← hωpUnit, mul_comm, Complex.star_def, Complex.mul_conj]
          exact_mod_cast hEq
        simp only [hNormω, one_mul]
      have hIP' :
          (∑ idx : Label B × Path,
            star (terminalAmp ctx U_A' V_B 0 1 x idx) * terminalAmp ctx U_A' V_B 1 0 x idx) =
          star ωp * z := by
        simp only [hAmp0 1, hAmp1 0, z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      -- For ANY `s₀, s₁ ≥ 0` with `s₀² + s₁² = 1`, construct `y := (U_A' ⊗ V̄_B) (s₀ |00⟩ + s₁ |11⟩)`!
      have hQuadNN (s₀ s₁ : ℝ) (hsSum : s₀ ^ 2 + s₁ ^ 2 = 1) :
          0 ≤ s₀ ^ 2 * a + s₁ ^ 2 * d - 2 * s₀ * s₁ * ‖z‖ := by
        let y : Path → ℂ := fun p =>
          U_A' p.1 0 * (s₀ : ℂ) * star (V_B p.2 0) + U_A' p.1 1 * (s₁ : ℂ) * star (V_B p.2 1)
        have hyUnit : ∑ p : Path, star (y p) * y p = 1 := by
          rw [Fintype.sum_prod_type]
          have hUA00 : ∑ a' : Qubit, star (U_A' a' 0) * U_A' a' 0 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUA' 0) 0
          have hUA11 : ∑ a' : Qubit, star (U_A' a' 1) * U_A' a' 1 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUA' 1) 1
          have hUA01 : ∑ a' : Qubit, star (U_A' a' 0) * U_A' a' 1 = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUA' 0) 1
          have hUA10 : ∑ a' : Qubit, star (U_A' a' 1) * U_A' a' 0 = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUA' 1) 0
          have hVB00 : ∑ b' : Qubit, V_B b' 0 * star (V_B b' 0) = 1 := by
            have h := congrFun (congrFun hVB 0) 0
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
            convert h using 1; refine Finset.sum_congr rfl fun b' _ => by ring
          have hVB11 : ∑ b' : Qubit, V_B b' 1 * star (V_B b' 1) = 1 := by
            have h := congrFun (congrFun hVB 1) 1
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
            convert h using 1; refine Finset.sum_congr rfl fun b' _ => by ring
          have hExp : (∑ a' : Qubit, ∑ b' : Qubit, star (y (a', b')) * y (a', b')) =
              ((s₀ : ℂ) * (s₀ : ℂ)) * (∑ a' : Qubit, star (U_A' a' 0) * U_A' a' 0) *
                (∑ b' : Qubit, V_B b' 0 * star (V_B b' 0)) +
              ((s₀ : ℂ) * (s₁ : ℂ)) * (∑ a' : Qubit, star (U_A' a' 0) * U_A' a' 1) *
                (∑ b' : Qubit, V_B b' 0 * star (V_B b' 1)) +
              ((s₁ : ℂ) * (s₀ : ℂ)) * (∑ a' : Qubit, star (U_A' a' 1) * U_A' a' 0) *
                (∑ b' : Qubit, V_B b' 1 * star (V_B b' 0)) +
              ((s₁ : ℂ) * (s₁ : ℂ)) * (∑ a' : Qubit, star (U_A' a' 1) * U_A' a' 1) *
                (∑ b' : Qubit, V_B b' 1 * star (V_B b' 1)) := by
            simp only [y, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
              Complex.conj_conj, qubit_sum_eq_add]
            ring
          rw [hExp, hUA00, hUA11, hUA01, hUA10, hVB00, hVB11]
          simp only [mul_one, mul_zero, zero_mul, add_zero]
          have hCast : ((s₀ ^ 2 + s₁ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hsSum
          push_cast at hCast; linear_combination hCast
        have hSch : Classification.partialTranspose (Matrix.vecMulVec y (star y)) =
            (U_A' ⊗ₖ V_B) * schmidtPTCore s₀ s₁ * (U_A' ⊗ₖ V_B)ᴴ := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp only [Classification.partialTranspose, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type, y, star_add, star_mul', Complex.star_def,
            Complex.conj_ofReal, Complex.conj_conj]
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
            mul_zero, add_zero, zero_add, Complex.ofReal_mul]
          ring
        have hPos := hAll y hyUnit
        let v : {i : Label B // compOf H hH i = c} → ℂ := fun i => x i.1
        have hNonneg := (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg v)).1
        -- Relate component quadratic form to `δ * ‖x‖² + (star x ⬝ᵥ M_y x).re`!
        have hFilter (g : Label B → ℂ) (hg : ∀ i, compOf H hH i ≠ c → g i = 0) :
            (∑ i : {i : Label B // compOf H hH i = c}, g i.1) = ∑ i : Label B, g i := by
          have hSub : (∑ i : {i : Label B // compOf H hH i = c}, g i.1) =
              ∑ i ∈ Finset.univ.filter (fun i : Label B => compOf H hH i = c), g i :=
            (Finset.sum_subtype (Finset.univ.filter (fun i : Label B => compOf H hH i = c))
              (fun _ => by simp) g).symm
          rw [hSub]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiNot => hg i (by simpa using hiNot)
        have hSubEq :
            ((δ : ℂ) • (1 : CMatrix {i : Label B // compOf H hH i = c}
                {i : Label B // compOf H hH i = c}) +
              mediatorMatrixPosComp ctx H hH y c -
              mediatorMatrixNegComp ctx H hH y c) =
            (δ : ℂ) • 1 + mediatorMatrixComp ctx H hH y c := by
          ext i j
          simp only [mediatorMatrixComp, mediatorMatrixPosComp, mediatorMatrixNegComp,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
          rw [mediatorMatrix_eq_pos_sub_neg ctx H hH hd hn hk y, Matrix.sub_apply]; ring
        have hQuadEq :
            (star v ⬝ᵥ (((δ : ℂ) • 1 + mediatorMatrixComp ctx H hH y c).mulVec v)).re =
            δ * (∑ i : Label B, Complex.normSq (x i)) +
              (star x ⬝ᵥ (mediatorMatrix ctx H y).mulVec x).re := by
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul, Complex.add_re]
          congr 1
          · have hNorm : star v ⬝ᵥ v = ((∑ i : Label B, Complex.normSq (x i) : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              change (∑ i : {i : Label B // compOf H hH i = c}, star (x i.1) * x i.1) = _
              have h1 : (∑ i : {i : Label B // compOf H hH i = c}, star (x i.1) * x i.1) =
                  ∑ i : {i : Label B // compOf H hH i = c}, (Complex.normSq (x i.1) : ℂ) :=
                Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
              rw [h1]
              exact hFilter (fun i => (Complex.normSq (x i) : ℂ)) fun i hi => by simp [hxSupp i hi]
            rw [hNorm, ← Complex.ofReal_mul, Complex.ofReal_re]
          · congr 1
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mediatorMatrixComp,
              Matrix.submatrix_apply, v, Finset.mul_sum]
            have hIn (i : {i : Label B // compOf H hH i = c}) :
                (∑ j : {j : Label B // compOf H hH j = c},
                  star (x i.1) * (mediatorMatrix ctx H y i.1 j.1 * x j.1)) =
                ∑ j : Label B, star (x i.1) * (mediatorMatrix ctx H y i.1 j * x j) :=
              hFilter (fun j => star (x i.1) * (mediatorMatrix ctx H y i.1 j * x j)) fun j hj => by
                simp [hxSupp j hj]
            simp_rw [hIn]
            exact hFilter (fun i => ∑ j : Label B, star (x i) * (mediatorMatrix ctx H y i j * x j))
              fun i hi => Finset.sum_eq_zero fun j _ => by simp [hxSupp i hi]
        rw [hSubEq, hQuadEq,
          quadForm_mediatorMatrix_eq_schmidt_mixedGram ctx H hH hd hn hk y U_A' V_B s₀ s₁ hSch x,
          hN00', hN11', hIP', hPhaseRe] at hNonneg
        have hRewrite :
            δ * (∑ i : Label B, Complex.normSq (x i)) +
              (s₀ ^ 2 * ampNormSq (terminalAmp ctx U_A V_B 0 0 x) +
               s₁ ^ 2 * ampNormSq (terminalAmp ctx U_A V_B 1 1 x) +
               2 * s₀ * s₁ * (-‖z‖)) =
            s₀ ^ 2 * a + s₁ ^ 2 * d - 2 * s₀ * s₁ * ‖z‖ := by
          dsimp only [a, d]
          have h1 : (s₀ ^ 2 + s₁ ^ 2) * (δ * ∑ i : Label B, Complex.normSq (x i)) =
              δ * ∑ i : Label B, Complex.normSq (x i) := by rw [hsSum, one_mul]
          linarith
        linarith
      -- Now plug optimal `(s₀, s₁)` into `hQuadNN` to deduce `Complex.normSq z ≤ a * d`!
      rw [Complex.normSq_eq_norm_sq]
      by_cases hSum : a + d = 0
      · have ha0 : a = 0 := by linarith
        have hd0 : d = 0 := by linarith
        have hTest := hQuadNN (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) (by
          rw [Real.sq_sqrt (by norm_num)]; norm_num)
        simp only [ha0, hd0, mul_zero, add_zero, zero_sub] at hTest
        have hHalf : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
        have hLin : 2 * Real.sqrt (1 / 2) * Real.sqrt (1 / 2) * ‖z‖ = ‖z‖ := by
          calc
            2 * Real.sqrt (1 / 2) * Real.sqrt (1 / 2) * ‖z‖
                = 2 * (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) * ‖z‖ := by ring
            _ = ‖z‖ := by rw [hHalf]; ring
        linarith
      · have hSumPos : 0 < a + d := lt_of_le_of_ne (add_nonneg ha hdNN) (Ne.symm hSum)
        let s₀ : ℝ := Real.sqrt (d / (a + d))
        let s₁ : ℝ := Real.sqrt (a / (a + d))
        have hsSum : s₀ ^ 2 + s₁ ^ 2 = 1 := by
          rw [Real.sq_sqrt (div_nonneg hdNN hSumPos.le), Real.sq_sqrt (div_nonneg ha hSumPos.le)]
          field_simp [hSumPos.ne']; ring
        have hOpt := hQuadNN s₀ s₁ hsSum
        have hProd : s₀ * s₁ = Real.sqrt (a * d) / (a + d) := by
          rw [show s₀ * s₁ = Real.sqrt ((d / (a + d)) * (a / (a + d))) from
            (Real.sqrt_mul (div_nonneg hdNN hSumPos.le) _).symm]
          rw [show (d / (a + d)) * (a / (a + d)) = (a * d) / (a + d) ^ 2 by field_simp [hSumPos.ne']]
          rw [Real.sqrt_div (mul_nonneg ha hdNN), Real.sqrt_sq hSumPos.le]
        have hs0sq : s₀ ^ 2 = d / (a + d) := Real.sq_sqrt (div_nonneg hdNN hSumPos.le)
        have hs1sq : s₁ ^ 2 = a / (a + d) := Real.sq_sqrt (div_nonneg ha hSumPos.le)
        rw [hs0sq, hs1sq, mul_assoc 2 s₀ s₁, hProd] at hOpt
        have hMulPos : 0 ≤ (a + d) * (d / (a + d) * a + a / (a + d) * d -
            2 * (Real.sqrt (a * d) / (a + d)) * ‖z‖) :=
          mul_nonneg hSumPos.le hOpt
        have hSimp : (a + d) * (d / (a + d) * a + a / (a + d) * d -
            2 * (Real.sqrt (a * d) / (a + d)) * ‖z‖) =
            2 * (a * d - Real.sqrt (a * d) * ‖z‖) := by
          field_simp [hSumPos.ne']; ring
        rw [hSimp] at hMulPos
        have hLe : Real.sqrt (a * d) * ‖z‖ ≤ a * d := by linarith
        by_cases had0 : a * d = 0
        · rw [had0, Real.sqrt_zero, zero_mul] at hLe
          rcases mul_eq_zero.mp had0 with ha0 | hd0
          · -- `a = 0`, `d > 0`: plug `s₀ = √(1 - t²), s₁ = t` with `t = min (1/2) (‖z‖ / (2 d))`!
            have hdPos : 0 < d := by linarith
            let t : ℝ := min (1 / 2 : ℝ) (‖z‖ / (2 * d))
            have htPos : 0 < t := lt_min (by norm_num) (div_pos hzNormPos (by linarith))
            have htLe : t ≤ 1 / 2 := min_le_left _ _
            have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith
            have hTest := hQuadNN (Real.sqrt (1 - t ^ 2)) t (by rw [Real.sq_sqrt h1mt]; ring)
            rw [ha0, mul_zero, zero_add] at hTest
            have hSqrtGe : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
              have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - t ^ 2 := by nlinarith
              have h2 := Real.sqrt_le_sqrt h1
              rwa [Real.sqrt_sq (by norm_num)] at h2
            have hTdLe : t * d ≤ ‖z‖ / 2 := by
              have ht2 : t ≤ ‖z‖ / (2 * d) := min_le_right _ _
              have hMul := mul_le_mul_of_nonneg_right ht2 hdPos.le
              have hEq : ‖z‖ / (2 * d) * d = ‖z‖ / 2 := by field_simp [hdPos.ne']
              linarith
            have hUpper : t ^ 2 * d ≤ t * (‖z‖ / 2) := by
              calc
                t ^ 2 * d = t * (t * d) := by ring
                _ ≤ t * (‖z‖ / 2) := mul_le_mul_of_nonneg_left hTdLe htPos.le
            have hLower : t * ‖z‖ ≤ 2 * Real.sqrt (1 - t ^ 2) * t * ‖z‖ := by
              have h1 : (1 : ℝ) ≤ 2 * Real.sqrt (1 - t ^ 2) := by linarith
              have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg htPos.le hzNormPos.le)
              linarith
            have hTzPos : 0 < t * ‖z‖ := mul_pos htPos hzNormPos
            linarith
          · -- `d = 0`, `a > 0`: symmetric!
            have haPos : 0 < a := by linarith
            let t : ℝ := min (1 / 2 : ℝ) (‖z‖ / (2 * a))
            have htPos : 0 < t := lt_min (by norm_num) (div_pos hzNormPos (by linarith))
            have htLe : t ≤ 1 / 2 := min_le_left _ _
            have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith
            have hTest := hQuadNN t (Real.sqrt (1 - t ^ 2)) (by rw [Real.sq_sqrt h1mt]; ring)
            rw [hd0, mul_zero, add_zero] at hTest
            have hSqrtGe : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
              have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - t ^ 2 := by nlinarith
              have h2 := Real.sqrt_le_sqrt h1
              rwa [Real.sqrt_sq (by norm_num)] at h2
            have hTaLe : t * a ≤ ‖z‖ / 2 := by
              have ht2 : t ≤ ‖z‖ / (2 * a) := min_le_right _ _
              have hMul := mul_le_mul_of_nonneg_right ht2 haPos.le
              have hEq : ‖z‖ / (2 * a) * a = ‖z‖ / 2 := by field_simp [haPos.ne']
              linarith
            have hUpper : t ^ 2 * a ≤ t * (‖z‖ / 2) := by
              calc
                t ^ 2 * a = t * (t * a) := by ring
                _ ≤ t * (‖z‖ / 2) := mul_le_mul_of_nonneg_left hTaLe htPos.le
            have hLower : t * ‖z‖ ≤ 2 * t * Real.sqrt (1 - t ^ 2) * ‖z‖ := by
              have h1 : (1 : ℝ) ≤ 2 * Real.sqrt (1 - t ^ 2) := by linarith
              have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg htPos.le hzNormPos.le)
              linarith
            have hTzPos : 0 < t * ‖z‖ := mul_pos htPos hzNormPos
            linarith
        · have hadPos : 0 < a * d := lt_of_le_of_ne (mul_nonneg ha hdNN) (Ne.symm had0)
          have hSqrtPos : 0 < Real.sqrt (a * d) := Real.sqrt_pos.mpr hadPos
          have hNormLe : ‖z‖ ≤ Real.sqrt (a * d) := by
            have h1 : Real.sqrt (a * d) * ‖z‖ ≤ Real.sqrt (a * d) * Real.sqrt (a * d) := by
              rwa [Real.mul_self_sqrt hadPos.le]
            exact le_of_mul_le_mul_left h1 hSqrtPos
          have hSq := mul_self_le_mul_self (norm_nonneg z) hNormLe
          simpa only [sq, Real.mul_self_sqrt hadPos.le] using hSq
  · intro hMG y hy
    exact shiftedMarginPencilComp_posSemidef_of_mixedGram_bound ctx H hH hd hn hk c δ hδ hMG y hy

/-- **Unified Master Signed-Order & Native-Margin Consumer for `V2.V.ROWS.Q.2.IGGI_NOCROSS`:**
Integrates ALL proved arbitrary-`|B|` no-cross exits into the unchanged `11/1000` headline negation
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`:
1. **Branch 1 (Module #104 — Unconditional):** Output-uniform factored `ctx.T` → `False`.
2. **Branch 2A (NEW — Unconditional Arbitrary-`|B|` Label-Uniform `W T_opp`, IG):** Arbitrary matter
   unitary `W`, both scalar-commutant AND `L_{A,0} = Z` (`≤ span{1, P_A}`) degenerate clocks → exact PPT → `¬ GIE+`.
3. **Branch 2B (NEW — Unconditional Arbitrary-`|B|` Label-Uniform `W T_opp`, GI Mirror):** Arbitrary
   matter unitary `W`, both scalar-commutant AND `L_{B,0} = Z` (`≤ span{1, P_B}`) degenerate clocks → exact PPT → `¬ GIE+`.
4. **Branch 3 (NEW — Whole Order-Resolved Signed Readout Algebra):** Any signed word `W ∈ ctx.G` and
   strict-kernel `X` violating `F₁^W(X) = -F₀^W(X)` OR `F₀^W(X) ∈ orderContrastCommutant16 ctx` OR
   individual-label population silence → `False`.
5. **Branch 4 (Weighted NF2 Component Mixed-Gram Budget `∑_c w_c δ_c ≤ 11/1000`):** Discharges via
   `ctx_not_gie_of_weighted_component_mixedGram_bounds`.
6. **Branch 5 (NEW — Direct Native `ρ` Shifted-PPT Return):** Actual reindexed `ρ` satisfies
   `(partialTranspose (terminalMatter ctx ρ.matrix) + (11/1000) • 1).PosSemidef` → `¬ GIE+`. -/
theorem quantum_strict_b2_r2_iggi_nocross_signedOrder_not_gie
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
          ( -- Branch 1: Output-uniform factored terminal (unconditionally closed via Module #104!)
            (∃ (Wout : Matter) (_ : Woutᴴ * Wout = 1)
              (V : BusMat (Fin rest)) (_ : Vᴴ * V = 1) (_ : V * Vᴴ = 1)
              (U : Label (Fin rest) → Matter) (_ : ∀ k, (U k)ᴴ * U k = 1),
              ∀ r k, matterBlock ctx.T r k = V r k • (Wout * U k)) ∨
            -- Branch 2A: Entire label-uniform `W T_opp` family (Site-A / IG, std & degenerate clocks!)
            (∃ (u : Qubit → ℂ) (_ : ∑ a : Qubit, star (u a) * u a = 1)
              (W : Matter) (V₀ V₁ : BusMat (Fin rest)),
              IsLabelUniformControl ctx.T W (siteAProj u) V₀ V₁ ∧
              Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
              V₀ᴴ * V₀ = 1 ∧ V₀ * V₀ᴴ = 1 ∧ V₁ᴴ * V₁ = 1 ∧ V₁ * V₁ᴴ = 1 ∧
              Commute (siteAProj u) ctx.ω.matrix ∧
              (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ r_a.1 = r_b.1 ∧ H r_a r_b = 0 ∧
                ((V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0) ∧
                ∀ X : Matter, (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
                  ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteAProj u)) ∨
            -- Branch 2B: Entire label-uniform `W T_opp` family (Site-B / GI mirror, std & degenerate clocks!)
            (∃ (v : Qubit → ℂ) (_ : ∑ b : Qubit, star (v b) * v b = 1)
              (W : Matter) (V₀ V₁ : BusMat (Fin rest)),
              IsLabelUniformControl ctx.T W (siteBProj v) V₀ V₁ ∧
              Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
              V₀ᴴ * V₀ = 1 ∧ V₀ * V₀ᴴ = 1 ∧ V₁ᴴ * V₁ = 1 ∧ V₁ * V₁ᴴ = 1 ∧
              Commute (siteBProj v) ctx.ω.matrix ∧
              (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ r_a.1 = r_b.1 ∧ H r_a r_b = 0 ∧
                ((V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0) ∧
                ∀ X : Matter, (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
                  ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteBProj v)) ∨
            -- Branch 3: Whole order-resolved signed readout obstruction
            (∃ (W : Gate (Fin rest)), W ∈ ctx.G ∧
              ∃ (X : BusMat (Fin rest)), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
                (orderResolvedReadout ctx W X 1 ≠ -orderResolvedReadout ctx W X 0 ∨
                 orderResolvedReadout ctx W X 0 ∉ orderContrastCommutant16 ctx ∨
                 ∃ r : Label (Fin rest),
                   (matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) r r).trace ≠ 0)) ∨
            -- Branch 4: Weighted NF2 component mixed-Gram bounds on actual native density `ρ`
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
            -- Branch 5: Direct native `ρ` shifted-PPT bound at `11/1000`
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
               (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hOrder, hω, hWord, hCirc, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hCross, hExit⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
  rcases hExit with hFact | hWTA | hWTB | hOrd | hNF2 | hDirect
  · obtain ⟨Wout, hWout, V, hVl, hVr, U, hU, hF⟩ := hFact
    exact False.elim (ctx_no_strict_nocross_of_output_uniform_factored_T ctx H hH hd hn hk hCross
      Wout hWout V hVl hVr U hU hF)
  · obtain ⟨u, hu, W, V₀, V₁, hLU, hWl, hWr, hV0l, hV0r, hV1l, hV1r, hωC,
      r_a, r_b, hne, hSO, he, hCpl, hSp⟩ := hWTA
    exact (labelUniform_WT_opp_not_gie_of_span_commutant_A m ctx H hH hk ρ hOut.symm u hu W V₀ V₁
      hLU hWl hWr hV0l hV0r hV1l hV1r hωC r_a r_b hne hSO he hCpl hSp).2
  · obtain ⟨v, hv, W, V₀, V₁, hLU, hWl, hWr, hV0l, hV0r, hV1l, hV1r, hωC,
      r_a, r_b, hne, hSO, he, hCpl, hSp⟩ := hWTB
    exact (labelUniform_WT_opp_not_gie_of_span_commutant_B m ctx H hH hk ρ hOut.symm v hv W V₀ V₁
      hLU hWl hWr hV0l hV0r hV1l hV1r hωC r_a r_b hne hSO he hCpl hSp).2
  · obtain ⟨W, hW, X, hX, hViol⟩ := hOrd
    have hLaws := ctx_orderResolvedReadout_laws ctx W hW X hX
    rcases hViol with hNeg | hNotMem | ⟨r, hPopNz⟩
    · exact False.elim (hNeg hLaws.1)
    · rw [← orderContrastCommutant_eq_fin16 ctx] at hNotMem
      exact False.elim (hNotMem hLaws.2.2.2.1)
    · exact False.elim (hPopNz (hLaws.2.2.2.2.2 r))
  · obtain ⟨δ, hδ, hMG, hBudget⟩ := hNF2
    exact ctx_not_gie_of_weighted_component_mixedGram_bounds m ctx H hH hd hn hk ρ hOut.symm
      δ hδ hMG hBudget
  · exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut.symm hDirect

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
