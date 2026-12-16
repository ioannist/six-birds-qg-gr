import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose

/-! # Pure-State Multi-Row Linear-Independence Closure, Product-Unitary & One-Site Circuit Exclusions, and Higher-Rank Rigidity (Module #199)

Strictly additive thin child module importing frozen Module #195
(`HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose.lean`, SHA-256
`da3efd20bccb06164ee3a0b3aa3523a0016df15ecb9c785c8988ae1d0cc6dd8f`), advancing
`V2.V.ROWS.Q.2.IGGI_NOCROSS` under `ROUTE-IGGI-NOCROSS-GRADED-CONTRAST` (Round 13):

1. **Section 1 — Pure-State (`rank(ω) = 1`) Multi-Row Coarrival (`≥ 2` Rows) Linear-Independence & Two-Row Collinearity Laws:**
   - `ctx_false_of_pure_omega_clocked_coarrival_linIndep` & `ctx_false_of_pure_omega_coarrival_linIndep`:
     for ANY pure state `ω = |ψ⟩⟨ψ|`, ANY cross-order pair `(i, j)` (`i.1 ≠ j.1`), ANY `s : ℕ`
     (including `s = 0` with ZERO clocks!), and ANY finite row set `R` containing all active
     coarrival rows of `(i, j)` (with at least one active row `r₀ ∈ R`), if the output vector family
     `{T_{r,i} C_{i.1}^s ψ}_{r ∈ R}` OR `{T_{r,j} C_{j.1}^s ψ}_{r ∈ R}` is `ℂ`-linearly independent,
     then `False`!
   - `ctx_false_of_pure_omega_twoRow_noncollinear`: immediate corollary discharging ANY exact 2-row
     non-collinear pure-state coarrival (e.g. `V1 + om_pure` at `s = 0`, ZERO clocks!).
   - `ctx_pure_omega_twoRow_forces_collinear`: positive structural rigidity law forcing exact
     collinearity `u₂ = α • u₁`, `v₂ = β • v₁`, `1 + α * star β = 0`, `star v₁ ⬝ᵥ u₁ = 0` on every
     surviving 2-row pure-state coarrival.
   - Standalone model-level `11 / 1000` return `quantum_strict_b2_r2_iggi_nocross_not_gie_of_pure_omega_coarrival_linIndep`
     (ZERO `hScalarK`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!).

2. **Section 2 — UNCONDITIONAL Arbitrary-`|B|` Product-Unitary Direct `False` & Arbitrary-Length One-Site Circuit (`allSiteA` / `allSiteB`) Direct `11 / 1000` Closure (ALL Ranks `rk(ω) ∈ {1, 2, 3, 4}`!):**
   - `ctx_false_of_product_unitary_nocross` & standalone model-level `11 / 1000` return
     `quantum_strict_b2_r2_iggi_nocross_not_gie_of_product_unitary`: for ANY finite nonempty bus `B`,
     ANY separable `ω` (`rk ∈ {1, 2, 3, 4}`), and ANY unitaries `U_m, V_b` with `ctx.T = U_m ⊗ₖ V_b`,
     strict B2 no-cross is unconditionally `False` (ZERO clocks, ZERO `hScalarK`, ZERO `hDiagNN`,
     ZERO `hBranch`!).
   - `terminalMatter_pt_posSemidef_of_allSiteA`, `terminalMatter_pt_posSemidef_of_allSiteB`, and
     standalone model-level `11 / 1000` return `quantum_not_gie_of_allSiteA_or_allSiteB_word`:
     for ANY finite nonempty bus `B`, ANY separable `ω` (`rk ∈ {1, 2, 3, 4}`), ANY density `ρ`, and
     ANY arbitrary-length literal word consisting solely of `.siteA` letters OR solely of `.siteB`
     letters, the terminal output is unconditionally PPT (`(Φ_T(ω, ρ))^\Gamma ⪰ 0`), closing
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` directly via
     `ctx_not_gie_of_direct_rho_ppt_shift` with ZERO `hBranch`, ZERO `hDiagNN`, ZERO `H`, ZERO `K`,
     and ZERO clocks!

3. **Section 3 — Higher-Rank (`rk(ω) ∈ {2, 3, 4}`) Separable Relative-Clock Law, Universal Orbit Off-Diagonal Proportionality, & Full-Rank (`rk(ω) = 4`) Exact Mismatched-Block Vanishing:**
   - `ctx_false_of_relativeClockAB_scalar_on_omega_nocross` & standalone `11 / 1000` return:
     directly from `ctx.hSep + ctx.hTO_not_same_ray_A + ctx.hTO_not_prop.1`, NO `QuantumContext`
     can have `(relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix`.
   - `ctx_orbit_offdiag_proportional_to_H_nocross`, `ctx_orbit_crossOrder_compressedEffect_zero`, and
     `ctx_orbit_diffSign_compressedEffect_zero`: for EVERY `W ∈ ctx.G` (including `Tᴴ`, `T * D^s`,
     `D^s * T`) and EVERY `r : Label B`, `offdiag(compressedEffect ω W r) ∈ ℂ • H`, forcing all
     cross-order and opposite-`f`-sign entries of `compressedEffect ω W r` to vanish across ALL of `ctx.G`.
   - `ctx_fullRank_scalarK_mismatched_matterBlock_eq_zero`: for ANY full-rank (`rk(ω) = 4`, injective
     `mulVec`) scalar-`K` context, `matterBlock ctx.T r i = 0` identically on every mismatched `(r.1, f i)`.

4. **Section 4 — Tightened Master Consumer Bridge (`11 / 1000`):**
   - `phaseDetF_nonneg_of_multirow_and_highrank_close` & `iggi_nocross_multirow_and_highrank_close`
     wiring all Round-13 closures directly into frozen Module #195 and Module #147 at literal `11 / 1000`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose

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
open HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose
open HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Pure-State (`rank(ω) = 1`) Multi-Row Coarrival Linear-Independence & Two-Row Collinearity Laws -/

/-- Exact outer-product reduction of `A * (|u⟩⟨v|) * Cᴴ = |A u⟩⟨C v|`. -/
private theorem mul_vecMulVec_mul_conjTranspose (A C : Matter) (u v : Path → ℂ) :
    A * Matrix.vecMulVec u (star v) * Cᴴ = Matrix.vecMulVec (A.mulVec u) (star (C.mulVec v)) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Core finite-sum rank-1 outer-product vanishing law:
if `∑ r ∈ R, |u r⟩⟨v r| = 0` and `(fun r : R => u r)` is `ℂ`-linearly independent, then
`∀ r ∈ R, v r = 0`! -/
private theorem vec_eq_zero_of_sum_vecMulVec_eq_zero_of_linIndep {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (u v : ι → Path → ℂ)
    (hSum : ∑ r ∈ R, Matrix.vecMulVec (u r) (star (v r)) = 0)
    (hLI : LinearIndependent ℂ (fun r : R => u r.1)) :
    ∀ r ∈ R, v r = 0 := by
  have hDotZero : ∀ w : Path → ℂ, ∀ r ∈ R, star (v r) ⬝ᵥ w = 0 := by
    intro w
    have hVecSum : ∑ r : R, (star (v r.1) ⬝ᵥ w) • u r.1 = 0 := by
      ext p
      have hMulW : (∑ r ∈ R, Matrix.vecMulVec (u r) (star (v r))).mulVec w = 0 := by
        rw [hSum, Matrix.zero_mulVec]
      have hp := congrFun hMulW p
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      rw [Finset.sum_coe_sort R (fun r => (∑ x : Path, star (v r x) * w x) * u r p)]
      have hSwap : ∑ r ∈ R, (∑ x : Path, star (v r x) * w x) * u r p =
          ∑ x : Path, (∑ r ∈ R, u r p * star (v r x)) * w x := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hSwap]
      exact hp
    have hAll := Fintype.linearIndependent_iff.mp hLI (fun r : R => star (v r.1) ⬝ᵥ w) hVecSum
    intro r hr
    exact hAll ⟨r, hr⟩
  intro r hr
  ext p
  have h1 := hDotZero (Pi.single p 1) r hr
  simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  exact star_eq_zero.mp h1

/-- **PURE-STATE CLOCKED MULTI-ROW COARRIVAL LINEAR-INDEPENDENCE ⇒ UNCONDITIONAL `False`:**
For ANY pure state `ω = |ψ⟩⟨ψ|`, ANY cross-order pair `(i, j)` (`i.1 ≠ j.1`), ANY clock power
`s : ℕ` (including `s = 0` with ZERO clocks!), and ANY finite row set `R` containing all active
coarrival rows at power `s` (with at least one active row `r₀ ∈ R`), if EITHER
`(fun r : R => (matterBlock ctx.T r.1 i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ))` OR
`(fun r : R => (matterBlock ctx.T r.1 j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ))`
is `ℂ`-linearly independent, then `False`! -/
theorem ctx_false_of_pure_omega_clocked_coarrival_linIndep (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) (s : ℕ)
    (R : Finset (Label B))
    (hCover : ∀ r : Label B, r ∉ R →
      (matterBlock ctx.T r i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) = 0 ∨
      (matterBlock ctx.T r j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) = 0)
    (r₀ : Label B) (hr₀ : r₀ ∈ R)
    (hu₀ : (matterBlock ctx.T r₀ i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) ≠ 0)
    (hv₀ : (matterBlock ctx.T r₀ j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) ≠ 0)
    (hLI : LinearIndependent ℂ
        (fun r : R => (matterBlock ctx.T r.1 i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ)) ∨
      LinearIndependent ℂ
        (fun r : R => (matterBlock ctx.T r.1 j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ))) :
    False := by
  let ψi : Path → ℂ := (clockOp ctx i.1 ^ s).mulVec ψ
  let ψj : Path → ℂ := (clockOp ctx j.1 ^ s).mulVec ψ
  let u : Label B → Path → ℂ := fun r => (matterBlock ctx.T r i).mulVec ψi
  let v : Label B → Path → ℂ := fun r => (matterBlock ctx.T r j).mulVec ψj
  have hAnn := (ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij s).2.1
  have hMp : (clockOp ctx i.1 ^ s) * ctx.ω.matrix * (clockOp ctx j.1 ^ s)ᴴ =
      Matrix.vecMulVec ψi (star ψj) := by
    rw [hPure]
    exact mul_vecMulVec_mul_conjTranspose (clockOp ctx i.1 ^ s) (clockOp ctx j.1 ^ s) ψ ψ
  have hSumAll : ∑ r : Label B, Matrix.vecMulVec (u r) (star (v r)) = 0 := by
    have hEq : ∑ r : Label B, Matrix.vecMulVec (u r) (star (v r)) =
        ∑ r : Label B, matterBlock ctx.T r i *
          ((clockOp ctx i.1 ^ s) * ctx.ω.matrix * (clockOp ctx j.1 ^ s)ᴴ) *
          (matterBlock ctx.T r j)ᴴ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hMp, mul_vecMulVec_mul_conjTranspose]
    rw [hEq]
    exact hAnn
  have hSumR : ∑ r ∈ R, Matrix.vecMulVec (u r) (star (v r)) = 0 := by
    rw [← hSumAll]
    refine Finset.sum_subset (Finset.subset_univ R) fun r _ hr => ?_
    rcases hCover r hr with hu0 | hv0
    · have huEq : u r = 0 := hu0
      rw [huEq]; ext p q; simp
    · have hvEq : v r = 0 := hv0
      rw [hvEq]; ext p q; simp
  rcases hLI with hLIu | hLIv
  · exact hv₀ (vec_eq_zero_of_sum_vecMulVec_eq_zero_of_linIndep R u v hSumR hLIu r₀ hr₀)
  · have hSumAdj : ∑ r ∈ R, Matrix.vecMulVec (v r) (star (u r)) = 0 := by
      have hAdj := congrArg Matrix.conjTranspose hSumR
      rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_zero] at hAdj
      have hTerm : ∀ r : Label B,
          (Matrix.vecMulVec (u r) (star (v r)))ᴴ = Matrix.vecMulVec (v r) (star (u r)) := by
        intro r; ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      simpa only [hTerm] using hAdj
    exact hu₀ (vec_eq_zero_of_sum_vecMulVec_eq_zero_of_linIndep R v u hSumAdj hLIv r₀ hr₀)

/-- **`s = 0` SPECIALIZATION (`ctx_false_of_pure_omega_coarrival_linIndep`, ZERO CLOCK PREMISE!):** -/
theorem ctx_false_of_pure_omega_coarrival_linIndep (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (i j : Label B) (hij : i.1 ≠ j.1)
    (R : Finset (Label B))
    (hCover : ∀ r : Label B, r ∉ R →
      (matterBlock ctx.T r i).mulVec ψ = 0 ∨ (matterBlock ctx.T r j).mulVec ψ = 0)
    (r₀ : Label B) (hr₀ : r₀ ∈ R)
    (hu₀ : (matterBlock ctx.T r₀ i).mulVec ψ ≠ 0)
    (hv₀ : (matterBlock ctx.T r₀ j).mulVec ψ ≠ 0)
    (hLI : LinearIndependent ℂ (fun r : R => (matterBlock ctx.T r.1 i).mulVec ψ) ∨
           LinearIndependent ℂ (fun r : R => (matterBlock ctx.T r.1 j).mulVec ψ)) :
    False := by
  have h := ctx_false_of_pure_omega_clocked_coarrival_linIndep ctx ψ hPure H hKern hNoCross
    i j hij 0 R
  simp only [pow_zero, Matrix.one_mulVec] at h
  exact h hCover r₀ hr₀ hu₀ hv₀ hLI

/-- **PURE-STATE EXACT TWO-ROW NON-COLLINEAR COARRIVAL ⇒ UNCONDITIONAL `False` (CLOSES `V1 + om_pure` AT `s = 0`!):**
Whenever a cross-order pair `(i, j)` coarrives on a pure state `ω = |ψ⟩⟨ψ|` at two distinct rows
`r₁ ≠ r₂` (every `r' ∉ {r₁, r₂}` has `T_{r',i} ψ = 0 ∨ T_{r',j} ψ = 0`), if `T_{r₁,i} ψ, T_{r₂,i} ψ`
are NOT collinear OR `T_{r₁,j} ψ, T_{r₂,j} ψ` are NOT collinear, then `False`! -/
theorem ctx_false_of_pure_omega_twoRow_noncollinear (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r₁ r₂ i j : Label B) (hrne : r₁ ≠ r₂) (hij : i.1 ≠ j.1)
    (hCover : ∀ r : Label B, r ≠ r₁ → r ≠ r₂ →
      (matterBlock ctx.T r i).mulVec ψ = 0 ∨ (matterBlock ctx.T r j).mulVec ψ = 0)
    (hu₁ : (matterBlock ctx.T r₁ i).mulVec ψ ≠ 0)
    (hv₁ : (matterBlock ctx.T r₁ j).mulVec ψ ≠ 0)
    (hNonCol :
      (¬ ∃ α : ℂ, (matterBlock ctx.T r₂ i).mulVec ψ = α • (matterBlock ctx.T r₁ i).mulVec ψ) ∨
      (¬ ∃ β : ℂ, (matterBlock ctx.T r₂ j).mulVec ψ = β • (matterBlock ctx.T r₁ j).mulVec ψ)) :
    False := by
  let R : Finset (Label B) := {r₁, r₂}
  have hr₁Mem : r₁ ∈ R := by simp [R]
  have hCovR : ∀ r : Label B, r ∉ R →
      (matterBlock ctx.T r i).mulVec ψ = 0 ∨ (matterBlock ctx.T r j).mulVec ψ = 0 := by
    intro r hr
    simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact hCover r hr.1 hr.2
  have hPairLI : ∀ (f : Label B → Path → ℂ),
      f r₁ ≠ 0 → (¬ ∃ α : ℂ, f r₂ = α • f r₁) →
      LinearIndependent ℂ (fun r : R => f r.1) := by
    intro f hf1 hnc
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hSum : g ⟨r₁, hr₁Mem⟩ • f r₁ + g ⟨r₂, by simp [R]⟩ • f r₂ = 0 := by
      have hU : (Finset.univ : Finset R) = {⟨r₁, hr₁Mem⟩, ⟨r₂, by simp [R]⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        simpa [R] using hx
      have hNeSub : (⟨r₁, hr₁Mem⟩ : R) ≠ ⟨r₂, by simp [R]⟩ := fun h =>
        hrne (congrArg Subtype.val h)
      rw [hU, Finset.sum_pair hNeSub] at hg
      exact hg
    have hg2 : g ⟨r₂, by simp [R]⟩ = 0 := by
      by_contra h2
      apply hnc
      refine ⟨-(g ⟨r₁, hr₁Mem⟩ / g ⟨r₂, by simp [R]⟩), ?_⟩
      have h1 : g ⟨r₂, by simp [R]⟩ • f r₂ = -(g ⟨r₁, hr₁Mem⟩ • f r₁) :=
        eq_neg_of_add_eq_zero_right hSum
      have h2' := congrArg (fun v => (g ⟨r₂, by simp [R]⟩)⁻¹ • v) h1
      dsimp only at h2'
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_neg, smul_smul] at h2'
      simpa [div_eq_mul_inv, mul_comm, neg_smul] using h2'
    rw [hg2, zero_smul, add_zero] at hSum
    have hg1 : g ⟨r₁, hr₁Mem⟩ = 0 := (smul_eq_zero.mp hSum).resolve_right hf1
    intro ⟨x, hx⟩
    have hx' : x = r₁ ∨ x = r₂ := by simpa [R] using hx
    rcases hx' with rfl | rfl
    · exact hg1
    · exact hg2
  apply ctx_false_of_pure_omega_coarrival_linIndep ctx ψ hPure H hKern hNoCross i j hij
    R hCovR r₁ hr₁Mem hu₁ hv₁
  rcases hNonCol with hNCu | hNCv
  · exact Or.inl (hPairLI (fun r => (matterBlock ctx.T r i).mulVec ψ) hu₁ hNCu)
  · exact Or.inr (hPairLI (fun r => (matterBlock ctx.T r j).mulVec ψ) hv₁ hNCv)

/-- **POSITIVE STRUCTURAL RIGIDITY (`ctx_pure_omega_twoRow_forces_collinear`):**
On ANY surviving pure-state exact 2-row coarrival (`r₁ ≠ r₂`), `u r₂ = α • u r₁` AND
`v r₂ = β • v r₁` with `1 + α * star β = 0` AND `star (v r₁) ⬝ᵥ u r₁ = 0`! -/
theorem ctx_pure_omega_twoRow_forces_collinear (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r₁ r₂ i j : Label B) (hrne : r₁ ≠ r₂) (hij : i.1 ≠ j.1)
    (hCover : ∀ r : Label B, r ≠ r₁ → r ≠ r₂ →
      (matterBlock ctx.T r i).mulVec ψ = 0 ∨ (matterBlock ctx.T r j).mulVec ψ = 0)
    (hu₁ : (matterBlock ctx.T r₁ i).mulVec ψ ≠ 0)
    (hv₁ : (matterBlock ctx.T r₁ j).mulVec ψ ≠ 0) :
    ∃ α β : ℂ,
      (matterBlock ctx.T r₂ i).mulVec ψ = α • (matterBlock ctx.T r₁ i).mulVec ψ ∧
      (matterBlock ctx.T r₂ j).mulVec ψ = β • (matterBlock ctx.T r₁ j).mulVec ψ ∧
      1 + α * star β = 0 ∧
      star ((matterBlock ctx.T r₁ j).mulVec ψ) ⬝ᵥ (matterBlock ctx.T r₁ i).mulVec ψ = 0 := by
  have hColU : ∃ α : ℂ, (matterBlock ctx.T r₂ i).mulVec ψ = α • (matterBlock ctx.T r₁ i).mulVec ψ := by
    by_contra hNC
    exact ctx_false_of_pure_omega_twoRow_noncollinear ctx ψ hPure H hKern hNoCross
      r₁ r₂ i j hrne hij hCover hu₁ hv₁ (Or.inl hNC)
  have hColV : ∃ β : ℂ, (matterBlock ctx.T r₂ j).mulVec ψ = β • (matterBlock ctx.T r₁ j).mulVec ψ := by
    by_contra hNC
    exact ctx_false_of_pure_omega_twoRow_noncollinear ctx ψ hPure H hKern hNoCross
      r₁ r₂ i j hrne hij hCover hu₁ hv₁ (Or.inr hNC)
  obtain ⟨α, hα⟩ := hColU
  obtain ⟨β, hβ⟩ := hColV
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · have hAnn0 := (ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij 0).2.1
    simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hAnn0
    have hSumPair : Matrix.vecMulVec ((matterBlock ctx.T r₁ i).mulVec ψ) (star ((matterBlock ctx.T r₁ j).mulVec ψ)) +
        Matrix.vecMulVec ((matterBlock ctx.T r₂ i).mulVec ψ) (star ((matterBlock ctx.T r₂ j).mulVec ψ)) = 0 := by
      have hAll : ∑ r : Label B, Matrix.vecMulVec ((matterBlock ctx.T r i).mulVec ψ) (star ((matterBlock ctx.T r j).mulVec ψ)) = 0 := by
        have hEq : ∑ r : Label B, Matrix.vecMulVec ((matterBlock ctx.T r i).mulVec ψ) (star ((matterBlock ctx.T r j).mulVec ψ)) =
            ∑ r : Label B, matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hPure, mul_vecMulVec_mul_conjTranspose]
        rwa [hEq]
      rw [← hAll]
      have hSub : ∑ r ∈ ({r₁, r₂} : Finset (Label B)),
            Matrix.vecMulVec ((matterBlock ctx.T r i).mulVec ψ) (star ((matterBlock ctx.T r j).mulVec ψ)) =
          ∑ r : Label B,
            Matrix.vecMulVec ((matterBlock ctx.T r i).mulVec ψ) (star ((matterBlock ctx.T r j).mulVec ψ)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rcases hCover r hr.1 hr.2 with h0 | h0
        · ext p q; simp [h0]
        · ext p q; simp [h0]
      rw [← hSub, Finset.sum_pair hrne]
    have ⟨p, hp⟩ : ∃ p : Path, (matterBlock ctx.T r₁ i).mulVec ψ p ≠ 0 := by
      by_contra h; push_neg at h; exact hu₁ (funext h)
    have ⟨q, hq⟩ : ∃ q : Path, (matterBlock ctx.T r₁ j).mulVec ψ q ≠ 0 := by
      by_contra h; push_neg at h; exact hv₁ (funext h)
    have hE := congrFun (congrFun hSumPair p) q
    rw [hα, hβ] at hE
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul', Matrix.zero_apply] at hE
    have hFac : (1 + α * star β) * ((matterBlock ctx.T r₁ i).mulVec ψ p * star ((matterBlock ctx.T r₁ j).mulVec ψ q)) = 0 := by
      linear_combination hE
    exact (mul_eq_zero.mp hFac).resolve_right (mul_ne_zero hp (star_ne_zero.mpr hq))
  · have hPop0 := (ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij 0).1 r₁
    simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hPop0
    rw [hPure, mul_vecMulVec_mul_conjTranspose] at hPop0
    have hTrEq : (Matrix.vecMulVec ((matterBlock ctx.T r₁ i).mulVec ψ) (star ((matterBlock ctx.T r₁ j).mulVec ψ))).trace =
        star ((matterBlock ctx.T r₁ j).mulVec ψ) ⬝ᵥ (matterBlock ctx.T r₁ i).mulVec ψ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rwa [← hTrEq]

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — PURE-STATE MULTI-ROW LINEAR-INDEPENDENCE
COARRIVAL (ZERO `hScalarK`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_pure_omega_coarrival_linIndep
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hPure : ∃ ψ : Path → ℂ, m.point.matter.matrix = Matrix.vecMulVec ψ (star ψ))
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)) (ψ : Path → ℂ),
        ctx.ω = m.point.matter →
        ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ∃ (i j : Label (Fin rest)), i.1 ≠ j.1 ∧ ∃ (s : ℕ) (R : Finset (Label (Fin rest))),
            (∀ r : Label (Fin rest), r ∉ R →
              (matterBlock ctx.T r i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) = 0 ∨
              (matterBlock ctx.T r j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) = 0) ∧
            ∃ r₀ ∈ R,
              (matterBlock ctx.T r₀ i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) ≠ 0 ∧
              (matterBlock ctx.T r₀ j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) ≠ 0 ∧
              (LinearIndependent ℂ
                (fun r : R => (matterBlock ctx.T r.1 i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ)) ∨
               LinearIndependent ℂ
                (fun r : R => (matterBlock ctx.T r.1 j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ)))) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨ψ, hψ⟩ := hPure
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hPureCtx : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) := by rw [hω]; exact hψ
  obtain ⟨H, hKern, hNoCross, i, j, hij, s, R, hCov, r₀, hr₀, hu₀, hv₀, hLI⟩ :=
    hChart rest hrest e hOrder ctx ψ hω hPureCtx hT
  have hFalse := ctx_false_of_pure_omega_clocked_coarrival_linIndep ctx ψ hPureCtx H hKern hNoCross
    i j hij s R hCov r₀ hr₀ hu₀ hv₀ hLI
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 2: UNCONDITIONAL Arbitrary-`|B|` Product-Unitary Direct `False` & Arbitrary-Length One-Site Circuit PPT Closure -/

/-- **UNCONDITIONAL ARBITRARY-`|B|` PRODUCT-UNITARY DIRECT `False` (ALL RANKS `rk(ω) ∈ {1,2,3,4}`,
ZERO CLOCKS, ZERO `hScalarK`, ZERO `hDiagNN`, ZERO `hBranch`!):** -/
theorem ctx_false_of_product_unitary_nocross (ctx : QuantumContext B)
    (U_m : Matter) (hUm : U_mᴴ * U_m = 1) (V_b : BusMat B)
    (hProd : ctx.T = U_m ⊗ₖ V_b)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    False := by
  have hBlk : ∀ r c : Label B, matterBlock ctx.T r c = V_b r c • U_m := by
    intro r c; ext p q; rw [hProd]; simp [matterBlock, Matrix.kroneckerMap_apply, mul_comm]
  -- Derive `K * ω = ± ω` directly from `hCompare` and `T = U_m ⊗ V_b`!
  have hScK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
    let b₀ : B := Classical.arbitrary B
    let i₀ : Label B := (0, b₀)
    have hBlkCmp := congrArg (fun M : Gate B => matterBlock M i₀ i₀) hCompare
    dsimp only at hBlkCmp
    rw [matterBlock_mul, matterBlock_kronecker] at hBlkCmp
    have hRHS : matterBlock ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) i₀ i₀ =
        f i₀ • (K * ctx.ω.matrix) := by
      ext p q; simp [matterBlock, Matrix.kroneckerMap_apply, mul_comm]
    have hLHS1 : ∑ k : Label B, matterBlock (reachedOrderReflection ctx) i₀ k *
        matterBlock (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) k i₀ =
        matterBlock (reachedOrderReflection ctx) i₀ i₀ * ctx.ω.matrix := by
      rw [Finset.sum_eq_single i₀]
      · rw [matterBlock_kronecker]; simp
      · intro k _ hki; rw [matterBlock_kronecker, Matrix.one_apply_ne hki]; simp
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hJ : matterBlock (reachedOrderReflection ctx) i₀ i₀ =
        (∑ r : Label B, (if r.1 = 0 then (1 : ℂ) else -1) * (star (V_b r i₀) * V_b r i₀)) • (1 : Matter) := by
      dsimp only [reachedOrderReflection]
      rw [matterBlock_mul]
      have hTerm : ∀ r : Label B,
          matterBlock (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst) i₀ r * matterBlock ctx.T r i₀ =
          ((if r.1 = 0 then (1 : ℂ) else -1) * (star (V_b r i₀) * V_b r i₀)) • (1 : Matter) := by
        intro r
        rw [matterBlock_mul, Finset.sum_eq_single r]
        · have hTh : matterBlock ctx.Tᴴ i₀ r = star (V_b r i₀) • U_mᴴ := by
            ext p q; rw [hProd]; simp [matterBlock, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', mul_comm]
          have hZ : matterBlock (outputOrderSign (M := Label B) Prod.fst) r r =
              (if r.1 = 0 then (1 : ℂ) else -1) • (1 : Matter) := by
            ext p q
            by_cases hpq : p = q
            · subst hpq; by_cases hr : r.1 = 0 <;> simp [matterBlock, outputOrderSign, hr]
            · by_cases hr : r.1 = 0 <;> simp [matterBlock, outputOrderSign, hpq, hr]
          rw [hTh, hZ, hBlk r i₀]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hUm, smul_smul]
          congr 1; ring
        · intro k _ hkr
          have hZ0 : matterBlock (outputOrderSign (M := Label B) Prod.fst) k r = 0 := by
            ext p q; simp [matterBlock, outputOrderSign, hkr]
          rw [hZ0, Matrix.mul_zero]
        · intro h; exact (h (Finset.mem_univ r)).elim
      simp only [hTerm, ← Finset.sum_smul]
    rw [hLHS1, hJ, Matrix.smul_mul, Matrix.one_mul] at hBlkCmp
    let lam : ℂ := f i₀ * ∑ r : Label B, (if r.1 = 0 then (1 : ℂ) else -1) * (star (V_b r i₀) * V_b r i₀)
    have hKOm : K * ctx.ω.matrix = lam • ctx.ω.matrix := by
      have hfi2 : f i₀ * f i₀ = 1 := by rcases hf i₀ with h | h <;> rw [h] <;> norm_num
      have h1 := congrArg (fun M : Matter => f i₀ • M) hBlkCmp
      dsimp only at h1
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [smul_smul, smul_smul, hfi2, one_smul] at h1
      exact h1.symm
    have hLamSq : lam * lam = 1 := by
      have h1 : (lam * lam) • ctx.ω.matrix = ctx.ω.matrix := by
        calc (lam * lam) • ctx.ω.matrix = lam • (lam • ctx.ω.matrix) := by rw [smul_smul]
          _ = lam • (K * ctx.ω.matrix) := by rw [← hKOm]
          _ = K * (lam • ctx.ω.matrix) := by rw [Matrix.mul_smul]
          _ = K * (K * ctx.ω.matrix) := by rw [← hKOm]
          _ = (K * K) * ctx.ω.matrix := by rw [Matrix.mul_assoc]
          _ = ctx.ω.matrix := hSq
      have hTr := congrArg Matrix.trace h1
      rw [Matrix.trace_smul, smul_eq_mul, ctx.ω.trace_one, mul_one] at hTr
      exact hTr
    rcases mul_eq_zero.mp (show (lam - 1) * (lam + 1) = 0 by linear_combination hLamSq) with h1 | hm1
    · left; rw [hKOm, sub_eq_zero.mp h1, one_smul]
    · right; rw [hKOm, eq_neg_of_add_eq_zero_left hm1, neg_one_smul]
  -- Forced coarrival gives `(r, i, j)` with `V_b r i ≠ 0 ∧ V_b r j ≠ 0`, hence scalar Gram at `s = 0`!
  obtain ⟨r, i, j, hi0, hj1, _hfij, _hDi, _hDj, hTi, hTj⟩ :=
    ctx_exists_sameSign_crossOrder_coarrival_of_scalarK ctx H hH hd hne hKern K f hf hOpp
      hK hComm hSq hCompare hScK
  have hVi : V_b r i ≠ 0 := fun h0 => hTi (by rw [hBlk r i, h0, zero_smul, Matrix.zero_mul])
  have hVj : V_b r j ≠ 0 := fun h0 => hTj (by rw [hBlk r j, h0, zero_smul, Matrix.zero_mul])
  have hGram : (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
      (star (V_b r j) * V_b r i) • ((clockOp ctx 1 ^ 0) * (clockOp ctx 0 ^ 0)ᴴ) := by
    rw [hBlk r j, hBlk r i, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hUm]
    simp
  exact ctx_false_of_coarrival_gram_proportional_relClock ctx H hKern hNoCross r i j hi0 hj1
    0 (star (V_b r j) * V_b r i) (mul_ne_zero (star_ne_zero.mpr hVj) hVi) (Or.inl hGram)

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — ARBITRARY-`|B|` PRODUCT UNITARY
(ZERO CLOCKS, ZERO `hScalarK`, ZERO `hDiagNN`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_product_unitary
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        (∃ (U_m : Matter) (V_b : BusMat (Fin rest)), U_mᴴ * U_m = 1 ∧ ctx.T = U_m ⊗ₖ V_b) ∧
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0)) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨⟨U_m, V_b, hUm, hProd⟩, H, hH, hd, hne, hKern, hNoCross⟩ :=
    hChart rest hrest e hOrder ctx hω hT
  have hFalse := ctx_false_of_product_unitary_nocross ctx U_m hUm V_b hProd H hH hd hne hKern
    hNoCross K f hf hOpp hK hComm hSq hCompare
  exact ⟨hFalse, hFalse.elim⟩

/-! ### Arbitrary-Length One-Site Circuits (`allSiteA` / `allSiteB`) → Direct Output PPT & `11 / 1000` -/

omit [Fintype B] [Nonempty B] in
private theorem localLiftA_one :
    localLiftA (1 : CMatrix (Qubit × Label B) (Qubit × Label B)) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2
  · subst ha
    by_cases hb : b1 = b2
    · subst hb
      by_cases hm : m1 = m2
      · subst hm; simp [localLiftA_apply]
      · simp [localLiftA_apply, hm]
    · simp [localLiftA_apply, hb]
  · simp [localLiftA_apply, ha]

omit [Fintype B] [Nonempty B] in
private theorem localLiftB_one :
    localLiftB (1 : CMatrix (Qubit × Label B) (Qubit × Label B)) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2
  · subst ha
    by_cases hb : b1 = b2
    · subst hb
      by_cases hm : m1 = m2
      · subst hm; simp [localLiftB_apply]
      · simp [localLiftB_apply, hm]
    · simp [localLiftB_apply, hb]
  · simp [localLiftB_apply, ha]

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftA_mul (U V : CMatrix (Qubit × Label B) (Qubit × Label B)) :
    localLiftA U * localLiftA V = localLiftA (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, localLiftA_apply, Matrix.mul_apply]
  have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
      ((if b1 = b then (1 : ℂ) else 0) * U (a1, m1) (a, m)) *
      ((if b = b2 then (1 : ℂ) else 0) * V (a, m) (a2, m2)) =
      (if b1 = b2 then (1 : ℂ) else 0) * ∑ a : Qubit, ∑ m : Label B, U (a1, m1) (a, m) * V (a, m) (a2, m2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b1]
    · by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb]
    · intro b _ hne; refine Finset.sum_eq_zero fun m _ => ?_; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  simpa only [Fintype.sum_prod_type] using hSum

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftB_mul (U V : CMatrix (Qubit × Label B) (Qubit × Label B)) :
    localLiftB U * localLiftB V = localLiftB (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, localLiftB_apply, Matrix.mul_apply]
  have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
      ((if a1 = a then (1 : ℂ) else 0) * U (b1, m1) (b, m)) *
      ((if a = a2 then (1 : ℂ) else 0) * V (b, m) (b2, m2)) =
      (if a1 = a2 then (1 : ℂ) else 0) * ∑ b : Qubit, ∑ m : Label B, U (b1, m1) (b, m) * V (b, m) (b2, m2) := by
    rw [Finset.sum_eq_single a1]
    · by_cases ha : a1 = a2
      · subst ha; simp
      · simp [ha]
    · intro a _ hne
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
      simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ a1)).elim
  simpa only [Fintype.sum_prod_type] using hSum

omit [Nonempty B] in
private theorem localCircuit_eq_localLiftA_of_allSiteA (w : List (LocalLetter B))
    (hA : ∀ l ∈ w, ∃ U, l = .siteA U) :
    ∃ U : CMatrix (Qubit × Label B) (Qubit × Label B), localCircuit w = localLiftA U := by
  induction w with
  | nil => exact ⟨1, by simp [localCircuit, localLiftA_one]⟩
  | cons l s ih =>
    obtain ⟨Us, hUs⟩ := ih (fun x hx => hA x (List.mem_cons_of_mem l hx))
    obtain ⟨Ul, rfl⟩ := hA l (List.mem_cons_self ..)
    exact ⟨Us * Ul, by simp [localCircuit, LocalLetter.toMatrix, hUs, localLiftA_mul]⟩

omit [Nonempty B] in
private theorem localCircuit_eq_localLiftB_of_allSiteB (w : List (LocalLetter B))
    (hB : ∀ l ∈ w, ∃ V, l = .siteB V) :
    ∃ V : CMatrix (Qubit × Label B) (Qubit × Label B), localCircuit w = localLiftB V := by
  induction w with
  | nil => exact ⟨1, by simp [localCircuit, localLiftB_one]⟩
  | cons l s ih =>
    obtain ⟨Vs, hVs⟩ := ih (fun x hx => hB x (List.mem_cons_of_mem l hx))
    obtain ⟨Vl, rfl⟩ := hB l (List.mem_cons_self ..)
    exact ⟨Vs * Vl, by simp [localCircuit, LocalLetter.toMatrix, hVs, localLiftB_mul]⟩

private theorem partialTraceRight_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : CMatrix (α × β) (α × β)} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  have hH : (partialTraceRight M).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq (i, b)) (j, b)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  have hEq : star v ⬝ᵥ (partialTraceRight M).mulVec v =
      ∑ b : β, star (fun p : α × β => if p.2 = b then v p.1 else 0) ⬝ᵥ
        M.mulVec (fun p : α × β => if p.2 = b then v p.1 else 0) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceRight, Pi.star_apply, Fintype.sum_prod_type]
    have hR : ∀ b : β,
        ∑ a₁ : α, ∑ b₁ : β,
          star (if b₁ = b then v a₁ else 0) *
            ∑ a₂ : α, ∑ b₂ : β, M (a₁, b₁) (a₂, b₂) * (if b₂ = b then v a₂ else 0) =
        ∑ a₁ : α, star (v a₁) * ∑ a₂ : α, M (a₁, b) (a₂, b) * v a₂ := by
      intro b
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [ite_true]; congr 1
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b₂ _ hb₂; simp [hb₂]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro b₁ _ hb₁; simp [hb₁]
      · intro h; exact (h (Finset.mem_univ b)).elim
    have hRHS : ∑ b : β, ∑ a₁ : α, ∑ b₁ : β,
        star (if b₁ = b then v a₁ else 0) *
          ∑ a₂ : α, ∑ b₂ : β, M (a₁, b₁) (a₂, b₂) * (if b₂ = b then v a₂ else 0) =
        ∑ b : β, ∑ a₁ : α, star (v a₁) * ∑ a₂ : α, M (a₁, b) (a₂, b) * v a₂ :=
      Finset.sum_congr rfl fun b _ => hR b
    rw [hRHS]
    calc ∑ a₁ : α, star (v a₁) * ∑ a₂ : α, (∑ b : β, M (a₁, b) (a₂, b)) * v a₂
        = ∑ a₁ : α, ∑ a₂ : α, ∑ b : β, star (v a₁) * (M (a₁, b) (a₂, b) * v a₂) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a₁ : α, ∑ b : β, ∑ a₂ : α, star (v a₁) * (M (a₁, b) (a₂, b) * v a₂) :=
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = ∑ b : β, ∑ a₁ : α, ∑ a₂ : α, star (v a₁) * (M (a₁, b) (a₂, b) * v a₂) :=
          Finset.sum_comm
      _ = ∑ b : β, ∑ a₁ : α, star (v a₁) * ∑ a₂ : α, M (a₁, b) (a₂, b) * v a₂ := by
          simp only [Finset.mul_sum]
  rw [hEq]
  exact Finset.sum_nonneg fun b _ => hM.dotProduct_mulVec_nonneg _

private theorem transpose_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) : M.transpose.PosSemidef := by
  have hH : M.transpose.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq j) i
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun v => ?_⟩
  have hEq : star v ⬝ᵥ M.transpose.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  exact hM.dotProduct_mulVec_nonneg (star v)

/-- **ARBITRARY-LENGTH SITE-A-ONLY CIRCUIT ⇒ OUTPUT IS UNCONDITIONALLY PPT FOR EVERY DENSITY `ρ`!** -/
theorem terminalMatter_pt_posSemidef_of_allSiteA (ctx : QuantumContext B)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hT : ctx.T = localLiftA U) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _hSumP, hωEq⟩ := ctx.hSep
  have hTerm : ∀ (A Bq : QMat),
      partialTraceRight (localLiftA U * ((A ⊗ₖ Bq) ⊗ₖ ρ.matrix) * (localLiftA U)ᴴ) =
        partialTraceRight (U * (A ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ Bq := by
    intro A Bq
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, localLiftA_apply, star_mul']
    have hStep : ∑ r : Label B,
        ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Label B,
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Label B,
            ((if b₁ = b'' then (1 : ℂ) else 0) * U (a₁, r) (a'', m'')) *
            (A a'' a' * Bq b'' b' * ρ.matrix m'' m')) *
          ((if b₂ = b' then (1 : ℂ) else 0) * star (U (a₂, r) (a', m'))) =
        (∑ r : Label B,
          ∑ a' : Qubit, ∑ m' : Label B,
            (∑ a'' : Qubit, ∑ m'' : Label B,
              U (a₁, r) (a'', m'') * (A a'' a' * ρ.matrix m'' m')) *
            star (U (a₂, r) (a', m'))) * Bq b₁ b₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hInner : ∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Label B,
            ((if b₁ = b'' then (1 : ℂ) else 0) * U (a₁, r) (a'', m'')) *
              (A a'' a' * Bq b'' b₂ * ρ.matrix m'' m') =
            (∑ a'' : Qubit, ∑ m'' : Label B,
              U (a₁, r) (a'', m'') * (A a'' a' * ρ.matrix m'' m')) * Bq b₁ b₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m'' _ => by simp; ring
          · intro b'' _ hb''; refine Finset.sum_eq_zero fun m'' _ => ?_; simp [hb''.symm]
          · intro h; exact (h (Finset.mem_univ b₁)).elim
        rw [hInner]; simp; ring
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun m' _ => ?_
        simp [hb'.symm]
      · intro h; exact (h (Finset.mem_univ b₂)).elim
    have hStarIte : ∀ (p : Prop) [Decidable p],
        star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := fun p _ => by split_ifs <;> simp
    simpa only [hStarIte, Fintype.sum_prod_type] using hStep
  have hDecomp : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
      ∑ k : Fin n, (p k : ℂ) •
        (partialTraceRight (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ (β k).matrix.transpose) := by
    have hLin : terminalMatter ctx ρ.matrix =
        ∑ k : Fin n, (p k : ℂ) •
          (partialTraceRight (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ (β k).matrix) := by
      have hKronSum : ctx.ω.matrix ⊗ₖ ρ.matrix =
          ∑ k : Fin n, (p k : ℂ) • (((α k).matrix ⊗ₖ (β k).matrix) ⊗ₖ ρ.matrix) := by
        rw [hωEq]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.real_smul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      unfold terminalMatter
      rw [hT, hKronSum, Matrix.mul_sum, Finset.sum_mul]
      ext p1 p2
      simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS := congrFun (congrFun (hTerm (α k).matrix (β k).matrix) p1) p2
      simp only [partialTraceRight] at hS
      rw [← hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hLin, partialTranspose_sum_matter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialTranspose_smul_matter]
    congr 1
  rw [hDecomp]
  have hSumPSD : ∀ (s : Finset (Fin n)),
      (∑ k ∈ s, (p k : ℂ) •
        (partialTraceRight (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ (β k).matrix.transpose)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      refine Matrix.PosSemidef.add ?_ ih
      have hU : (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ).PosSemidef :=
        ((α k).positive.kronecker ρ.positive).mul_mul_conjTranspose_same U
      have hK : (partialTraceRight (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ
          (β k).matrix.transpose).PosSemidef :=
        (partialTraceRight_posSemidef hU).kronecker (transpose_posSemidef (β k).positive)
      have hSm : ((p k : ℝ) •
          (partialTraceRight (U * ((α k).matrix ⊗ₖ ρ.matrix) * Uᴴ) ⊗ₖ
            (β k).matrix.transpose)).PosSemidef := hK.smul (hp k)
      simpa [Complex.real_smul] using hSm
  exact hSumPSD Finset.univ

/-- **ARBITRARY-LENGTH SITE-B-ONLY CIRCUIT ⇒ OUTPUT IS UNCONDITIONALLY PPT FOR EVERY DENSITY `ρ`!** -/
theorem terminalMatter_pt_posSemidef_of_allSiteB (ctx : QuantumContext B)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hT : ctx.T = localLiftB V) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _hSumP, hωEq⟩ := ctx.hSep
  have hTerm : ∀ (A Bq : QMat),
      partialTraceRight (localLiftB V * ((A ⊗ₖ Bq) ⊗ₖ ρ.matrix) * (localLiftB V)ᴴ) =
        A ⊗ₖ partialTraceRight (V * (Bq ⊗ₖ ρ.matrix) * Vᴴ) := by
    intro A Bq
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, localLiftB_apply, star_mul']
    have hStep : ∑ r : Label B,
        ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Label B,
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Label B,
            ((if a₁ = a'' then (1 : ℂ) else 0) * V (b₁, r) (b'', m'')) *
            (A a'' a' * Bq b'' b' * ρ.matrix m'' m')) *
          ((if a₂ = a' then (1 : ℂ) else 0) * star (V (b₂, r) (b', m'))) =
        A a₁ a₂ * (∑ r : Label B,
          ∑ b' : Qubit, ∑ m' : Label B,
            (∑ b'' : Qubit, ∑ m'' : Label B,
              V (b₁, r) (b'', m'') * (Bq b'' b' * ρ.matrix m'' m')) *
            star (V (b₂, r) (b', m'))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have hInner : ∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Label B,
            ((if a₁ = a'' then (1 : ℂ) else 0) * V (b₁, r) (b'', m'')) *
              (A a'' a₂ * Bq b'' b' * ρ.matrix m'' m') =
            A a₁ a₂ * ∑ b'' : Qubit, ∑ m'' : Label B,
              V (b₁, r) (b'', m'') * (Bq b'' b' * ρ.matrix m'' m') := by
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b'' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m'' _ => by simp; ring
          · intro a'' _ ha''
            refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun m'' _ => ?_
            simp [ha''.symm]
          · intro h; exact (h (Finset.mem_univ a₁)).elim
        rw [hInner]; simp; ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
        simp [ha'.symm]
      · intro h; exact (h (Finset.mem_univ a₂)).elim
    have hStarIte : ∀ (p : Prop) [Decidable p],
        star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := fun p _ => by split_ifs <;> simp
    simpa only [hStarIte, Fintype.sum_prod_type] using hStep
  have hDecomp : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
      ∑ k : Fin n, (p k : ℂ) •
        ((α k).matrix ⊗ₖ (partialTraceRight (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ)).transpose) := by
    have hLin : terminalMatter ctx ρ.matrix =
        ∑ k : Fin n, (p k : ℂ) •
          ((α k).matrix ⊗ₖ partialTraceRight (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ)) := by
      have hKronSum : ctx.ω.matrix ⊗ₖ ρ.matrix =
          ∑ k : Fin n, (p k : ℂ) • (((α k).matrix ⊗ₖ (β k).matrix) ⊗ₖ ρ.matrix) := by
        rw [hωEq]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.real_smul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      unfold terminalMatter
      rw [hT, hKronSum, Matrix.mul_sum, Finset.sum_mul]
      ext p1 p2
      simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS := congrFun (congrFun (hTerm (α k).matrix (β k).matrix) p1) p2
      simp only [partialTraceRight] at hS
      rw [← hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hLin, partialTranspose_sum_matter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialTranspose_smul_matter]
    congr 1
  rw [hDecomp]
  have hSumPSD : ∀ (s : Finset (Fin n)),
      (∑ k ∈ s, (p k : ℂ) •
        ((α k).matrix ⊗ₖ (partialTraceRight (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ)).transpose)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      refine Matrix.PosSemidef.add ?_ ih
      have hV : (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ).PosSemidef :=
        ((β k).positive.kronecker ρ.positive).mul_mul_conjTranspose_same V
      have hK : ((α k).matrix ⊗ₖ
          (partialTraceRight (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ)).transpose).PosSemidef :=
        (α k).positive.kronecker (transpose_posSemidef (partialTraceRight_posSemidef hV))
      have hSm : ((p k : ℝ) •
          ((α k).matrix ⊗ₖ
            (partialTraceRight (V * ((β k).matrix ⊗ₖ ρ.matrix) * Vᴴ)).transpose)).PosSemidef :=
        hK.smul (hp k)
      simpa [Complex.real_smul] using hSm
  exact hSumPSD Finset.univ

/-- **UNCONDITIONAL STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — ARBITRARY-LENGTH ONE-SITE CIRCUIT
(`allSiteA` OR `allSiteB`, ZERO `hBranch`, ZERO `hDiagNN`, ZERO `H`, ZERO `hNoCross`, ZERO `K`,
ZERO CLOCKS, ALL RANKS `rk(ω) ∈ {1, 2, 3, 4}`!):** -/
theorem quantum_not_gie_of_allSiteA_or_allSiteB_word
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hOneSite : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (wordLetters : List (LocalLetter (Fin rest))),
        localCircuit wordLetters = reindexedCircuit m e m.core.word →
        (∀ l ∈ wordLetters, ∃ U, l = .siteA U) ∨
        (∀ l ∈ wordLetters, ∃ V, l = .siteB V)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, wordLetters, _tL,
    _hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, hCirc, _hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hCircEq : localCircuit wordLetters = reindexedCircuit m e m.core.word := hCirc.trans hT
  have hPT : (Classification.partialTranspose
      (terminalMatter ctx (m.point.mediator.reindex e).matrix)).PosSemidef := by
    rcases hOneSite rest hrest e hOrder wordLetters hCircEq with hA | hB'
    · obtain ⟨U, hU⟩ := localCircuit_eq_localLiftA_of_allSiteA wordLetters hA
      exact terminalMatter_pt_posSemidef_of_allSiteA ctx U (hCirc.symm.trans hU) _
    · obtain ⟨V, hV⟩ := localCircuit_eq_localLiftB_of_allSiteB wordLetters hB'
      exact terminalMatter_pt_posSemidef_of_allSiteB ctx V (hCirc.symm.trans hV) _
  have hShift : (Classification.partialTranspose
      (terminalMatter ctx (m.point.mediator.reindex e).matrix) +
      (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef :=
    Matrix.PosSemidef.add hPT (Matrix.PosSemidef.one.smul (by norm_num))
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx (m.point.mediator.reindex e) hOut.symm hShift

/-! ## Section 3: Higher-Rank (`rk(ω) ∈ {2, 3, 4}`) Separable Relative-Clock Law, Orbit Proportionality, & Full-Rank Block Vanishing -/

private theorem posSemidef_mulVec_zero_of_quad_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) (v : ι → ℂ) (h0 : star v ⬝ᵥ M.mulVec v = 0) :
    M.mulVec v = 0 := by
  have hH : M.IsHermitian := hM.isHermitian
  have hSymm : ∀ x y : ι → ℂ, star y ⬝ᵥ M.mulVec x = star (star x ⬝ᵥ M.mulVec y) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M i j) = M j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
    rw [star_star, hij]; ring
  have hZeroIP : ∀ w : ι → ℂ, star w ⬝ᵥ M.mulVec v = 0 := by
    intro w
    have hReZero : ∀ u : ι → ℂ, (star u ⬝ᵥ M.mulVec v).re = 0 := by
      intro u
      have hQuad : ∀ t : ℝ,
          0 ≤ (2 * t) * (star u ⬝ᵥ M.mulVec v).re + t ^ 2 * (star u ⬝ᵥ M.mulVec u).re := by
        intro t
        let z : ι → ℂ := v + (t : ℂ) • u
        have hNN : 0 ≤ (star z ⬝ᵥ M.mulVec z).re :=
          (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg z)).1
        have hExp : star z ⬝ᵥ M.mulVec z =
            (star v ⬝ᵥ M.mulVec v) + (t : ℂ) * (star v ⬝ᵥ M.mulVec u) +
            (t : ℂ) * (star u ⬝ᵥ M.mulVec v) + ((t * t : ℝ) : ℂ) * (star u ⬝ᵥ M.mulVec u) := by
          have hStarZ : star z = star v + (t : ℂ) • star u := by ext i; simp [z, Complex.conj_ofReal]
          have hMz : M.mulVec z = M.mulVec v + (t : ℂ) • M.mulVec u := by
            simp [z, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [hStarZ, hMz, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
          ring
        rw [hExp, h0, zero_add, hSymm u v] at hNN
        have hRe : (((t : ℂ) * star (star u ⬝ᵥ M.mulVec v) +
            (t : ℂ) * (star u ⬝ᵥ M.mulVec v) +
            ((t * t : ℝ) : ℂ) * (star u ⬝ᵥ M.mulVec u)).re) =
            (2 * t) * (star u ⬝ᵥ M.mulVec v).re + t ^ 2 * (star u ⬝ᵥ M.mulVec u).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rwa [← hRe]
      set a : ℝ := (star u ⬝ᵥ M.mulVec v).re
      set b : ℝ := (star u ⬝ᵥ M.mulVec u).re
      by_contra ha
      have h1 := hQuad (-a / (|b| + 1))
      have hb_pos : 0 < |b| + 1 := by positivity
      have hStep : (-a / (|b| + 1)) ^ 2 * b ≤ (-a / (|b| + 1)) ^ 2 * (|b| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) (sq_nonneg _)
      have hId : (2 * (-a / (|b| + 1))) * a + (-a / (|b| + 1)) ^ 2 * (|b| + 1) =
          -(a ^ 2 / (|b| + 1)) := by field_simp [ne_of_gt hb_pos]; ring
      have hNeg : -(a ^ 2 / (|b| + 1)) < 0 := by
        have := div_pos (sq_pos_of_ne_zero ha) hb_pos; linarith
      linarith
    have hRe := hReZero w
    have hIm : (star w ⬝ᵥ M.mulVec v).im = 0 := by
      have hI := hReZero (Complex.I • w)
      have hEq : star (Complex.I • w) ⬝ᵥ M.mulVec v = (-Complex.I) * (star w ⬝ᵥ M.mulVec v) := by
        have hS : star (Complex.I • w) = (-Complex.I) • star w := by ext i; simp
        rw [hS, smul_dotProduct, smul_eq_mul]
      rw [hEq] at hI
      simpa [Complex.mul_re] using hI
    exact Complex.ext hRe hIm
  ext i
  have hE := hZeroIP (Pi.single i 1)
  have hLHS : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec v = (M.mulVec v) i := by
    simp [dotProduct, Pi.single_apply]
  rwa [hLHS] at hE

/-- **SEPARABLE RELATIVE-CLOCK NON-SCALAR LAW (ALL RANKS `rk(ω) ∈ {1, 2, 3, 4}`, ZERO `hNoCross`, ZERO `H`!):**
Directly from `ctx.hSep + ctx.hTO_not_same_ray_A + ctx.hTO_not_prop.1`, NO `QuantumContext` can
satisfy `(relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix`! -/
theorem ctx_false_of_relativeClockAB_scalar_on_omega_nocross (ctx : QuantumContext B)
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
    have hAdj : Uᴴ = RAᴴ ⊗ₖ RBᴴ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [U, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hAdj]
    change (RAᴴ ⊗ₖ RBᴴ) * (RA ⊗ₖ RB) = 1
    rw [← Matrix.mul_kronecker_mul, hRAl, hRBl]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2
    · subst ha; by_cases hb : b1 = b2
      · subst hb; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, hb]
    · simp [Matrix.kroneckerMap_apply, ha]
  have hcNe : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at hFix
    have hω0 : ctx.ω.matrix = 0 := by
      calc ctx.ω.matrix = (Uᴴ * U) * ctx.ω.matrix := by rw [hUl, Matrix.one_mul]
        _ = Uᴴ * (U * ctx.ω.matrix) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hFix, Matrix.mul_zero]
    have hTr := ctx.ω.trace_one
    rw [hω0, Matrix.trace_zero] at hTr
    exact zero_ne_one hTr
  obtain ⟨n, p, α, β, hp, _hSumP, hωEq⟩ := ctx.hSep
  let M : Matter := U - c • (1 : Matter)
  have hMω : M * ctx.ω.matrix = 0 := by
    dsimp only [M]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hFix, sub_self]
  have hTrForm : ∀ (D : Matter), (Mᴴ * M * D).trace =
      ∑ k : Path, star (fun q => Mᴴ q k) ⬝ᵥ D.mulVec (fun q => Mᴴ q k) := by
    intro D
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [star_star]; ring
  have hTermNN (k : Fin n) : 0 ≤ ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re := by
    rw [hTrForm, Complex.re_sum]
    have hPSD := (α k).positive.kronecker (β k).positive
    exact Finset.sum_nonneg fun x _ => (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg _)).1
  have hSumRe0 : ∑ k : Fin n, p k * ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re = 0 := by
    have hTr0 : (Mᴴ * M * ctx.ω.matrix).trace = 0 := by
      rw [Matrix.mul_assoc, hMω, Matrix.mul_zero, Matrix.trace_zero]
    have hExp : (Mᴴ * M * ctx.ω.matrix).trace =
        ∑ k : Fin n, (p k : ℂ) * (Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace := by
      rw [hωEq, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    rw [hExp] at hTr0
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
      have hProd0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hTermNN j))).mp
        hSumRe0 k (Finset.mem_univ k)
      have hRe0 : ((Mᴴ * M * ((α k).matrix ⊗ₖ (β k).matrix)).trace).re = 0 :=
        (mul_eq_zero.mp hProd0).resolve_left hpkPos.ne'
      have hPSD := (α k).positive.kronecker (β k).positive
      have hMk : M * ((α k).matrix ⊗ₖ (β k).matrix) = 0 := by
        rw [hTrForm, Complex.re_sum] at hRe0
        have hCol0 : ∀ x : Path, ((α k).matrix ⊗ₖ (β k).matrix).mulVec (fun q => Mᴴ q x) = 0 := by
          intro x
          have hReX := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
            (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg _)).1)).mp hRe0 x (Finset.mem_univ x)
          have hImX := (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg (fun q => Mᴴ q x))).2
          exact posSemidef_mulVec_zero_of_quad_zero hPSD _ (Complex.ext hReX hImX.symm)
        have hDMh : ((α k).matrix ⊗ₖ (β k).matrix) * Mᴴ = 0 := by
          ext a x; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (hCol0 x) a
        have hAdj := congrArg Matrix.conjTranspose hDMh
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
          hPSD.isHermitian.eq] at hAdj
        exact hAdj
      have hUk : (RA * (α k).matrix) ⊗ₖ (RB * (β k).matrix) = c • ((α k).matrix ⊗ₖ (β k).matrix) := by
        have h1 : U * ((α k).matrix ⊗ₖ (β k).matrix) = c • ((α k).matrix ⊗ₖ (β k).matrix) := by
          dsimp only [M] at hMk
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hMk
          exact sub_eq_zero.mp hMk
        rwa [← Matrix.mul_kronecker_mul] at h1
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
        field_simp [hγNe]; linear_combination hE
      have hTrA2 : ((α k).matrix * (α k).matrix).trace ≠ 0 := by
        intro h0
        have hRe : (((α k).matrix)ᴴ * (α k).matrix).trace.re = 0 := by
          rw [(α k).positive.isHermitian.eq, h0]; rfl
        have hSum : ∑ i : Qubit, ∑ j : Qubit, Complex.normSq ((α k).matrix j i) = 0 := by
          have hEq : (((α k).matrix)ᴴ * (α k).matrix).trace.re =
              ∑ i : Qubit, ∑ j : Qubit, Complex.normSq ((α k).matrix j i) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hc := Complex.mul_conj ((α k).matrix j i)
            rw [mul_comm] at hc
            simpa [Complex.star_def] using congrArg Complex.re hc
          rwa [← hEq]
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg _))).mp hSum a₁ (Finset.mem_univ a₁)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          Complex.normSq_nonneg _)).mp h1 a₁ (Finset.mem_univ a₁)
        exact ha₁ (Complex.normSq_eq_zero.mp h2)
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
          calc RAᴴ * (α k).matrix = (star lam * lam) • (RAᴴ * (α k).matrix) := by rw [hNormLam, one_smul]
            _ = star lam • (RAᴴ * (lam • (α k).matrix)) := by rw [Matrix.mul_smul, smul_smul]
            _ = star lam • (RAᴴ * (RA * (α k).matrix)) := by rw [← hEigA]
            _ = star lam • (α k).matrix := by rw [← Matrix.mul_assoc, hRAl, Matrix.one_mul]
        have hAdj := congrArg Matrix.conjTranspose hInvA
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (α k).positive.isHermitian.eq, Matrix.conjTranspose_smul, star_star] at hAdj
        exact hEigA.trans hAdj.symm
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hCommRA, Matrix.one_mul, Matrix.mul_one]
  have hCommOm : RA ∈ siteACommutant ctx.ω.matrix := by
    change (RA ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (RA ⊗ₖ (1 : QMat))
    rw [hωEq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simpa only [Complex.real_smul] using hCommEach k
  have hRA_ns : ∀ μ : ℂ, RA ≠ μ • (1 : QMat) := by
    intro μ hμ; apply ctx.hTO_not_prop.1 μ
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * RA := by simp only [RA, relativeClockA, Matrix.mul_assoc]
      _ = μ • ctx.LA 1 := by rw [hμ, Matrix.mul_smul, Matrix.mul_one]
  exact ctx_false_of_relativeClock_commutant_A ctx RA hRA_ns rfl hCommOm

/-- **UNIVERSAL ORBIT OFF-DIAGONAL PROPORTIONALITY (ALL `W ∈ ctx.G`, ALL RANKS `rk(ω) ∈ {1,2,3,4}`!):**
For EVERY `W ∈ ctx.G` (including `Tᴴ`, `T * D^s`, `D^s * T`), EVERY `r : Label B`, and EVERY
`a ≠ b`, `a' ≠ b'`: `H a' b' * (compressedEffect ω W r) a b = H a b * (compressedEffect ω W r) a' b'`! -/
theorem ctx_orbit_offdiag_proportional_to_H_nocross (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r : Label B)
    (a b a' b' : Label B) (hab : a ≠ b) (hab' : a' ≠ b') :
    H a' b' * compressedEffect ctx.ω.matrix W r a b =
      H a b * compressedEffect ctx.ω.matrix W r a' b' := by
  let X : BusMat B := H a' b' • Matrix.single b a (1 : ℂ) - H a b • Matrix.single b' a' (1 : ℂ)
  have hXKern : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have h1 : ¬ (b = i ∧ a = i) := fun ⟨hbi, hai⟩ => hab (hai.trans hbi.symm)
      have h2 : ¬ (b' = i ∧ a' = i) := fun ⟨hbi, hai⟩ => hab' (hai.trans hbi.symm)
      simp [h1, h2]
    · dsimp only [X]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.trace_mul_single, Matrix.trace_mul_single]
      simp only [MulOpposite.op_one, one_smul]
      ring
  have hPop := (ctx.hAnn W hW X hXKern).2 r
  dsimp only [X] at hPop
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.trace_mul_single, Matrix.trace_mul_single] at hPop
  simp only [MulOpposite.op_one, one_smul] at hPop
  exact sub_eq_zero.mp hPop

/-- Corollary: across ALL `W ∈ ctx.G`, EVERY cross-order entry of `compressedEffect ω W r` vanishes! -/
theorem ctx_orbit_crossOrder_compressedEffect_zero (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r a b : Label B) (hab : a.1 ≠ b.1) :
    compressedEffect ctx.ω.matrix W r a b = 0 := by
  have ⟨a', b', hab', hHne⟩ : ∃ a' b' : Label B, a' ≠ b' ∧ H a' b' ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hne; ext x y
    by_cases hxy : x = y
    · subst hxy; exact hd x
    · exact hall x y hxy
  have hEq := ctx_orbit_offdiag_proportional_to_H_nocross ctx H hKern W hW r a b a' b'
    (fun h => hab (congrArg Prod.fst h)) hab'
  rw [hNoCross a b hab, zero_mul] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left hHne

/-- **FULL-RANK (`rk(ω) = 4`, INJECTIVE `mulVec`) SCALAR-`K` EXACT MISMATCHED BLOCK VANISHING:**
When `ω` is full-rank (`∀ v, ctx.ω.matrix.mulVec v = 0 → v = 0`), scalar-`K` mismatch annihilation
`matterBlock ctx.T r i * ctx.ω.matrix = 0` upgrades to EXACT `matterBlock ctx.T r i = 0`! -/
theorem ctx_fullRank_scalarK_mismatched_matterBlock_eq_zero (ctx : QuantumContext B)
    (hFullRank : ∀ v : Path → ℂ, ctx.ω.matrix.mulVec v = 0 → v = 0)
    (K : Matter) (f : Label B → ℂ)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r i : Label B) :
    (K * ctx.ω.matrix = ctx.ω.matrix →
      ((r.1 = 1 ∧ f i = 1) ∨ (r.1 = 0 ∧ f i = -1)) → matterBlock ctx.T r i = 0) ∧
    (K * ctx.ω.matrix = -ctx.ω.matrix →
      ((r.1 = 0 ∧ f i = 1) ∨ (r.1 = 1 ∧ f i = -1)) → matterBlock ctx.T r i = 0) := by
  have hCancel : ∀ A : Matter, A * ctx.ω.matrix = 0 → A = 0 := by
    intro A hA0
    have hAdj := congrArg Matrix.conjTranspose hA0
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ctx.ω.positive.isHermitian.eq] at hAdj
    have hAh0 : Aᴴ = 0 := by
      ext p q
      have hCol : ctx.ω.matrix.mulVec (fun x => Aᴴ x q) = 0 := by
        ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hAdj a) q
      exact congrFun (hFullRank _ hCol) p
    have hA := congrArg Matrix.conjTranspose hAh0
    simpa using hA
  have hMis := matterBlock_mul_omega_eq_zero_of_scalarK_mismatch ctx K f hK hComm hSq hCompare r i
  exact ⟨fun hK1 hC => hCancel _ (hMis.1 hK1 hC), fun hKm1 hC => hCancel _ (hMis.2 hKm1 hC)⟩

/-! ## Section 4: Tightened Master Consumer Bridge (`11 / 1000`) -/

/-- **ROUND-13 TIGHTENED MASTER BRIDGE (`phaseDetF_nonneg_of_multirow_and_highrank_close`):**
Strictly shrinks Module #195's callback by adding:
1. Pure-state (`rk(ω) = 1`) multi-row linearly-independent coarrival at ANY `s : ℕ` (incl. `s = 0`
   2-row non-collinear `V1 + om_pure`!),
2. Arbitrary-`|B|` product-unitary `ctx.T = U_m ⊗ₖ V_b` (ALL ranks `1..4`, ZERO clocks!),
3. Arbitrary-length one-site circuits (`ctx.T = localLiftA U ∨ ctx.T = localLiftB V`, ALL ranks!),
4. Separable relative-clock scalar-on-`ω` exclusion (`(R_A ⊗ R_B) ω = c ω`),
and delegating the remaining narrowed residual directly into frozen Module #195. -/
theorem phaseDetF_nonneg_of_multirow_and_highrank_close (ctx : QuantumContext B)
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
      -- New Round-13 UNCONDITIONAL Closures (ZERO hDiagNN, ZERO hVanishT!):
      (∃ (ψ : Path → ℂ), ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) ∧
        ∃ (i j : Label B), i.1 ≠ j.1 ∧ ∃ (s : ℕ) (R : Finset (Label B)),
          (∀ r : Label B, r ∉ R →
            (matterBlock ctx.T r i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) = 0 ∨
            (matterBlock ctx.T r j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) = 0) ∧
          ∃ r₀ ∈ R,
            (matterBlock ctx.T r₀ i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) ≠ 0 ∧
            (matterBlock ctx.T r₀ j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) ≠ 0 ∧
            (LinearIndependent ℂ
              (fun r : R => (matterBlock ctx.T r.1 i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ)) ∨
             LinearIndependent ℂ
              (fun r : R => (matterBlock ctx.T r.1 j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ)))) ∨
      (∃ (U_m : Matter) (V_b : BusMat B), U_mᴴ * U_m = 1 ∧ ctx.T = U_m ⊗ₖ V_b) ∨
      (∃ U : CMatrix (Qubit × Label B) (Qubit × Label B), ctx.T = localLiftA U) ∨
      (∃ V : CMatrix (Qubit × Label B) (Qubit × Label B), ctx.T = localLiftB V) ∨
      (∃ c : ℂ, (relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix) ∨
      -- Inherited Module #195 Exits:
      ((∃ ψ : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)) ∧
        HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
      ((∃ ψ : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)) ∧
        ∃ (r i j : Label B), i.1 ≠ j.1 ∧
          matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
          matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
          ∀ r' : Label B, r' ≠ r →
            matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨
            matterBlock ctx.T r' j * ctx.ω.matrix = 0) ∨
      (∃ (r i j : Label B), i.1 ≠ j.1 ∧
        matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
        matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
        (∀ r' : Label B, r' ≠ r →
          matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨
          matterBlock ctx.T r' j * ctx.ω.matrix = 0) ∧
        ((∀ v : Path → ℂ, (matterBlock ctx.T r i).mulVec v = 0 → v = 0) ∨
         (∀ v : Path → ℂ, (matterBlock ctx.T r j).mulVec v = 0 → v = 0))) ∨
      (∃ (r i j : Label B), i.1 = 0 ∧ j.1 = 1 ∧ ∃ (s : ℕ) (c : ℂ), c ≠ 0 ∧
        ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
          c • ((clockOp ctx 1 ^ s) * (clockOp ctx 0 ^ s)ᴴ) ∨
         (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
          c • (((clockOp ctx 1 ^ s)ᴴ) * (clockOp ctx 0 ^ s)))) ∨
      (∃ W ∈ ctx.G, ∃ (i j : Label B), i.1 = 0 ∧ j.1 = 1 ∧
        ∃ X ∈ crossClockOrbitSpan ctx,
          (∃ r : Label B, ((matterBlock W r j)ᴴ * matterBlock W r i * X).trace ≠ 0) ∨
          (∑ r : Label B, matterBlock W r i * X * (matterBlock W r j)ᴴ ≠ 0)) ∨
      (∃ W ∈ ctx.G,
        (((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) ≠
          ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H)) ∨
        (∃ r : Label B,
          ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace ≠
          ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace)) ∨
      ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
      ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        ¬ ∃ (r i j : Label B),
          i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
          compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
          compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) ∨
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
  have hFromPT : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef →
      0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
    intro hPT
    have hShift : (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
      have h1 : (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
          (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef :=
        Matrix.PosSemidef.add hPT (Matrix.PosSemidef.one.smul (by norm_num))
      have hCast : ((11 / 1000 : ℝ) : ℂ) • (1 : Matter) = (11 / 1000 : ℝ) • (1 : Matter) := by
        ext p q; simp [Complex.real_smul]
      rwa [hCast]
    have hTermPSD : (terminalMatter ctx ρ.matrix).PosSemidef :=
      partialTraceRight_posSemidef ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same ctx.T)
    have hMatEq := phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000)
    have hDet := (shifted_pt_posSemidef_iff_det_nonneg (terminalMatter ctx ρ.matrix)
      hTermPSD (11 / 1000) (by norm_num)).mp hShift
    unfold phaseDetF
    rwa [hMatEq]
  rcases hExit hSplit with
    ⟨ψ, hψ, i, j, hij, s, R, hCov, r₀, hr₀, hu₀, hv₀, hLI⟩ |
    ⟨U_m, V_b, hUm, hProd⟩ | ⟨U, hU⟩ | ⟨V, hV⟩ | ⟨c, hRelFix⟩ | hMod195
  · exact (ctx_false_of_pure_omega_clocked_coarrival_linIndep ctx ψ hψ H hKern hNoCross
      i j hij s R hCov r₀ hr₀ hu₀ hv₀ hLI).elim
  · exact (ctx_false_of_product_unitary_nocross ctx U_m hUm V_b hProd H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare).elim
  · exact hFromPT (terminalMatter_pt_posSemidef_of_allSiteA ctx U hU ρ)
  · exact hFromPT (terminalMatter_pt_posSemidef_of_allSiteB ctx V hV ρ)
  · exact (ctx_false_of_relativeClockAB_scalar_on_omega_nocross ctx c hRelFix).elim
  · exact phaseDetF_nonneg_of_coarrival_clock_close ctx H hH hd hne hKern hNoCross
      K f hf hOpp hK hComm hSq hCompare ρ (fun _ => hMod195)

/-- **ROUND-13 HEADLINE SAME-LAYOUT CONSUMER EXPORT (`iggi_nocross_multirow_and_highrank_close`):** -/
theorem iggi_nocross_multirow_and_highrank_close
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
              (∃ (ψ : Path → ℂ), ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) ∧
                ∃ (i j : Label (Fin rest)), i.1 ≠ j.1 ∧ ∃ (s : ℕ) (R : Finset (Label (Fin rest))),
                  (∀ r : Label (Fin rest), r ∉ R →
                    (matterBlock ctx.T r i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) = 0 ∨
                    (matterBlock ctx.T r j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) = 0) ∧
                  ∃ r₀ ∈ R,
                    (matterBlock ctx.T r₀ i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ) ≠ 0 ∧
                    (matterBlock ctx.T r₀ j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ) ≠ 0 ∧
                    (LinearIndependent ℂ
                      (fun r : R => (matterBlock ctx.T r.1 i).mulVec ((clockOp ctx i.1 ^ s).mulVec ψ)) ∨
                     LinearIndependent ℂ
                      (fun r : R => (matterBlock ctx.T r.1 j).mulVec ((clockOp ctx j.1 ^ s).mulVec ψ)))) ∨
              (∃ (U_m : Matter) (V_b : BusMat (Fin rest)), U_mᴴ * U_m = 1 ∧ ctx.T = U_m ⊗ₖ V_b) ∨
              (∃ U : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)), ctx.T = localLiftA U) ∨
              (∃ V : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)), ctx.T = localLiftB V) ∨
              (∃ c : ℂ, (relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix) ∨
              ((∃ ψ : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)) ∧
                HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
              ((∃ ψ : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)) ∧
                ∃ (r i j : Label (Fin rest)), i.1 ≠ j.1 ∧
                  matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
                  matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
                  ∀ r' : Label (Fin rest), r' ≠ r →
                    matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨
                    matterBlock ctx.T r' j * ctx.ω.matrix = 0) ∨
              (∃ (r i j : Label (Fin rest)), i.1 ≠ j.1 ∧
                matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
                matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
                (∀ r' : Label (Fin rest), r' ≠ r →
                  matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨
                  matterBlock ctx.T r' j * ctx.ω.matrix = 0) ∧
                ((∀ v : Path → ℂ, (matterBlock ctx.T r i).mulVec v = 0 → v = 0) ∨
                 (∀ v : Path → ℂ, (matterBlock ctx.T r j).mulVec v = 0 → v = 0))) ∨
              (∃ (r i j : Label (Fin rest)), i.1 = 0 ∧ j.1 = 1 ∧ ∃ (s : ℕ) (c : ℂ), c ≠ 0 ∧
                ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
                  c • ((clockOp ctx 1 ^ s) * (clockOp ctx 0 ^ s)ᴴ) ∨
                 (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
                  c • (((clockOp ctx 1 ^ s)ᴴ) * (clockOp ctx 0 ^ s)))) ∨
              (∃ W ∈ ctx.G, ∃ (i j : Label (Fin rest)), i.1 = 0 ∧ j.1 = 1 ∧
                ∃ X ∈ crossClockOrbitSpan ctx,
                  (∃ r : Label (Fin rest), ((matterBlock W r j)ᴴ * matterBlock W r i * X).trace ≠ 0) ∨
                  (∑ r : Label (Fin rest), matterBlock W r i * X * (matterBlock W r j)ᴴ ≠ 0)) ∨
              (∃ W ∈ ctx.G,
                (((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) ≠
                  ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H)) ∨
                (∃ r : Label (Fin rest),
                  ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace ≠
                  ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace)) ∨
              ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
                HPos f H ≠ 0 ∧ HNeg f H ≠ 0) ∨
              ((K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
                ¬ ∃ (r i j : Label (Fin rest)),
                  i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
                  compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
                  compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) ∨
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
  have hF := phaseDetF_nonneg_of_multirow_and_highrank_close ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
    (fun hSplit => hExit ⟨by simpa [Fintype.card_fin] using hSplit.1, hSplit.2⟩)
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose
