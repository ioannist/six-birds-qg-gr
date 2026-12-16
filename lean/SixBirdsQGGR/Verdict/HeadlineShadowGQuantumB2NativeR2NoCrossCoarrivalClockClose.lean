import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose

/-! # Coarrival Cross-Clock Annihilation, Pure-State Automatic Scalar-`K` Collapse, & Full-Group Non-Scalar `X_0` Obstructions (Module #191)

Strictly additive thin child module importing frozen Module #190
(`HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose.lean`, SHA-256
`45e3128c7f2039db50fe5bd17577e08a4b4b67646eecc793c232c45837c49644`), advancing
`V2.V.ROWS.Q.2.IGGI_NOCROSS` under `ROUTE-IGGI-NOCROSS-GRADED-CONTRAST`:

1. **Section 1 — Pure-State (`rank(ω) = 1`) Automatic Scalar-`K` Collapse & Multi-Row Coarrival Necessity:**
   - `pure_omega_forces_scalarK`: ANY rank-1 state `ctx.ω.matrix = vecMulVec ψ (star ψ)`
     (in particular every pure product state `|ψ_A⟩⟨ψ_A| ⊗ |ψ_B⟩⟨ψ_B|`) with `Commute K ω` and
     `K * K * ω = ω` UNCONDITIONALLY forces `K * ω = ω ∨ K * ω = -ω` (ZERO `hScalarK` premise!).
   - `ctx_false_of_pure_omega_twoSign_H` & standalone model-level `11 / 1000` exclusion
     `quantum_strict_b2_r2_iggi_nocross_not_gie_of_pure_omega_twoSign_H` (ZERO `hScalarK`,
     ZERO `hNoCross`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!).
   - `ctx_false_of_pure_omega_unique_coarrival_row` & `ctx_pure_omega_forces_multiRow_coarrival`:
     every surviving pure-state strict B2 no-cross context has `H` one-sign-active AND an explicit
     same-sign cross-order pair `(i, j)` coarriving at **at least two distinct rows `r₁ ≠ r₂`**!

2. **Section 2 — Arbitrary-Rank Unique-Coarrival-Row Direct `False` Obstructions:**
   - `ctx_false_of_unique_coarrival_row_left_injective`: for arbitrary rank `ω` and arbitrary `K`,
     a unique coarrival row `r` with either `T_{r,i}` or `T_{r,j}` left-injective forces `False` at `s = 0`!
   - `ctx_false_of_unique_coarrival_row_clock_overlap`: kills orthogonal-range unique-row coarrival
     (such as `T_orth + om_ns + C1`) at any `s : ℕ` where `T_{r,i} M_s (T_{r,j})ᴴ ≠ 0`.

3. **Section 3 — `crossClockOrbitSpan`, Forced-Coarrival Orthogonality, & Relative-Clock Gram Killer:**
   - Defines `crossClockOrbitSpan ctx : Submodule ℂ Matter` spanning all `±s` clock-twisted cross-order
     states `C_0^s ω (C_1^s)ᴴ` and `(C_0^s)ᴴ ω C_1^s`.
   - `ctx_scalarK_forced_coarrival_clock_orth`: pairs Module #190's forced coarrival triple `(r, i, j)`
     directly with Module #189's `ctx_crossOrder_clock_annihilation` across the entire `crossClockOrbitSpan ctx`.
   - `ctx_false_of_coarrival_gram_proportional_relClock`: UNCONDITIONAL `False` whenever any cross-order
     Gram block `(T_{r,j})ᴴ T_{r,i}` is a nonzero scalar multiple of `C_1^s (C_0^s)ᴴ` or `(C_1^s)ᴴ C_0^s`
     (for any `s : ℕ` — `s = 0` scalar identity, `s = 1` resonant `V1 + C4` killer `Gram = (-36/125) C_1 C_0ᴴ`!).
   - `ctx_false_of_coarrival_not_orth_crossClock` & standalone `11 / 1000` returns (ZERO `hDiagNN`,
     ZERO `hBranch`!), covering `V1 + C1`, `V1 + C4_res`, `T_ZA + C4_res`, `T_ZX + C4_res`,
     `T_orth + om_ns + C1`, and non-scalar `I4`.

4. **Section 4 — Full Generated-Group `W ∈ ctx.G` Non-Scalar `K` Two-Sign `X_0` Obstructions:**
   - `twoSign_sector_balance_all_G`, `twoSign_sector_balance_T_clock_pow`, `twoSign_sector_balance_T_adj`,
     `ctx_false_of_twoSign_H_X0_G_imbalance`, and standalone `11 / 1000` export
     `quantum_strict_b2_r2_iggi_nocross_not_gie_of_twoSign_X0_G_imbalance` extending Module #190's `W = T`
     matter balance to ALL `W ∈ ctx.G` (including `T * D^s`, `T * (Dᴴ)^s`, `D^s * T`, `Tᴴ`, `Tᴴ * D^s`)
     on BOTH matter AND every population row `r`.

5. **Section 5 — Tightened Master Consumer Bridge (`11 / 1000`):**
   - `phaseDetF_nonneg_of_coarrival_clock_close` & `iggi_nocross_coarrival_clock_close` wiring all
     Round-12 exits directly into frozen Module #190 and Module #147 at literal `11 / 1000`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose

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

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Pure-State (`rank(ω) = 1`) Automatic Scalar-`K` Collapse & Multi-Row Coarrival Necessity -/

/-- **RANK-1 PURE-STATE AUTOMATIC SCALAR-`K` COLLAPSE:**
For ANY pure state `ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ)` (including every pure product state
`|ψ_A⟩⟨ψ_A| ⊗ |ψ_B⟩⟨ψ_B|`), `Commute K ctx.ω.matrix` and `K * K * ctx.ω.matrix = ctx.ω.matrix`
UNCONDITIONALLY force `K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix`! -/
theorem pure_omega_forces_scalarK (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (K : Matter) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix) :
    K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
  have hNorm : star ψ ⬝ᵥ ψ = 1 := by
    have hTr := ctx.ω.trace_one
    rw [hPure] at hTr
    have hEq : (Matrix.vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rwa [← hEq]
  have hOmMulVec : ∀ v : Path → ℂ, ctx.ω.matrix.mulVec v = (star ψ ⬝ᵥ v) • ψ := by
    intro v
    ext p
    rw [hPure]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  let lam : ℂ := star ψ ⬝ᵥ K.mulVec ψ
  have hEig : K.mulVec ψ = lam • ψ := by
    have hEq := congrArg (fun M : Matter => M.mulVec ψ) hComm.eq
    dsimp only at hEq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hOmMulVec ψ, hNorm, one_smul,
      hOmMulVec (K.mulVec ψ)] at hEq
    exact hEq
  have hKOm : K * ctx.ω.matrix = lam • ctx.ω.matrix := by
    ext p q
    rw [hPure]
    have hEntry : (K * Matrix.vecMulVec ψ (star ψ)) p q = (K.mulVec ψ) p * star (ψ q) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEntry, hEig]
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hLamSq : lam * lam = 1 := by
    have h1 : (lam * lam) • ctx.ω.matrix = ctx.ω.matrix := by
      calc (lam * lam) • ctx.ω.matrix
          = lam • (lam • ctx.ω.matrix) := by rw [smul_smul]
        _ = lam • (K * ctx.ω.matrix) := by rw [← hKOm]
        _ = K * (lam • ctx.ω.matrix) := by rw [Matrix.mul_smul]
        _ = K * (K * ctx.ω.matrix) := by rw [← hKOm]
        _ = (K * K) * ctx.ω.matrix := by rw [Matrix.mul_assoc]
        _ = ctx.ω.matrix := hSq
    have hTr := congrArg Matrix.trace h1
    rw [Matrix.trace_smul, smul_eq_mul, ctx.ω.trace_one, mul_one] at hTr
    exact hTr
  have hFac : (lam - 1) * (lam + 1) = 0 := by linear_combination hLamSq
  rcases mul_eq_zero.mp hFac with h1 | hm1
  · left
    have hL1 : lam = 1 := sub_eq_zero.mp h1
    rw [hKOm, hL1, one_smul]
  · right
    have hLm1 : lam = -1 := eq_neg_of_add_eq_zero_left hm1
    rw [hKOm, hLm1, neg_one_smul]

/-- **UNCONDITIONAL DIRECT `False` FOR PURE-STATE TWO-SIGN-ACTIVE `H` (ZERO `hScalarK`, ZERO `hNoCross`,
ZERO `hDiagNN`, ZERO `hVanishT`, ZERO CLOCK PREMISE!):** -/
theorem ctx_false_of_pure_omega_twoSign_H (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hPosNe : HPos f H ≠ 0) (hNegNe : HNeg f H ≠ 0) :
    False :=
  ctx_false_of_scalarK_twoSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare
    (pure_omega_forces_scalarK ctx ψ hPure K hComm hSq) hPosNe hNegNe

/-- **UNCONDITIONAL DIRECT `False` FOR PURE-STATE NO SAME-SIGN CROSS-ORDER COARRIVAL (ZERO `hScalarK`!):** -/
theorem ctx_false_of_pure_omega_no_sameSign_coarrival (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hNoCoarr : ¬ ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    False :=
  ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival ctx H hH hd hne hKern K f hf hOpp
    hK hComm hSq hCompare (pure_omega_forces_scalarK ctx ψ hPure K hComm hSq) hNoCoarr

/-- **UNCONDITIONAL DIRECT `False` FOR PURE-STATE UNIQUE COARRIVAL ROW (`s = 0`, ZERO CLOCK PREMISE!):**
For ANY pure state `ω = |ψ⟩⟨ψ|` and ANY cross-order pair `(i, j)` (`i.1 ≠ j.1`), if there is a
unique output row `r` where BOTH `T_{r,i} ω ≠ 0` and `T_{r,j} ω ≠ 0` (every other row `r' ≠ r` has
`T_{r',i} ω = 0 ∨ T_{r',j} ω = 0`), then `ctx_crossOrder_clock_annihilation` at `W = T, s = 0` gives
`|T_{r,i} ψ⟩⟨T_{r,j} ψ| = 0` ⇒ `T_{r,i} ω = 0 ∨ T_{r,j} ω = 0` ⇒ `False`! -/
theorem ctx_false_of_pure_omega_unique_coarrival_row (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r i j : Label B) (hij : i.1 ≠ j.1)
    (hTi : matterBlock ctx.T r i * ctx.ω.matrix ≠ 0)
    (hTj : matterBlock ctx.T r j * ctx.ω.matrix ≠ 0)
    (hUniq : ∀ r' : Label B, r' ≠ r →
      matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨ matterBlock ctx.T r' j * ctx.ω.matrix = 0) :
    False := by
  have hAnn0 := (ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij 0).2.1
  simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hAnn0
  have hSingle : matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ = 0 := by
    rw [Finset.sum_eq_single r] at hAnn0
    · exact hAnn0
    · intro r' _ hr'
      rcases hUniq r' hr' with h0 | h0
      · rw [h0, Matrix.zero_mul]
      · have h0' : ctx.ω.matrix * (matterBlock ctx.T r' j)ᴴ = 0 := by
          have hAdj := congrArg Matrix.conjTranspose h0
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
            ctx.ω.positive.isHermitian.eq] at hAdj
          exact hAdj
        rw [Matrix.mul_assoc, h0', Matrix.mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hOuter : ∀ (A C : Matter),
      A * Matrix.vecMulVec ψ (star ψ) * Cᴴ = Matrix.vecMulVec (A.mulVec ψ) (star (C.mulVec ψ)) := by
    intro A C
    ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hPure, hOuter] at hSingle
  have hTiV : (matterBlock ctx.T r i).mulVec ψ ≠ 0 := by
    intro h0; apply hTi
    rw [hPure]
    ext p q
    have hp := congrFun h0 p
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have hE : ∑ x : Path, matterBlock ctx.T r i p x * (ψ x * star (ψ q)) =
        ((matterBlock ctx.T r i).mulVec ψ p) * star (ψ q) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hE, hp]; simp
  have hTjV : (matterBlock ctx.T r j).mulVec ψ ≠ 0 := by
    intro h0; apply hTj
    rw [hPure]
    ext p q
    have hp := congrFun h0 p
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have hE : ∑ x : Path, matterBlock ctx.T r j p x * (ψ x * star (ψ q)) =
        ((matterBlock ctx.T r j).mulVec ψ p) * star (ψ q) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hE, hp]; simp
  have ⟨p, hp⟩ : ∃ p : Path, (matterBlock ctx.T r i).mulVec ψ p ≠ 0 := by
    by_contra h; push_neg at h; exact hTiV (funext h)
  have ⟨q, hq⟩ : ∃ q : Path, (matterBlock ctx.T r j).mulVec ψ q ≠ 0 := by
    by_contra h; push_neg at h; exact hTjV (funext h)
  have hEntry := congrFun (congrFun hSingle p) q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at hEntry
  rcases mul_eq_zero.mp hEntry with h1 | h2
  · exact hp h1
  · exact hq (star_eq_zero.mp h2)

/-- **POSITIVE CONTRAPOSITIVE (`ctx_pure_omega_forces_multiRow_coarrival`):**
Every surviving pure-state strict B2 no-cross context has `H` one-sign-active AND an explicit
same-sign cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1, f i = f j`) coarriving at **at least two
distinct rows `r₁ ≠ r₂`**! -/
theorem ctx_pure_omega_forces_multiRow_coarrival (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hPure : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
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
    (HPos f H = 0 ∨ HNeg f H = 0) ∧
    ∃ (r₁ r₂ i j : Label B), r₁ ≠ r₂ ∧ i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      matterBlock ctx.T r₁ i * ctx.ω.matrix ≠ 0 ∧ matterBlock ctx.T r₁ j * ctx.ω.matrix ≠ 0 ∧
      matterBlock ctx.T r₂ i * ctx.ω.matrix ≠ 0 ∧ matterBlock ctx.T r₂ j * ctx.ω.matrix ≠ 0 := by
  have hScK := pure_omega_forces_scalarK ctx ψ hPure K hComm hSq
  refine ⟨scalarK_forces_oneSign_H ctx H hH hd hne hKern K f hf hK hComm hSq hCompare hScK, ?_⟩
  obtain ⟨r₁, i, j, hi0, hj1, hfij, _hDi, _hDj, hTi1, hTj1⟩ :=
    ctx_exists_sameSign_crossOrder_coarrival_of_scalarK ctx H hH hd hne hKern K f hf hOpp
      hK hComm hSq hCompare hScK
  by_contra hNoSecond
  push_neg at hNoSecond
  apply ctx_false_of_pure_omega_unique_coarrival_row ctx ψ hPure H hKern hNoCross r₁ i j
    (by rw [hi0, hj1]; decide) hTi1 hTj1
  intro r₂ hr₂
  by_contra hBoth
  push_neg at hBoth
  exact hBoth.2 (hNoSecond r₁ r₂ i j (Ne.symm hr₂) hi0 hj1 hfij hTi1 hTj1 hBoth.1)

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — PURE-STATE TWO-SIGN-ACTIVE `H`
(ZERO `hScalarK`, ZERO `hNoCross`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_pure_omega_twoSign_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hPure : ∃ ψ : Path → ℂ, m.point.matter.matrix = Matrix.vecMulVec ψ (star ψ))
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
          HPos f H ≠ 0 ∧ HNeg f H ≠ 0) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨ψ, hψ⟩ := hPure
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hH, hd, hne, hKern, hPosNe, hNegNe⟩ :=
    hChart rest hrest e hOrder ctx K f hω hT hf hOpp hK hComm hSq hCompare
  have hPureCtx : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) := by rw [hω]; exact hψ
  have hFalse := ctx_false_of_pure_omega_twoSign_H ctx ψ hPureCtx H hH hd hne hKern
    K f hf hK hComm hSq hCompare hPosNe hNegNe
  exact ⟨hFalse, hFalse.elim⟩

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — PURE-STATE UNIQUE COARRIVAL ROW
(ZERO `hScalarK`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_pure_omega_unique_coarrival
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hPure : ∃ ψ : Path → ℂ, m.point.matter.matrix = Matrix.vecMulVec ψ (star ψ))
    (hChart : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ∃ (r i j : Label (Fin rest)), i.1 ≠ j.1 ∧
            matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
            matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
            ∀ r' : Label (Fin rest), r' ≠ r →
              matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨
              matterBlock ctx.T r' j * ctx.ω.matrix = 0) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨ψ, hψ⟩ := hPure
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hKern, hNoCross, r, i, j, hij, hTi, hTj, hUniq⟩ :=
    hChart rest hrest e hOrder ctx hω hT
  have hPureCtx : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) := by rw [hω]; exact hψ
  have hFalse := ctx_false_of_pure_omega_unique_coarrival_row ctx ψ hPureCtx H hKern hNoCross
    r i j hij hTi hTj hUniq
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 2: Arbitrary-Rank Unique-Coarrival-Row Direct `False` Obstructions -/

/-- **ARBITRARY-RANK UNIQUE COARRIVAL ROW WITH ONE LEFT-INJECTIVE BLOCK ⇒ `False` (`s = 0`):**
Works for ANY rank of `ω` (`1, 2, 3, 4`) and ANY `K` (scalar OR non-scalar!). -/
theorem ctx_false_of_unique_coarrival_row_left_injective (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r i j : Label B) (hij : i.1 ≠ j.1)
    (hTi : matterBlock ctx.T r i * ctx.ω.matrix ≠ 0)
    (hTj : matterBlock ctx.T r j * ctx.ω.matrix ≠ 0)
    (hUniq : ∀ r' : Label B, r' ≠ r →
      matterBlock ctx.T r' i * ctx.ω.matrix = 0 ∨ matterBlock ctx.T r' j * ctx.ω.matrix = 0)
    (hInj : (∀ v : Path → ℂ, (matterBlock ctx.T r i).mulVec v = 0 → v = 0) ∨
            (∀ v : Path → ℂ, (matterBlock ctx.T r j).mulVec v = 0 → v = 0)) :
    False := by
  have hAnn0 := (ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij 0).2.1
  simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hAnn0
  have hSingle : matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ = 0 := by
    rw [Finset.sum_eq_single r] at hAnn0
    · exact hAnn0
    · intro r' _ hr'
      rcases hUniq r' hr' with h0 | h0
      · rw [h0, Matrix.zero_mul]
      · have h0' : ctx.ω.matrix * (matterBlock ctx.T r' j)ᴴ = 0 := by
          have hAdj := congrArg Matrix.conjTranspose h0
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
            ctx.ω.positive.isHermitian.eq] at hAdj
          exact hAdj
        rw [Matrix.mul_assoc, h0', Matrix.mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  rcases hInj with hInjI | hInjJ
  · have hOmTj : ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ = 0 := by
      ext p q
      have hCol : (matterBlock ctx.T r i).mulVec (fun x => (ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ) x q) = 0 := by
        ext a
        have ha := congrFun (congrFun hSingle a) q
        rw [Matrix.mul_assoc] at ha
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using ha
      exact congrFun (hInjI _ hCol) p
    have hAdj := congrArg Matrix.conjTranspose hOmTj
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
      ctx.ω.positive.isHermitian.eq] at hAdj
    exact hTj hAdj
  · have hSingleAdj := congrArg Matrix.conjTranspose hSingle
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, ctx.ω.positive.isHermitian.eq] at hSingleAdj
    have hOmTi : ctx.ω.matrix * (matterBlock ctx.T r i)ᴴ = 0 := by
      ext p q
      have hCol : (matterBlock ctx.T r j).mulVec (fun x => (ctx.ω.matrix * (matterBlock ctx.T r i)ᴴ) x q) = 0 := by
        ext a
        have ha := congrFun (congrFun hSingleAdj a) q
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using ha
      exact congrFun (hInjJ _ hCol) p
    have hAdj := congrArg Matrix.conjTranspose hOmTi
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
      ctx.ω.positive.isHermitian.eq] at hAdj
    exact hTi hAdj

/-- **ARBITRARY-RANK UNIQUE COARRIVAL ROW WITH CLOCK-TWISTED OVERLAP ⇒ `False` (Closes `T_orth + om_ns + C1` at `s = 1`!):** -/
theorem ctx_false_of_unique_coarrival_row_clock_overlap (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r i j : Label B) (hij : i.1 ≠ j.1) (s : ℕ)
    (hUniqClock :
      let C : Qubit → Matter := fun q => ctx.LA q ⊗ₖ ctx.LB q
      let Mp := (C i.1 ^ s) * ctx.ω.matrix * (C j.1 ^ s)ᴴ
      let Mm := ((C i.1 ^ s)ᴴ) * ctx.ω.matrix * (C j.1 ^ s)
      ((∀ r' : Label B, r' ≠ r → matterBlock ctx.T r' i * Mp * (matterBlock ctx.T r' j)ᴴ = 0) ∧
        matterBlock ctx.T r i * Mp * (matterBlock ctx.T r j)ᴴ ≠ 0) ∨
      ((∀ r' : Label B, r' ≠ r → matterBlock ctx.T r' i * Mm * (matterBlock ctx.T r' j)ᴴ = 0) ∧
        matterBlock ctx.T r i * Mm * (matterBlock ctx.T r j)ᴴ ≠ 0)) :
    False := by
  have hAnn := ctx_crossOrder_clock_annihilation ctx H hKern hNoCross ctx.T ctx.hT_mem i j hij s
  rcases hUniqClock with ⟨hU, hNe⟩ | ⟨hU, hNe⟩
  · have hSum := hAnn.2.1
    rw [Finset.sum_eq_single r (fun r' _ hr' => hU r' hr') (fun h => (h (Finset.mem_univ r)).elim)] at hSum
    exact hNe hSum
  · have hSum := hAnn.2.2.2
    rw [Finset.sum_eq_single r (fun r' _ hr' => hU r' hr') (fun h => (h (Finset.mem_univ r)).elim)] at hSum
    exact hNe hSum

/-! ## Section 3: `crossClockOrbitSpan`, Forced-Coarrival Orthogonality, & Relative-Clock Gram Killer -/

/-- Joint clock operator `C_q = LA q ⊗ₖ LB q` on `Matter` for order `q : Qubit`. -/
def clockOp (ctx : QuantumContext B) (q : Qubit) : Matter :=
  ctx.LA q ⊗ₖ ctx.LB q

private theorem clockOp_unitary (ctx : QuantumContext B) (q : Qubit) :
    (clockOp ctx q)ᴴ * clockOp ctx q = 1 ∧ clockOp ctx q * (clockOp ctx q)ᴴ = 1 := by
  have hA := ctx.hLA_unit q
  have hB := ctx.hLB_unit q
  have hAdj : (clockOp ctx q)ᴴ = (ctx.LA q)ᴴ ⊗ₖ (ctx.LB q)ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [clockOp, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  constructor
  · rw [hAdj, clockOp, ← Matrix.mul_kronecker_mul, hA.1, hB.1]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2
    · subst ha
      by_cases hb : b1 = b2
      · subst hb; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, hb]
    · simp [Matrix.kroneckerMap_apply, ha]
  · rw [hAdj, clockOp, ← Matrix.mul_kronecker_mul, hA.2, hB.2]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2
    · subst ha
      by_cases hb : b1 = b2
      · subst hb; simp [Matrix.kroneckerMap_apply]
      · simp [Matrix.kroneckerMap_apply, hb]
    · simp [Matrix.kroneckerMap_apply, ha]

private theorem clockOp_pow_unitary (ctx : QuantumContext B) (q : Qubit) (s : ℕ) :
    (clockOp ctx q ^ s)ᴴ * (clockOp ctx q ^ s) = 1 ∧
    (clockOp ctx q ^ s) * (clockOp ctx q ^ s)ᴴ = 1 := by
  induction s with
  | zero => simp
  | succ k ih =>
    have h1 := clockOp_unitary ctx q
    rw [pow_succ, Matrix.conjTranspose_mul]
    constructor
    · calc (clockOp ctx q)ᴴ * (clockOp ctx q ^ k)ᴴ * (clockOp ctx q ^ k * clockOp ctx q)
          = (clockOp ctx q)ᴴ * ((clockOp ctx q ^ k)ᴴ * clockOp ctx q ^ k) * clockOp ctx q := by
            simp only [Matrix.mul_assoc]
        _ = (clockOp ctx q)ᴴ * clockOp ctx q := by rw [ih.1, Matrix.mul_one]
        _ = 1 := h1.1
    · calc (clockOp ctx q ^ k * clockOp ctx q) * ((clockOp ctx q)ᴴ * (clockOp ctx q ^ k)ᴴ)
          = clockOp ctx q ^ k * (clockOp ctx q * (clockOp ctx q)ᴴ) * (clockOp ctx q ^ k)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = clockOp ctx q ^ k * (clockOp ctx q ^ k)ᴴ := by rw [h1.2, Matrix.mul_one]
        _ = 1 := ih.2

/-- The `ℂ`-linear span of all cross-order clock-twisted matter states
`{ C_0^s ω (C_1^s)ᴴ | s : ℕ } ∪ { (C_0^s)ᴴ ω C_1^s | s : ℕ }`. -/
def crossClockOrbitSpan (ctx : QuantumContext B) : Submodule ℂ Matter :=
  Submodule.span ℂ
    ((Set.range fun s : ℕ => (clockOp ctx 0 ^ s) * ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ) ∪
     (Set.range fun s : ℕ => ((clockOp ctx 0 ^ s)ᴴ) * ctx.ω.matrix * (clockOp ctx 1 ^ s)))

/-- **UNIFORM CROSS-CLOCK ORBIT ANNIHILATION LAW:**
For EVERY `W ∈ ctx.G`, EVERY cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1`), and EVERY
`X ∈ crossClockOrbitSpan ctx`:
1. Every Gram operator `(matterBlock W r j)ᴴ * matterBlock W r i` is Hilbert-Schmidt orthogonal to `X`,
2. The full summed matter readout `∑ r, matterBlock W r i * X * (matterBlock W r j)ᴴ = 0`! -/
theorem ctx_crossOrder_annihilates_crossClockOrbitSpan (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j : Label B) (hi0 : i.1 = 0) (hj1 : j.1 = 1)
    (X : Matter) (hX : X ∈ crossClockOrbitSpan ctx) :
    (∀ r : Label B, ((matterBlock W r j)ᴴ * matterBlock W r i * X).trace = 0) ∧
    (∑ r : Label B, matterBlock W r i * X * (matterBlock W r j)ᴴ = 0) := by
  have hij : i.1 ≠ j.1 := by rw [hi0, hj1]; decide
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · have hAnn := ctx_crossOrder_clock_annihilation ctx H hKern hNoCross W hW i j hij s
      rw [hi0, hj1] at hAnn
      refine ⟨fun r => ?_, hAnn.2.1⟩
      have hT := hAnn.1 r
      rw [Matrix.trace_mul_comm] at hT
      simpa [clockOp, Matrix.mul_assoc] using hT
    · have hAnn := ctx_crossOrder_clock_annihilation ctx H hKern hNoCross W hW i j hij s
      rw [hi0, hj1] at hAnn
      refine ⟨fun r => ?_, hAnn.2.2.2⟩
      have hT := hAnn.2.2.1 r
      rw [Matrix.trace_mul_comm] at hT
      simpa [clockOp, Matrix.mul_assoc] using hT
  · exact ⟨fun r => by simp, by simp⟩
  · intro x y _ _ hx hy
    refine ⟨fun r => by rw [Matrix.mul_add, Matrix.trace_add, hx.1 r, hy.1 r, add_zero], ?_⟩
    have hEq : ∑ r : Label B, matterBlock W r i * (x + y) * (matterBlock W r j)ᴴ =
        (∑ r : Label B, matterBlock W r i * x * (matterBlock W r j)ᴴ) +
        (∑ r : Label B, matterBlock W r i * y * (matterBlock W r j)ᴴ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_add, Matrix.add_mul]
    rw [hEq, hx.2, hy.2, add_zero]
  · intro a x _ hx
    refine ⟨fun r => by rw [Matrix.mul_smul, Matrix.trace_smul, hx.1 r, smul_zero], ?_⟩
    have hEq : ∑ r : Label B, matterBlock W r i * (a • x) * (matterBlock W r j)ᴴ =
        a • ∑ r : Label B, matterBlock W r i * x * (matterBlock W r j)ᴴ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hEq, hx.2, smul_zero]

/-- **SCALAR-`K` FORCED COARRIVAL + CROSS-CLOCK ORBIT ORTHOGONALITY (Bridges Module #190 → #189!):**
Every surviving scalar-`K` strict B2 no-cross context possesses an explicit forced coarrival triple
`(r, i, j)` (`i.1 = 0, j.1 = 1, f i = f j, T_{r,i} ω ≠ 0, T_{r,j} ω ≠ 0`) satisfying BOTH exact
orthogonality laws on the ENTIRE `crossClockOrbitSpan ctx`! -/
theorem ctx_scalarK_forced_coarrival_clock_orth (ctx : QuantumContext B)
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
    (hScalarK : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ (r i j : Label B), i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      matterBlock ctx.T r i * ctx.ω.matrix ≠ 0 ∧
      matterBlock ctx.T r j * ctx.ω.matrix ≠ 0 ∧
      ∀ X ∈ crossClockOrbitSpan ctx,
        ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i * X).trace = 0 ∧
        (∑ r' : Label B, matterBlock ctx.T r' i * X * (matterBlock ctx.T r' j)ᴴ = 0) := by
  obtain ⟨r, i, j, hi0, hj1, hfij, _hDi, _hDj, hTi, hTj⟩ :=
    ctx_exists_sameSign_crossOrder_coarrival_of_scalarK ctx H hH hd hne hKern K f hf hOpp
      hK hComm hSq hCompare hScalarK
  refine ⟨r, i, j, hi0, hj1, hfij, hTi, hTj, fun X hX => ?_⟩
  have hAnn := ctx_crossOrder_annihilates_crossClockOrbitSpan ctx H hKern hNoCross
    ctx.T ctx.hT_mem i j hi0 hj1 X hX
  exact ⟨hAnn.1 r, hAnn.2⟩

/-- **UNCONDITIONAL DIRECT `False` — COARRIVAL GRAM BLOCK PROPORTIONAL TO RELATIVE CLOCK
(ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`, CLOSES RESONANT `V1 + C4_res` AT `s = 1` AND
SCALAR-IDENTITY GRAM AT `s = 0`!):**
Whenever ANY cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1`) and row `r` has
`(matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i = c • ((clockOp ctx 1 ^ s) * (clockOp ctx 0 ^ s)ᴴ)`
OR `= c • (((clockOp ctx 1 ^ s)ᴴ) * (clockOp ctx 0 ^ s))` with `c ≠ 0`, `False`! -/
theorem ctx_false_of_coarrival_gram_proportional_relClock (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (r i j : Label B) (hi0 : i.1 = 0) (hj1 : j.1 = 1) (s : ℕ) (c : ℂ) (hc : c ≠ 0)
    (hGram :
      (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
        c • ((clockOp ctx 1 ^ s) * (clockOp ctx 0 ^ s)ᴴ) ∨
      (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
        c • (((clockOp ctx 1 ^ s)ᴴ) * (clockOp ctx 0 ^ s))) :
    False := by
  have hU0 := clockOp_pow_unitary ctx 0 s
  have hU1 := clockOp_pow_unitary ctx 1 s
  rcases hGram with hP | hM
  · have hMem : (clockOp ctx 0 ^ s) * ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ ∈
        crossClockOrbitSpan ctx :=
      Submodule.subset_span (Or.inl ⟨s, rfl⟩)
    have hTr0 := (ctx_crossOrder_annihilates_crossClockOrbitSpan ctx H hKern hNoCross
      ctx.T ctx.hT_mem i j hi0 hj1 _ hMem).1 r
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hTr0
    have hEval : ((clockOp ctx 1 ^ s * (clockOp ctx 0 ^ s)ᴴ) *
        (clockOp ctx 0 ^ s * ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ)).trace = 1 := by
      have hSimp : (clockOp ctx 1 ^ s * (clockOp ctx 0 ^ s)ᴴ) *
          (clockOp ctx 0 ^ s * ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ) =
          clockOp ctx 1 ^ s * (ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ) := by
        calc (clockOp ctx 1 ^ s * (clockOp ctx 0 ^ s)ᴴ) *
              (clockOp ctx 0 ^ s * ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ)
            = clockOp ctx 1 ^ s * ((clockOp ctx 0 ^ s)ᴴ * clockOp ctx 0 ^ s) *
                (ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = clockOp ctx 1 ^ s * (ctx.ω.matrix * (clockOp ctx 1 ^ s)ᴴ) := by
            rw [hU0.1, Matrix.mul_one]
      rw [hSimp, Matrix.trace_mul_comm, Matrix.mul_assoc, hU1.1, Matrix.mul_one, ctx.ω.trace_one]
    rw [hEval, mul_one] at hTr0
    exact hc hTr0
  · have hMem : ((clockOp ctx 0 ^ s)ᴴ) * ctx.ω.matrix * (clockOp ctx 1 ^ s) ∈
        crossClockOrbitSpan ctx :=
      Submodule.subset_span (Or.inr ⟨s, rfl⟩)
    have hTr0 := (ctx_crossOrder_annihilates_crossClockOrbitSpan ctx H hKern hNoCross
      ctx.T ctx.hT_mem i j hi0 hj1 _ hMem).1 r
    rw [hM, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hTr0
    have hEval : (((clockOp ctx 1 ^ s)ᴴ * clockOp ctx 0 ^ s) *
        ((clockOp ctx 0 ^ s)ᴴ * ctx.ω.matrix * clockOp ctx 1 ^ s)).trace = 1 := by
      have hSimp : ((clockOp ctx 1 ^ s)ᴴ * clockOp ctx 0 ^ s) *
          ((clockOp ctx 0 ^ s)ᴴ * ctx.ω.matrix * clockOp ctx 1 ^ s) =
          (clockOp ctx 1 ^ s)ᴴ * (ctx.ω.matrix * clockOp ctx 1 ^ s) := by
        calc ((clockOp ctx 1 ^ s)ᴴ * clockOp ctx 0 ^ s) *
              ((clockOp ctx 0 ^ s)ᴴ * ctx.ω.matrix * clockOp ctx 1 ^ s)
            = (clockOp ctx 1 ^ s)ᴴ * (clockOp ctx 0 ^ s * (clockOp ctx 0 ^ s)ᴴ) *
                (ctx.ω.matrix * clockOp ctx 1 ^ s) := by simp only [Matrix.mul_assoc]
          _ = (clockOp ctx 1 ^ s)ᴴ * (ctx.ω.matrix * clockOp ctx 1 ^ s) := by
            rw [hU0.2, Matrix.mul_one]
      rw [hSimp, Matrix.trace_mul_comm, Matrix.mul_assoc, hU1.2, Matrix.mul_one, ctx.ω.trace_one]
    rw [hEval, mul_one] at hTr0
    exact hc hTr0

/-- **UNCONDITIONAL DIRECT `False` — `crossClockOrbitSpan` VIOLATION (Closes `V1+C1`, `V1+C4_res`,
`T_ZA+C4_res`, `T_ZX+C4_res`, `T_orth+om_ns+C1`, and non-scalar `I4`!):** -/
theorem ctx_false_of_coarrival_not_orth_crossClock (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j : Label B) (hi0 : i.1 = 0) (hj1 : j.1 = 1)
    (X : Matter) (hX : X ∈ crossClockOrbitSpan ctx)
    (hViol : (∃ r : Label B, ((matterBlock W r j)ᴴ * matterBlock W r i * X).trace ≠ 0) ∨
             (∑ r : Label B, matterBlock W r i * X * (matterBlock W r j)ᴴ ≠ 0)) :
    False := by
  have hAnn := ctx_crossOrder_annihilates_crossClockOrbitSpan ctx H hKern hNoCross
    W hW i j hi0 hj1 X hX
  rcases hViol with ⟨r, hr⟩ | hMat
  · exact hr (hAnn.1 r)
  · exact hMat hAnn.2

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — RELATIVE-CLOCK GRAM BLOCK
(ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_coarrival_gram_relClock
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
        ∃ (H : BusMat (Fin rest)),
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ∃ (r i j : Label (Fin rest)), i.1 = 0 ∧ j.1 = 1 ∧ ∃ (s : ℕ) (c : ℂ), c ≠ 0 ∧
            ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
              c • ((clockOp ctx 1 ^ s) * (clockOp ctx 0 ^ s)ᴴ) ∨
             (matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i =
              c • (((clockOp ctx 1 ^ s)ᴴ) * (clockOp ctx 0 ^ s)))) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hKern, hNoCross, r, i, j, hi0, hj1, s, c, hc, hGram⟩ :=
    hChart rest hrest e hOrder ctx hω hT
  have hFalse := ctx_false_of_coarrival_gram_proportional_relClock ctx H hKern hNoCross
    r i j hi0 hj1 s c hc hGram
  exact ⟨hFalse, hFalse.elim⟩

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — `crossClockOrbitSpan` VIOLATION
(ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_crossClock_violation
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
        ∃ (H : BusMat (Fin rest)),
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ∃ W ∈ ctx.G, ∃ (i j : Label (Fin rest)), i.1 = 0 ∧ j.1 = 1 ∧
            ∃ X ∈ crossClockOrbitSpan ctx,
              (∃ r : Label (Fin rest), ((matterBlock W r j)ᴴ * matterBlock W r i * X).trace ≠ 0) ∨
              (∑ r : Label (Fin rest), matterBlock W r i * X * (matterBlock W r j)ᴴ ≠ 0)) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hKern, hNoCross, W, hW, i, j, hi0, hj1, X, hX, hViol⟩ :=
    hChart rest hrest e hOrder ctx hω hT
  have hFalse := ctx_false_of_coarrival_not_orth_crossClock ctx H hKern hNoCross
    W hW i j hi0 hj1 X hX hViol
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 4: Full Generated-Group `W ∈ ctx.G` Non-Scalar `K` Two-Sign `X_0` Obstructions -/

/-- General matter readout `Tr_G(W (ω ⊗ X) Wᴴ)` for any `W : Gate B`. -/
def matterReadout (W : Gate B) (ω : Matter) (X : BusMat B) : Matter :=
  partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)

private theorem pow_mem_G' (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) :
    ∀ s : ℕ, W ^ s ∈ ctx.G
  | 0 => by simpa using ctx.hG_one
  | k + 1 => by rw [pow_succ]; exact ctx.hG_mul _ (pow_mem_G' ctx hW k) _ hW

/-- **FULL GENERATED-GROUP `X_0` SECTOR BALANCE (MATTER + EVERY POPULATION ROW `r`, ARBITRARY `W ∈ ctx.G`):**
Extends Module #190's `W = T` matter balance (`twoSign_sector_matter_balance`) to EVERY `W ∈ ctx.G`
(including `T * D^s`, `T * (Dᴴ)^s`, `D^s * T`, `Tᴴ`, `Tᴴ * D^s`) on BOTH matter AND populations! -/
theorem twoSign_sector_balance_all_G (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) :
    (((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) =
      ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H)) ∧
    (∀ r : Label B,
      ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace =
      ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace) := by
  have hX0 := twoSignProbe_mem_kernel ctx H hd hKern K f hf hK hComm hSq hCompare
  have hAnn := ctx.hAnn W hW _ hX0
  constructor
  · have hPhi0 : matterReadout W ctx.ω.matrix (twoSignProbe f H) = 0 := hAnn.1
    have hLin : matterReadout W ctx.ω.matrix (twoSignProbe f H) =
        ((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) -
        ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H) := by
      have hKron : ctx.ω.matrix ⊗ₖ twoSignProbe f H =
          ((HNeg f H * HNeg f H).trace) • (ctx.ω.matrix ⊗ₖ HPos f H) -
          ((HPos f H * HPos f H).trace) • (ctx.ω.matrix ⊗ₖ HNeg f H) := by
        ext ⟨p, a⟩ ⟨q, b⟩
        simp only [twoSignProbe, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      ext p q
      simp only [matterReadout, partialTraceRight, hKron, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hLin] at hPhi0
    exact sub_eq_zero.mp hPhi0
  · intro r
    have hPop0 := hAnn.2 r
    have hLin : (compressedEffect ctx.ω.matrix W r * twoSignProbe f H).trace =
        ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace -
        ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace := by
      dsimp only [twoSignProbe]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [hLin] at hPop0
    exact sub_eq_zero.mp hPop0

/-- Explicit specialization of `twoSign_sector_balance_all_G` to `W = ctx.T * D^s`,
`W = ctx.T * (Dᴴ)^s`, and `W = D^s * ctx.T` (kills any exact `W = T` cancellation!). -/
theorem twoSign_sector_balance_T_clock_pow (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℕ) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let α := (HNeg f H * HNeg f H).trace
    let β := (HPos f H * HPos f H).trace
    (α • matterReadout (ctx.T * D ^ s) ctx.ω.matrix (HPos f H) =
      β • matterReadout (ctx.T * D ^ s) ctx.ω.matrix (HNeg f H)) ∧
    (∀ r : Label B,
      α * (compressedEffect ctx.ω.matrix (ctx.T * D ^ s) r * HPos f H).trace =
      β * (compressedEffect ctx.ω.matrix (ctx.T * D ^ s) r * HNeg f H).trace) ∧
    (α • matterReadout (ctx.T * Dᴴ ^ s) ctx.ω.matrix (HPos f H) =
      β • matterReadout (ctx.T * Dᴴ ^ s) ctx.ω.matrix (HNeg f H)) ∧
    (∀ r : Label B,
      α * (compressedEffect ctx.ω.matrix (ctx.T * Dᴴ ^ s) r * HPos f H).trace =
      β * (compressedEffect ctx.ω.matrix (ctx.T * Dᴴ ^ s) r * HNeg f H).trace) ∧
    (α • matterReadout (D ^ s * ctx.T) ctx.ω.matrix (HPos f H) =
      β • matterReadout (D ^ s * ctx.T) ctx.ω.matrix (HNeg f H)) := by
  intro D α β
  have hDs : D ^ s ∈ ctx.G := pow_mem_G' ctx ctx.hD_mem s
  have hDhs : Dᴴ ^ s ∈ ctx.G := pow_mem_G' ctx (ctx.hG_adj D ctx.hD_mem) s
  have h1 := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare
    (ctx.T * D ^ s) (ctx.hG_mul _ ctx.hT_mem _ hDs)
  have h2 := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare
    (ctx.T * Dᴴ ^ s) (ctx.hG_mul _ ctx.hT_mem _ hDhs)
  have h3 := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare
    (D ^ s * ctx.T) (ctx.hG_mul _ hDs _ ctx.hT_mem)
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1⟩

/-- Explicit specialization of `twoSign_sector_balance_all_G` to `W = ctx.Tᴴ` and `W = ctx.Tᴴ * D^s`
(kills `T_2s_ns` on BOTH matter AND populations at `W = Tᴴ`!). -/
theorem twoSign_sector_balance_T_adj (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℕ) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let α := (HNeg f H * HNeg f H).trace
    let β := (HPos f H * HPos f H).trace
    (α • matterReadout ctx.Tᴴ ctx.ω.matrix (HPos f H) =
      β • matterReadout ctx.Tᴴ ctx.ω.matrix (HNeg f H)) ∧
    (∀ r : Label B,
      α * (compressedEffect ctx.ω.matrix ctx.Tᴴ r * HPos f H).trace =
      β * (compressedEffect ctx.ω.matrix ctx.Tᴴ r * HNeg f H).trace) ∧
    (α • matterReadout (ctx.Tᴴ * D ^ s) ctx.ω.matrix (HPos f H) =
      β • matterReadout (ctx.Tᴴ * D ^ s) ctx.ω.matrix (HNeg f H)) ∧
    (∀ r : Label B,
      α * (compressedEffect ctx.ω.matrix (ctx.Tᴴ * D ^ s) r * HPos f H).trace =
      β * (compressedEffect ctx.ω.matrix (ctx.Tᴴ * D ^ s) r * HNeg f H).trace) := by
  intro D α β
  have hTh : ctx.Tᴴ ∈ ctx.G := ctx.hG_adj ctx.T ctx.hT_mem
  have hDs : D ^ s ∈ ctx.G := pow_mem_G' ctx ctx.hD_mem s
  have h1 := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare ctx.Tᴴ hTh
  have h2 := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare
    (ctx.Tᴴ * D ^ s) (ctx.hG_mul _ hTh _ hDs)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **UNCONDITIONAL DIRECT `False` — FULL-GROUP `X_0` MATTER OR POPULATION IMBALANCE (ARBITRARY `K`!):** -/
theorem ctx_false_of_twoSign_H_X0_G_imbalance (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G)
    (hViol :
      (((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) ≠
        ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H)) ∨
      (∃ r : Label B,
        ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace ≠
        ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace)) :
    False := by
  have hBal := twoSign_sector_balance_all_G ctx H hd hKern K f hf hK hComm hSq hCompare W hW
  rcases hViol with hMat | ⟨r, hPop⟩
  · exact hMat hBal.1
  · exact hPop (hBal.2 r)

/-- **STANDALONE MODEL-LEVEL `11 / 1000` EXCLUSION — FULL-GROUP `W ∈ ctx.G` TWO-SIGN `X_0` IMBALANCE
(ARBITRARY/NON-SCALAR `K`, ZERO `hDiagNN`, ZERO `hVanishT`, ZERO `hBranch`!):** -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_twoSign_X0_G_imbalance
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
          ∃ W ∈ ctx.G,
            (((HNeg f H * HNeg f H).trace) • matterReadout W ctx.ω.matrix (HPos f H) ≠
              ((HPos f H * HPos f H).trace) • matterReadout W ctx.ω.matrix (HNeg f H)) ∨
            (∃ r : Label (Fin rest),
              ((HNeg f H * HNeg f H).trace) * (compressedEffect ctx.ω.matrix W r * HPos f H).trace ≠
              ((HPos f H * HPos f H).trace) * (compressedEffect ctx.ω.matrix W r * HNeg f H).trace)) :
    False ∧ ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _prim, _wL, _tL,
    hω, _hSing, _hPrim, _hWmap, _hTmap, _hWMem, _hTMem, _hCirc, _hTempCirc, hT, _hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  obtain ⟨H, hd, hKern, W, hW, hViol⟩ :=
    hChart rest hrest e hOrder ctx K f hω hT hf hOpp hK hComm hSq hCompare
  have hFalse := ctx_false_of_twoSign_H_X0_G_imbalance ctx H hd hKern K f hf hK hComm hSq hCompare
    W hW hViol
  exact ⟨hFalse, hFalse.elim⟩

/-! ## Section 5: Tightened Master Consumer Bridge (`11 / 1000`) -/

/-- **ROUND-12 TIGHTENED MASTER BRIDGE (`phaseDetF_nonneg_of_coarrival_clock_close`):**
Strictly shrinks Module #190's callback by adding:
1. Pure-state (`rank(ω) = 1`) two-sign-active `H` (ZERO scalar-`K` premise!),
2. Pure-state unique-coarrival-row direct `False`,
3. Arbitrary-rank left-injective unique-coarrival-row direct `False`,
4. Coarrival Gram block proportional to `C_1^s (C_0^s)ᴴ` or `(C_1^s)ᴴ C_0^s` (closes resonant `V1 + C4_res`!),
5. `crossClockOrbitSpan` violation (closes `V1 + C1`, `V1 + C4_res`, `T_ZA`, `T_ZX`, `T_orth`, `I4`),
6. Full `W ∈ ctx.G` two-sign `X_0` matter OR population imbalance (closes `T_2s_ns` across `T, Tᴴ, T*D, D*T`!),
and delegating the remaining narrowed residual directly into frozen Module #190. -/
theorem phaseDetF_nonneg_of_coarrival_clock_close (ctx : QuantumContext B)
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
      -- New Round-12 UNCONDITIONAL Direct-False Exits (ZERO hDiagNN, ZERO hVanishT!):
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
      -- Inherited Module #190 Exits (scalar-K two-sign, scalar-K no-coarrival, contrasts, W*D^s, margin):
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
  rcases hExit hSplit with
    ⟨⟨ψ, hψ⟩, hHp, hHm⟩ | ⟨⟨ψ, hψ⟩, r, i, j, hij, hTi, hTj, hUniq⟩ |
    ⟨r, i, j, hij, hTi, hTj, hUniq, hInj⟩ | ⟨r, i, j, hi0, hj1, s, c, hc, hGram⟩ |
    ⟨W, hW, i, j, hi0, hj1, X, hX, hViol⟩ | ⟨W, hW, hGViol⟩ |
    hSc2s | hScNoCoarr | hRest
  · exact (ctx_false_of_pure_omega_twoSign_H ctx ψ hψ H hH hd hne hKern K f hf hK hComm hSq
      hCompare hHp hHm).elim
  · exact (ctx_false_of_pure_omega_unique_coarrival_row ctx ψ hψ H hKern hNoCross r i j hij
      hTi hTj hUniq).elim
  · exact (ctx_false_of_unique_coarrival_row_left_injective ctx H hKern hNoCross r i j hij
      hTi hTj hUniq hInj).elim
  · exact (ctx_false_of_coarrival_gram_proportional_relClock ctx H hKern hNoCross r i j hi0 hj1
      s c hc hGram).elim
  · exact (ctx_false_of_coarrival_not_orth_crossClock ctx H hKern hNoCross W hW i j hi0 hj1
      X hX hViol).elim
  · exact (ctx_false_of_twoSign_H_X0_G_imbalance ctx H hd hKern K f hf hK hComm hSq hCompare
      W hW hGViol).elim
  · exact phaseDetF_nonneg_of_twosign_close ctx H hH hd hne hKern hNoCross K f hf hOpp
      hK hComm hSq hCompare ρ (fun _ => Or.inl hSc2s)
  · exact phaseDetF_nonneg_of_twosign_close ctx H hH hd hne hKern hNoCross K f hf hOpp
      hK hComm hSq hCompare ρ (fun _ => Or.inr (Or.inl hScNoCoarr))
  · exact phaseDetF_nonneg_of_twosign_close ctx H hH hd hne hKern hNoCross K f hf hOpp
      hK hComm hSq hCompare ρ (fun _ => Or.inr (Or.inr (Or.inr hRest)))

/-- **ROUND-12 HEADLINE SAME-LAYOUT CONSUMER EXPORT (`iggi_nocross_coarrival_clock_close`):**
Extracts the SAME layout `(rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters)`
and exact reached comparison `(K, f)` on that layout, returning
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` at literal `11 / 1000`
via frozen Module #147 (`ctx_not_gie_of_phaseDetF_nonneg`)! -/
theorem iggi_nocross_coarrival_clock_close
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
  have hF := phaseDetF_nonneg_of_coarrival_clock_close ctx H hH hd hne hKern hNoCross
    K f hf hOpp hK hComm hSq hCompare (m.point.mediator.reindex e)
    (fun hSplit => hExit ⟨by simpa [Fintype.card_fin] using hSplit.1, hSplit.2⟩)
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCoarrivalClockClose
