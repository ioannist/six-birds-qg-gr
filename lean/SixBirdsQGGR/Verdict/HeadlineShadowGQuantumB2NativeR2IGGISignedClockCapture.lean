import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCloseAll

/-! # Signed Clock-Conjugate Commutant Capture, Order-0 Kraus Decomposition & Uniform 3-Way Return for `V2.V.ROWS.Q.2.IGGI_A`

**Wave:** `WAVE-20261201-IGGI-A-SIGNED-CLOCK-CAPTURE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`

## Architecture & Scope (100% Uniform Across Arbitrary Finite Nonempty `B`, Singular & Faithful `ω`)

1. **Section 1 — 4-Dim Eigenbasis-Slice Commutant Capture & Exact 8-Dim Stacked Rank-Drop Law:**
   - Proves unconditionally (`ctx_false_of_eigenSlice_in_operatorKernelSpan_B`, `..._A`) that
     containment of ONLY the 4-dimensional off-diagonal `R_B`-eigenbasis slice
     `M₂(ℂ) ⊗ E_B(1, 0) ≤ operatorKernelSpan ctx` (or Site-A mirror `F_A(1, 0) ⊗ M₂(ℂ)`) forces
     `[1 ⊗ R_B, ω] = 0` (resp. `[R_A ⊗ 1, ω] = 0`) via trace duality + Hermiticity of `ω`,
     contradicting `ctx_false_of_relativeClock_commutant_B` / `..._A` for arbitrary-rank `ω`.
   - Proves the exact commutator-image capture laws (`ctx_false_of_commutator_in_operatorKernelSpan_B/A`).
   - Defines `stackedMatterMap W X` and `commMapB ctx` / `commMapA ctx`, proves
     `finrank (ker (commMapB ctx)) = 8`, and establishes the **exact triple equivalence**:
     - `ker (stackedMatterMap W X) ≤ ker (commMapB ctx)`
     - `↔ finrank (range (stackedMatterMap W X)) - finrank (range ((stackedMatterMap W X).domRestrict (ker (commMapB ctx)))) = 8`
     - `↔ finrank (range ((stackedMatterMap W X).prod (commMapB ctx))) = finrank (range (stackedMatterMap W X))`,
     with immediate `False` returns (`ctx_false_of_stackedMatterMap_ker_le_commB`,
     `ctx_false_of_stackedMatterMap_rank_drop_eq_eight_B`, `ctx_false_of_stackedMatterMap_stack_rank_eq_B`,
     plus exact Site-A mirrors via `ctx.swap`).

2. **Section 2 — Native Edge-Corrected Kernel Probes (`E_{ij} - (H_{ji}/H_{xy}) E_{yx}` & `E_{ij} - (H_{ji}/tr(H²)) H`):**
   - Constructs both edge-corrected kernel probes `edgeCorrectedProbePair` and `edgeCorrectedProbeProj`
     and proves unconditionally that both lie in `InQuantumShadowKernel ctx.ω.matrix ctx.T`!

3. **Section 3 — Exact Signed Clock-Conjugate Laws (`D * gᴴ`, `gᴴ`, `g * D * gᴴ`) & Order-0 Kraus Channel:**
   - Proves exact algebraic formulas for `operatorEffect (localLiftA g)ᴴ X ((Z ⊗ E) ⊗ 1)` and
     `operatorEffect (D * (localLiftA g)ᴴ) X (((LA 1 * Z * (LA 1)ᴴ) ⊗ (LB 1 * E_ab * (LB 1)ᴴ)) ⊗ 1)`
     in terms of the order-split Alice Kraus channels `orderKrausMap g X 0` and `orderKrausMap g X 1`.
   - Derives the exact `D * gᴴ - gᴴ` order-0 Kraus law:
     `orderKrausMap g X 0 ((star (lam a) * lam b) • (R_Aᴴ * Z * R_A) - Z) ⊗ₖ E_ab ∈ operatorKernelSpan ctx`
     directly from `ctx.hD_mem`, `ctx.hG_mul`, `ctx.hG_adj` (ZERO standalone `D_A` or `D_B` premise!).

4. **Section 4 — NEW UNCONDITIONAL NON-MONOMIAL STRUCTURAL CLOSURES (`S1`, `S2`, `S3`, ZERO Exit Hypotheses):**
   - **S1-B / S1-A (Non-Resonant Order-0 Surjective-Kraus Exclusion):** Whenever `R_A` and `R_B` are
     non-resonant (`NonResonantClocks ctx`) and the order-0 Kraus images `orderKrausMap (g k) (X k) 0`
     jointly span `M₂(ℂ)` (in particular for ANY single 1-Kraus-term invertible order-0 overlap,
     covering `F4` and arbitrary-bus/singular-`ω` generalizations!), returns `False` unconditionally!
   - **S2-B / S2-A (Resonant & General Combined `{gᴴ, D * gᴴ}` Surjective-Kraus Exclusion):** For
     ARBITRARY clocks (including resonant `ζ_A = ζ_B` and commuting arms like `AdvA`/`AdvB`/`AdvC`!),
     whenever the combined `{D * gᴴ - gᴴ, gᴴ}` Kraus images span `M₂(ℂ)`, returns `False` unconditionally!
   - **S3 (Order-Normalizing Word Marked-Edge Exclusion):** Whenever every letter in `wordLetters`
     normalizes physical order, cross-order compressed effects vanish at `H x y ≠ 0`, returning `False`!

5. **Section 5 — Core Export `iggi_cross_signed_clock_capture` & Consumer Returns to Module #133 (`11/1000`):**
   - Exports `iggi_cross_signed_clock_capture` returning `False` directly from Site-B capture,
     Site-A capture, or marked-edge population annihilation (including S1, S2, S3).
   - Exports `quantum_strict_b2_r2_iggi_cross_not_gie_of_signed_clock_capture_or_doubleFace_spectral`
     and the same-layout master `quantum_strict_b2_r2_iggi_cross_not_gie_signed_clock_capture_master`
     discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` via
     Module #133 (`quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`) and
     Module #138's unconditional U1/U2/U3 subfamilies.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR1OnePureComplete
open HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
open HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
open HeadlineShadowGQuantumB2NativeR2CloseAll
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit
open HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIPrefixGram

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private unitary_nonscalar_diag from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open private inQuantumShadowKernel_swap_iff from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private trace_partialTrace_pairing from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: 4-Dim Eigenbasis-Slice Commutant Capture & 8-Dim Stacked Rank-Drop Equivalence -/

section EigenbasisSliceAndRankDrop

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Relative local clock `R_A = (LA 1)ᴴ * LA 0` is unitary. -/
theorem relativeClockA_unitary (ctx : QuantumContext B) :
    (relativeClockA ctx)ᴴ * relativeClockA ctx = 1 ∧
      relativeClockA ctx * (relativeClockA ctx)ᴴ = 1 := by
  constructor
  · calc (relativeClockA ctx)ᴴ * relativeClockA ctx
        = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            simp only [relativeClockA, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  · calc relativeClockA ctx * (relativeClockA ctx)ᴴ
        = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
            simp only [relativeClockA, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]

/-- Relative local clock `R_B = (LB 1)ᴴ * LB 0` is unitary. -/
theorem relativeClockB_unitary (ctx : QuantumContext B) :
    (relativeClockB ctx)ᴴ * relativeClockB ctx = 1 ∧
      relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 :=
  relativeClockA_unitary ctx.swap

/-- Relative local clock `R_A` is non-scalar (`ctx.hTO_not_prop.1`). -/
theorem relativeClockA_nonscalar (ctx : QuantumContext B) :
    ∀ c : ℂ, relativeClockA ctx ≠ c • (1 : QMat) := by
  intro c hc
  apply ctx.hTO_not_prop.1 c
  calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
          rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
    _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
    _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-- Relative local clock `R_B` is non-scalar (`ctx.hTO_not_prop.2`). -/
theorem relativeClockB_nonscalar (ctx : QuantumContext B) :
    ∀ c : ℂ, relativeClockB ctx ≠ c • (1 : QMat) :=
  relativeClockA_nonscalar ctx.swap

/-- Exact unitary diagonalization of `relativeClockA ctx` with two distinct unit-modulus eigenvalues. -/
theorem exists_relativeClockA_diag (ctx : QuantumContext B) :
    ∃ (U : QMat) (lam : Qubit → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 :=
  unitary_nonscalar_diag (relativeClockA ctx)
    (relativeClockA_unitary ctx).1 (relativeClockA_unitary ctx).2 (relativeClockA_nonscalar ctx)

/-- Exact unitary diagonalization of `relativeClockB ctx` with two distinct unit-modulus eigenvalues. -/
theorem exists_relativeClockB_diag (ctx : QuantumContext B) :
    ∃ (U : QMat) (lam : Qubit → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 :=
  exists_relativeClockA_diag ctx.swap

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Eigenbasis matrix unit `E_ab(U) = U * Matrix.single a b 1 * Uᴴ`. -/
def eigenUnit (U : QMat) (a b : Qubit) : QMat :=
  U * Matrix.single a b (1 : ℂ) * Uᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem eigenUnit_mul_diag {U : QMat} {R : QMat} {lam : Qubit → ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * R * U = Matrix.diagonal lam) (a b : Qubit) :
    R * eigenUnit U a b = lam a • eigenUnit U a b ∧
    eigenUnit U a b * R = lam b • eigenUnit U a b := by
  have hR : R = U * Matrix.diagonal lam * Uᴴ := by
    calc R = (U * Uᴴ) * R * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * R * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᴴ := by rw [hDiag]
  constructor
  · have hIn : Matrix.diagonal lam * Matrix.single a b (1 : ℂ) = lam a • Matrix.single a b (1 : ℂ) := by
      ext i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp
    calc R * eigenUnit U a b
        = U * Matrix.diagonal lam * (Uᴴ * U) * Matrix.single a b (1 : ℂ) * Uᴴ := by
            rw [hR]; simp only [eigenUnit, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.single a b (1 : ℂ)) * Uᴴ := by
            rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = lam a • eigenUnit U a b := by
            rw [hIn]; simp only [eigenUnit, Matrix.mul_smul, Matrix.smul_mul]
  · have hIn : Matrix.single a b (1 : ℂ) * Matrix.diagonal lam = lam b • Matrix.single a b (1 : ℂ) := by
      ext i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp
    calc eigenUnit U a b * R
        = U * Matrix.single a b (1 : ℂ) * (Uᴴ * U) * Matrix.diagonal lam * Uᴴ := by
            rw [hR]; simp only [eigenUnit, Matrix.mul_assoc]
      _ = U * (Matrix.single a b (1 : ℂ) * Matrix.diagonal lam) * Uᴴ := by
            rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = lam b • eigenUnit U a b := by
            rw [hIn]; simp only [eigenUnit, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem eigenUnit_conj_by_relativeClock {U : QMat} {R : QMat} {lam : Qubit → ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * R * U = Matrix.diagonal lam) (a b : Qubit) :
    Rᴴ * eigenUnit U a b * R = (star (lam a) * lam b) • eigenUnit U a b := by
  have h1 := (eigenUnit_mul_diag hUl hUr hDiag a b).2
  have h2 : Rᴴ * eigenUnit U a b = star (lam a) • eigenUnit U a b := by
    have hD : Uᴴ * Rᴴ * U = Matrix.diagonal (star lam) := by
      have h := congrArg Matrix.conjTranspose hDiag
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, Matrix.diagonal_conjTranspose] using h
    exact (eigenUnit_mul_diag hUl hUr hD a b).1
  calc Rᴴ * eigenUnit U a b * R
      = (star (lam a) • eigenUnit U a b) * R := by rw [h2]
    _ = star (lam a) • (eigenUnit U a b * R) := Matrix.smul_mul _ _ _
    _ = (star (lam a) * lam b) • eigenUnit U a b := by rw [h1, smul_smul]

omit [Nonempty B] in
private theorem swapPathMatrix_operatorEffect (W : Gate B) (X : BusMat B) (O : Gate B) :
    swapPathMatrix (operatorEffect (swapWholeMatrix W) X (swapWholeMatrix O)) =
      operatorEffect W X O := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [swapPathMatrix, operatorEffect, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  change (swapWholeMatrix Wᴴ * swapWholeMatrix O * swapWholeMatrix W) ((b1, a1), s) ((b2, a2), r) =
    (Wᴴ * O * W) ((a1, b1), s) ((a2, b2), r)
  rw [← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
  rfl

/-- Exact `ctx.swap` transport of `operatorKernelSpan`:
`swapPathMatrix A ∈ operatorKernelSpan ctx.swap ↔ A ∈ operatorKernelSpan ctx`. -/
theorem swapPathMatrix_mem_operatorKernelSpan_swap (ctx : QuantumContext B) {A : Matter}
    (hA : A ∈ operatorKernelSpan ctx) :
    swapPathMatrix A ∈ operatorKernelSpan ctx.swap := by
  let φ : Matter →ₗ[ℂ] Matter :=
    { toFun := swapPathMatrix
      map_add' := fun X Y => by ext p q; rfl
      map_smul' := fun c X => by ext p q; rfl }
  have hLe : Submodule.map φ (operatorKernelSpan ctx) ≤ operatorKernelSpan ctx.swap := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨W, hW⟩, ⟨X, hX⟩, M, f⟩, rfl⟩
    change swapPathMatrix (operatorEffect W X
      ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f))) ∈ operatorKernelSpan ctx.swap
    have hWs : swapWholeMatrix W ∈ ctx.swap.G := by
      change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
      rw [swapWholeMatrix_involutive]; exact hW
    have hXs : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X :=
      (inQuantumShadowKernel_swap_iff ctx X).mpr hX
    have hO : swapWholeMatrix ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f)) =
        (swapPathMatrix M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;>
        simp [swapWholeMatrix, swapWholeEquiv, swapPathMatrix, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    have hEq : swapPathMatrix (operatorEffect W X
        ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f))) =
        operatorEffect (swapWholeMatrix W) X
          ((swapPathMatrix M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f)) := by
      rw [← hO]
      have h1 := swapPathMatrix_operatorEffect (swapWholeMatrix W) X
        (swapWholeMatrix ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f)))
      rw [swapWholeMatrix_involutive, swapWholeMatrix_involutive] at h1
      exact h1
    rw [hEq]
    exact Submodule.subset_span ⟨(⟨swapWholeMatrix W, hWs⟩, ⟨X, hXs⟩, swapPathMatrix M, f), rfl⟩
  exact hLe ⟨A, hA, rfl⟩

/-- **UNCONDITIONAL 4-DIM EIGENBASIS-SLICE COMMUTANT CAPTURE (Site B):**
For ANY `ctx : QuantumContext B` (arbitrary finite `B`, arbitrary-rank/singular `ω`) and ANY
diagonalization `(U, lam)` of `relativeClockB ctx`, if the 4-dimensional off-diagonal slice
`M₂(ℂ) ⊗ E_B(1, 0)` lies in `operatorKernelSpan ctx`, then `relativeClockB ctx ∈ siteBCommutant ctx.ω.matrix`,
contradicting `ctx_false_of_relativeClock_commutant_B` (`False`). -/
theorem ctx_false_of_eigenSlice_in_operatorKernelSpan_B (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (_hlam : lam 0 ≠ lam 1)
    (hSlice : ∀ A : QMat, A ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx) :
    False := by
  let W : Matter := (1 : QMat) ⊗ₖ U
  have hWl : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUl, Matrix.one_kronecker_one]
  have hWr : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUr, Matrix.one_kronecker_one]
  let Ω : Matter := Wᴴ * ctx.ω.matrix * W
  have hΩ_herm : Ω.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Ω, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
  have hΩ_01 : ∀ a₁ a₂ : Qubit, Ω (a₁, 0) (a₂, 1) = 0 := by
    intro a₁ a₂
    have hTr0 := ctx_operatorKernelSpan_trace_zero ctx (hSlice (Matrix.single a₂ a₁ (1 : ℂ)))
    have hConj : Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ eigenUnit U 1 0 =
        W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single 1 0 (1 : ℂ)) * Wᴴ := by
      simp only [W, eigenUnit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hTrEq : (ctx.ω.matrix * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ eigenUnit U 1 0)).trace =
        Ω (a₁, 0) (a₂, 1) := by
      rw [hConj]
      calc (ctx.ω.matrix * (W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single 1 0 (1 : ℂ)) * Wᴴ)).trace
          = ((ctx.ω.matrix * W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single 1 0 (1 : ℂ))) * Wᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Wᴴ * (ctx.ω.matrix * W * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single 1 0 (1 : ℂ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Ω * (Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single 1 0 (1 : ℂ))).trace := by
              simp only [Ω, Matrix.mul_assoc]
        _ = Ω (a₁, 0) (a₂, 1) := by
              have hSing : Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ Matrix.single (1 : Qubit) 0 (1 : ℂ) =
                  Matrix.single (a₂, (1 : Qubit)) (a₁, (0 : Qubit)) (1 : ℂ) := by
                ext ⟨x, y⟩ ⟨z, w⟩
                by_cases h1 : a₂ = x <;> by_cases h2 : a₁ = z <;>
                  by_cases h3 : (1 : Qubit) = y <;> by_cases h4 : (0 : Qubit) = w <;>
                  simp [Matrix.kroneckerMap_apply, h1, h2, h3, h4]
              rw [hSing, Matrix.trace_mul_single]
              simp
    rw [← hTrEq, hTr0]
  have hΩ_10 : ∀ a₁ a₂ : Qubit, Ω (a₁, 1) (a₂, 0) = 0 := by
    intro a₁ a₂
    have h := congrFun (congrFun hΩ_herm.eq (a₁, 1)) (a₂, 0)
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, hΩ_01 a₂ a₁, star_zero]
  have hΩ_comm : ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Ω = Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hL : (((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Ω) (a₁, b₁) (a₂, b₂) = lam b₁ * Ω (a₁, b₁) (a₂, b₂) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · simp
    have hR : (Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal lam)) (a₁, b₁) (a₂, b₂) = Ω (a₁, b₁) (a₂, b₂) * lam b₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, ha]
      · simp
    rw [hL, hR]
    fin_cases b₁ <;> fin_cases b₂
    · ring
    · simp [hΩ_01 a₁ a₂]
    · simp [hΩ_10 a₁ a₂]
    · ring
  have hCommB : relativeClockB ctx ∈ siteBCommutant ctx.ω.matrix := by
    change ((1 : QMat) ⊗ₖ relativeClockB ctx) * ctx.ω.matrix =
      ctx.ω.matrix * ((1 : QMat) ⊗ₖ relativeClockB ctx)
    have hR : (1 : QMat) ⊗ₖ relativeClockB ctx = W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ := by
      have hRB : relativeClockB ctx = U * Matrix.diagonal lam * Uᴴ := by
        calc relativeClockB ctx = (U * Uᴴ) * relativeClockB ctx * (U * Uᴴ) := by
                rw [hUr, Matrix.one_mul, Matrix.mul_one]
          _ = U * (Uᴴ * relativeClockB ctx * U) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam * Uᴴ := by rw [hDiag]
      rw [hRB]
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hω : ctx.ω.matrix = W * Ω * Wᴴ := by
      calc ctx.ω.matrix = (W * Wᴴ) * ctx.ω.matrix * (W * Wᴴ) := by rw [hWr, Matrix.one_mul, Matrix.mul_one]
        _ = W * Ω * Wᴴ := by simp only [Ω, Matrix.mul_assoc]
    rw [hR, hω]
    calc W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ * (W * Ω * Wᴴ)
        = W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * (Wᴴ * W) * Ω * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Ω) * Wᴴ := by
            rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * (Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal lam)) * Wᴴ := by rw [hΩ_comm]
      _ = W * Ω * (Wᴴ * W) * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ := by
            rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * Ω * Wᴴ * (W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ) := by simp only [Matrix.mul_assoc]
  exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx)
    (relativeClockB_nonscalar ctx) rfl hCommB

/-- **UNCONDITIONAL 4-DIM EIGENBASIS-SLICE COMMUTANT CAPTURE (Site A Mirror via `ctx.swap`):** -/
theorem ctx_false_of_eigenSlice_in_operatorKernelSpan_A (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (hSlice : ∀ A : QMat, eigenUnit U 1 0 ⊗ₖ A ∈ operatorKernelSpan ctx) :
    False := by
  refine ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx.swap U lam hUl hUr hDiag hlam ?_
  intro A
  have hSwap := swapPathMatrix_mem_operatorKernelSpan_swap ctx (hSlice A)
  simpa only [swapPathMatrix_kronecker] using hSwap

/-- **Full Commutator-Image Capture (Site B):**
If `im(ad_{1 ⊗ R_B}) ≤ operatorKernelSpan ctx`, then `False`. -/
theorem ctx_false_of_commutator_in_operatorKernelSpan_B (ctx : QuantumContext B)
    (hCommSpan : ∀ M : Matter,
      M * ((1 : QMat) ⊗ₖ relativeClockB ctx) - ((1 : QMat) ⊗ₖ relativeClockB ctx) * M ∈
        operatorKernelSpan ctx) :
    False := by
  obtain ⟨U, lam, hUl, hUr, hDiag, hlam⟩ := exists_relativeClockB_diag ctx
  refine ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam fun A => ?_
  have hPair := eigenUnit_mul_diag hUl hUr hDiag 1 0
  have hDiff : (A ⊗ₖ eigenUnit U 1 0) * ((1 : QMat) ⊗ₖ relativeClockB ctx) -
      ((1 : QMat) ⊗ₖ relativeClockB ctx) * (A ⊗ₖ eigenUnit U 1 0) =
      (lam 0 - lam 1) • (A ⊗ₖ eigenUnit U 1 0) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      hPair.1, hPair.2, Matrix.kronecker_smul, Matrix.kronecker_smul, ← sub_smul]
  have hMem := hCommSpan (A ⊗ₖ eigenUnit U 1 0)
  rw [hDiff] at hMem
  have hInv := (operatorKernelSpan ctx).smul_mem (lam 0 - lam 1)⁻¹ hMem
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hlam), one_smul] at hInv

/-- **Full Commutator-Image Capture (Site A Mirror):** -/
theorem ctx_false_of_commutator_in_operatorKernelSpan_A (ctx : QuantumContext B)
    (hCommSpan : ∀ M : Matter,
      M * (relativeClockA ctx ⊗ₖ (1 : QMat)) - (relativeClockA ctx ⊗ₖ (1 : QMat)) * M ∈
        operatorKernelSpan ctx) :
    False := by
  obtain ⟨U, lam, hUl, hUr, hDiag, hlam⟩ := exists_relativeClockA_diag ctx
  refine ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U lam hUl hUr hDiag hlam fun A => ?_
  have hPair := eigenUnit_mul_diag hUl hUr hDiag 1 0
  have hDiff : (eigenUnit U 1 0 ⊗ₖ A) * (relativeClockA ctx ⊗ₖ (1 : QMat)) -
      (relativeClockA ctx ⊗ₖ (1 : QMat)) * (eigenUnit U 1 0 ⊗ₖ A) =
      (lam 0 - lam 1) • (eigenUnit U 1 0 ⊗ₖ A) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      hPair.1, hPair.2, Matrix.smul_kronecker, Matrix.smul_kronecker, ← sub_smul]
  have hMem := hCommSpan (eigenUnit U 1 0 ⊗ₖ A)
  rw [hDiff] at hMem
  have hInv := (operatorKernelSpan ctx).smul_mem (lam 0 - lam 1)⁻¹ hMem
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hlam), one_smul] at hInv

/-! ### Stacked Linear Matter Map `L_{W, X}`, Site Commutator `C_B / C_A`, and Exact 8-Dim Rank-Drop Law -/

omit [Nonempty B] in
/-- Stacked linear matter readout `L_{W, X}(σ)(k) = Tr_M(W_k (σ ⊗ X_k) W_kᴴ)` over any finite
family of signed words `W` and kernel probes `X`. -/
def stackedMatterMap {ι : Type*} (W : ι → Gate B) (X : ι → BusMat B) :
    Matter →ₗ[ℂ] (ι → Matter) where
  toFun σ k := partialTraceRight (W k * (σ ⊗ₖ X k) * (W k)ᴴ)
  map_add' σ₁ σ₂ := by
    funext k
    simp only [Pi.add_apply, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
    ext p q
    simp [partialTraceRight, Finset.sum_add_distrib]
  map_smul' c σ := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    ext p q
    simp [partialTraceRight, Finset.mul_sum]

/-- Site-B relative-clock commutator linear map `C_B(σ) = [1 ⊗ R_B, σ]`. -/
def commMapB (ctx : QuantumContext B) : Matter →ₗ[ℂ] Matter where
  toFun σ := ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ - σ * ((1 : QMat) ⊗ₖ relativeClockB ctx)
  map_add' σ₁ σ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c σ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- Site-A relative-clock commutator linear map `C_A(σ) = [R_A ⊗ 1, σ]`. -/
def commMapA (ctx : QuantumContext B) : Matter →ₗ[ℂ] Matter where
  toFun σ := (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ - σ * (relativeClockA ctx ⊗ₖ (1 : QMat))
  map_add' σ₁ σ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c σ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- Exact dimension `finrank (ker (commMapB ctx)) = 8` (for ANY `ctx : QuantumContext B`, since
`relativeClockB ctx` is a nonscalar unitary with two distinct eigenvalues). -/
theorem finrank_ker_commMapB (ctx : QuantumContext B) :
    Module.finrank ℂ (LinearMap.ker (commMapB ctx)) = 8 := by
  obtain ⟨U, lam, hUl, hUr, hDiag, hlam⟩ := exists_relativeClockB_diag ctx
  let W : Matter := (1 : QMat) ⊗ₖ U
  have hWl : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUl, Matrix.one_kronecker_one]
  have hWr : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUr, Matrix.one_kronecker_one]
  have hR : (1 : QMat) ⊗ₖ relativeClockB ctx = W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ := by
    have hRB : relativeClockB ctx = U * Matrix.diagonal lam * Uᴴ := by
      calc relativeClockB ctx = (U * Uᴴ) * relativeClockB ctx * (U * Uᴴ) := by
              rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * relativeClockB ctx * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal lam * Uᴴ := by rw [hDiag]
    rw [hRB]
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  -- Explicit linear equivalence `(Qubit × Qubit × Qubit → ℂ) ≃ₗ[ℂ] ker (commMapB ctx)`:
  let blockDiag (f : Qubit × Qubit × Qubit → ℂ) : Matter :=
    fun p q => if p.2 = q.2 then f (p.1, q.1, p.2) else 0
  have hBD_comm (f : Qubit × Qubit × Qubit → ℂ) :
      ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * blockDiag f =
        blockDiag f * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hL : (((1 : QMat) ⊗ₖ Matrix.diagonal lam) * blockDiag f) (a₁, b₁) (a₂, b₂) =
        lam b₁ * blockDiag f (a₁, b₁) (a₂, b₂) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · simp
    have hR' : (blockDiag f * ((1 : QMat) ⊗ₖ Matrix.diagonal lam)) (a₁, b₁) (a₂, b₂) =
        blockDiag f (a₁, b₁) (a₂, b₂) * lam b₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, ha]
      · simp
    rw [hL, hR']
    by_cases hb : b₁ = b₂
    · subst hb; ring
    · simp [blockDiag, hb]
  let eKer : (Qubit × Qubit × Qubit → ℂ) ≃ₗ[ℂ] LinearMap.ker (commMapB ctx) :=
    { toFun := fun f => ⟨W * blockDiag f * Wᴴ, by
        rw [LinearMap.mem_ker]
        change ((1 : QMat) ⊗ₖ relativeClockB ctx) * (W * blockDiag f * Wᴴ) -
          (W * blockDiag f * Wᴴ) * ((1 : QMat) ⊗ₖ relativeClockB ctx) = 0
        rw [sub_eq_zero, hR]
        calc W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ * (W * blockDiag f * Wᴴ)
            = W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * (Wᴴ * W) * blockDiag f * Wᴴ := by
                simp only [Matrix.mul_assoc]
          _ = W * (((1 : QMat) ⊗ₖ Matrix.diagonal lam) * blockDiag f) * Wᴴ := by
                rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * (blockDiag f * ((1 : QMat) ⊗ₖ Matrix.diagonal lam)) * Wᴴ := by rw [hBD_comm]
          _ = W * blockDiag f * (Wᴴ * W) * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ := by
                rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * blockDiag f * Wᴴ * (W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ) := by
                simp only [Matrix.mul_assoc]⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by
        change W * blockDiag (f₁ + f₂) * Wᴴ = W * blockDiag f₁ * Wᴴ + W * blockDiag f₂ * Wᴴ
        have hAdd : blockDiag (f₁ + f₂) = blockDiag f₁ + blockDiag f₂ := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases hb : b₁ = b₂ <;> simp [blockDiag, hb]
        rw [hAdd, Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c f => Subtype.ext (by
        change W * blockDiag (c • f) * Wᴴ = c • (W * blockDiag f * Wᴴ)
        have hSmul : blockDiag (c • f) = c • blockDiag f := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases hb : b₁ = b₂ <;> simp [blockDiag, hb]
        rw [hSmul, Matrix.mul_smul, Matrix.smul_mul])
      invFun := fun σ t => (Wᴴ * σ.1 * W) (t.1, t.2.2) (t.2.1, t.2.2)
      left_inv := fun f => by
        funext ⟨a₁, a₂, b⟩
        dsimp only
        have hInv : Wᴴ * (W * blockDiag f * Wᴴ) * W = blockDiag f := by
          calc Wᴴ * (W * blockDiag f * Wᴴ) * W
              = (Wᴴ * W) * blockDiag f * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
            _ = blockDiag f := by rw [hWl, Matrix.one_mul, Matrix.mul_one]
        rw [hInv]; simp [blockDiag]
      right_inv := fun ⟨σ, hσ⟩ => Subtype.ext (by
        rw [LinearMap.mem_ker] at hσ
        have hCommσ : ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ =
            σ * ((1 : QMat) ⊗ₖ relativeClockB ctx) := sub_eq_zero.mp hσ
        let Ω : Matter := Wᴴ * σ * W
        have hΩ_comm : ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Ω =
            Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) := by
          have hD : (1 : QMat) ⊗ₖ Matrix.diagonal lam = Wᴴ * ((1 : QMat) ⊗ₖ relativeClockB ctx) * W := by
            rw [hR]
            calc (1 : QMat) ⊗ₖ Matrix.diagonal lam
                = (Wᴴ * W) * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * (Wᴴ * W) := by
                    rw [hWl, Matrix.one_mul, Matrix.mul_one]
              _ = Wᴴ * (W * ((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Wᴴ) * W := by
                    simp only [Matrix.mul_assoc]
          rw [hD]
          calc Wᴴ * ((1 : QMat) ⊗ₖ relativeClockB ctx) * W * (Wᴴ * σ * W)
              = Wᴴ * ((1 : QMat) ⊗ₖ relativeClockB ctx) * (W * Wᴴ) * σ * W := by
                  simp only [Matrix.mul_assoc]
            _ = Wᴴ * (((1 : QMat) ⊗ₖ relativeClockB ctx) * σ) * W := by
                  rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Wᴴ * (σ * ((1 : QMat) ⊗ₖ relativeClockB ctx)) * W := by rw [hCommσ]
            _ = Wᴴ * σ * (W * Wᴴ) * ((1 : QMat) ⊗ₖ relativeClockB ctx) * W := by
                  rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Wᴴ * σ * W * (Wᴴ * ((1 : QMat) ⊗ₖ relativeClockB ctx) * W) := by
                  simp only [Matrix.mul_assoc]
        have hΩ_eq : blockDiag (fun t => Ω (t.1, t.2.2) (t.2.1, t.2.2)) = Ω := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          by_cases hb : b₁ = b₂
          · subst hb; simp [blockDiag]
          · simp only [blockDiag, if_neg hb]
            have h := congrFun (congrFun hΩ_comm (a₁, b₁)) (a₂, b₂)
            have hL : (((1 : QMat) ⊗ₖ Matrix.diagonal lam) * Ω) (a₁, b₁) (a₂, b₂) =
                lam b₁ * Ω (a₁, b₁) (a₂, b₂) := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single b₁]
                · simp [Matrix.kroneckerMap_apply]
                · intro b _ hbb; simp [Matrix.kroneckerMap_apply, Ne.symm hbb]
                · simp
              · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
              · simp
            have hR' : (Ω * ((1 : QMat) ⊗ₖ Matrix.diagonal lam)) (a₁, b₁) (a₂, b₂) =
                Ω (a₁, b₁) (a₂, b₂) * lam b₂ := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₂]
              · rw [Finset.sum_eq_single b₂]
                · simp [Matrix.kroneckerMap_apply]
                · intro b _ hbb; simp [Matrix.kroneckerMap_apply, hbb]
                · simp
              · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, ha]
              · simp
            rw [hL, hR'] at h
            have hDiff : (lam b₁ - lam b₂) * Ω (a₁, b₁) (a₂, b₂) = 0 := by linear_combination h
            have hne : lam b₁ - lam b₂ ≠ 0 := by
              fin_cases b₁ <;> fin_cases b₂
              · exact (hb rfl).elim
              · exact sub_ne_zero.mpr hlam
              · exact sub_ne_zero.mpr hlam.symm
              · exact (hb rfl).elim
            exact ((mul_eq_zero.mp hDiff).resolve_left hne).symm
        change W * blockDiag (fun t => Ω (t.1, t.2.2) (t.2.1, t.2.2)) * Wᴴ = σ
        rw [hΩ_eq]
        calc W * (Wᴴ * σ * W) * Wᴴ = (W * Wᴴ) * σ * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = σ := by rw [hWr, Matrix.one_mul, Matrix.mul_one]) }
  rw [← LinearEquiv.finrank_eq eKer, Module.finrank_pi_fintype]
  simp [Fintype.card_prod]

/-- Exact dimension `finrank (ker (commMapA ctx)) = 8` via `ctx.swap`. -/
theorem finrank_ker_commMapA (ctx : QuantumContext B) :
    Module.finrank ℂ (LinearMap.ker (commMapA ctx)) = 8 := by
  let eSwap : Matter ≃ₗ[ℂ] Matter :=
    { toFun := swapPathMatrix
      map_add' := fun _ _ => by ext _ _; rfl
      map_smul' := fun _ _ => by ext _ _; rfl
      invFun := swapPathMatrix
      left_inv := swapPathMatrix_involutive
      right_inv := swapPathMatrix_involutive }
  have hSwapMul : ∀ A C : Matter, swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C :=
    fun A C => by
      simpa only [swapPathMatrix] using
        (Matrix.submatrix_mul_equiv A C (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)
          (Equiv.prodComm Qubit Qubit)).symm
  have hMap : Submodule.map eSwap.toLinearMap (LinearMap.ker (commMapA ctx)) =
      LinearMap.ker (commMapB ctx.swap) := by
    ext σ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      change τ ∈ LinearMap.ker (commMapA ctx) at hτ
      rw [LinearMap.mem_ker] at hτ ⊢
      have hC := sub_eq_zero.mp hτ
      have hS := congrArg swapPathMatrix hC
      rw [hSwapMul, hSwapMul, swapPathMatrix_kronecker] at hS
      exact sub_eq_zero.mpr hS
    · intro hσ
      refine ⟨swapPathMatrix σ, ?_, swapPathMatrix_involutive σ⟩
      change swapPathMatrix σ ∈ LinearMap.ker (commMapA ctx)
      rw [LinearMap.mem_ker] at hσ ⊢
      have hC := sub_eq_zero.mp hσ
      have hS := congrArg swapPathMatrix hC
      rw [hSwapMul, hSwapMul, swapPathMatrix_kronecker] at hS
      exact sub_eq_zero.mpr hS
  rw [← finrank_ker_commMapB ctx.swap, ← hMap]
  exact (LinearEquiv.finrank_map_eq eSwap _).symm

/-- **UNCONDITIONAL STACKED KERNEL-INCLUSION RETURN (Site B):**
If `W k ∈ ctx.G`, `X k ∈ InQuantumShadowKernel`, and `ker (stackedMatterMap W X) ≤ ker (commMapB ctx)`,
then `False`! -/
theorem ctx_false_of_stackedMatterMap_ker_le_commB {ι : Type*}
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hKerLe : LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapB ctx)) :
    False := by
  have hωKer : ctx.ω.matrix ∈ LinearMap.ker (stackedMatterMap W X) := by
    rw [LinearMap.mem_ker]
    funext k
    exact (ctx.hAnn (W k) (hW k) (X k) (hX k)).1
  have hωComm : ctx.ω.matrix ∈ LinearMap.ker (commMapB ctx) := hKerLe hωKer
  rw [LinearMap.mem_ker] at hωComm
  exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx)
    (relativeClockB_nonscalar ctx) rfl (sub_eq_zero.mp hωComm)

/-- **UNCONDITIONAL STACKED KERNEL-INCLUSION RETURN (Site A):** -/
theorem ctx_false_of_stackedMatterMap_ker_le_commA {ι : Type*}
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hKerLe : LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapA ctx)) :
    False := by
  have hωKer : ctx.ω.matrix ∈ LinearMap.ker (stackedMatterMap W X) := by
    rw [LinearMap.mem_ker]
    funext k
    exact (ctx.hAnn (W k) (hW k) (X k) (hX k)).1
  have hωComm : ctx.ω.matrix ∈ LinearMap.ker (commMapA ctx) := hKerLe hωKer
  rw [LinearMap.mem_ker] at hωComm
  exact ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx)
    (relativeClockA_nonscalar ctx) rfl (sub_eq_zero.mp hωComm)

private theorem ker_le_iff_rank_drop_eq {V W₁ W₂ : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (L : V →ₗ[ℂ] W₁) (C : V →ₗ[ℂ] W₂) :
    LinearMap.ker L ≤ LinearMap.ker C ↔
      Module.finrank ℂ (LinearMap.range L) -
        Module.finrank ℂ (LinearMap.range (L.domRestrict (LinearMap.ker C))) =
        Module.finrank ℂ V - Module.finrank ℂ (LinearMap.ker C) := by
  have hRN1 := LinearMap.finrank_range_add_finrank_ker L
  have hRN2 := LinearMap.finrank_range_add_finrank_ker (L.domRestrict (LinearMap.ker C))
  have hKerEq : Module.finrank ℂ (LinearMap.ker (L.domRestrict (LinearMap.ker C))) =
      Module.finrank ℂ (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) := by
    let e : LinearMap.ker (L.domRestrict (LinearMap.ker C)) ≃ₗ[ℂ]
        (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) :=
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  rw [hKerEq] at hRN2
  have hInfLe : (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) ≤ LinearMap.ker L := inf_le_left
  have hDimLe : Module.finrank ℂ (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) ≤
      Module.finrank ℂ (LinearMap.ker L) := Submodule.finrank_mono hInfLe
  have hDimLeC : Module.finrank ℂ (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) ≤
      Module.finrank ℂ (LinearMap.ker C) := Submodule.finrank_mono inf_le_right
  have hKerLeDim : Module.finrank ℂ (LinearMap.ker C) ≤ Module.finrank ℂ V :=
    Submodule.finrank_le _
  have hKerL_le : Module.finrank ℂ (LinearMap.ker L) ≤ Module.finrank ℂ V :=
    Submodule.finrank_le _
  have hRangeLe : Module.finrank ℂ (LinearMap.range (L.domRestrict (LinearMap.ker C))) ≤
      Module.finrank ℂ (LinearMap.range L) :=
    Submodule.finrank_mono (by rintro _ ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩)
  constructor
  · intro hLe
    have hEq : (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) = LinearMap.ker L :=
      inf_eq_left.mpr hLe
    rw [hEq] at hRN2
    omega
  · intro hDiff
    have hFinEq : Module.finrank ℂ (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) =
        Module.finrank ℂ (LinearMap.ker L) := by omega
    have hSubEq : (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) = LinearMap.ker L :=
      Submodule.eq_of_le_of_finrank_eq hInfLe hFinEq
    exact inf_eq_left.mp hSubEq

private theorem ker_le_iff_prod_rank_eq {V W₁ W₂ : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (L : V →ₗ[ℂ] W₁) (C : V →ₗ[ℂ] W₂) :
    LinearMap.ker L ≤ LinearMap.ker C ↔
      Module.finrank ℂ (LinearMap.range (L.prod C)) = Module.finrank ℂ (LinearMap.range L) := by
  have hRN1 := LinearMap.finrank_range_add_finrank_ker L
  have hRN2 := LinearMap.finrank_range_add_finrank_ker (L.prod C)
  have hKerProd : LinearMap.ker (L.prod C) = LinearMap.ker L ⊓ LinearMap.ker C :=
    LinearMap.ker_prod L C
  rw [hKerProd] at hRN2
  have hInfLe : (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) ≤ LinearMap.ker L := inf_le_left
  constructor
  · intro hLe
    rw [inf_eq_left.mpr hLe] at hRN2
    omega
  · intro hEq
    have hFinEq : Module.finrank ℂ (LinearMap.ker L ⊓ LinearMap.ker C : Submodule ℂ V) =
        Module.finrank ℂ (LinearMap.ker L) := by omega
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq hInfLe hFinEq)

/-- **EXACT 8-DIM RANK-DROP EQUIVALENCE (Site B, Codex Blueprint Step 1):**
`ker L_{W, X} ≤ ker C_B ↔ rank(L_{W, X}) - rank(L_{W, X}|_{ker C_B}) = 8`. -/
theorem ker_stackedMatterMap_le_commB_iff_rank_drop_eq_eight {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B) :
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapB ctx) ↔
      Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) -
        Module.finrank ℂ (LinearMap.range
          ((stackedMatterMap W X).domRestrict (LinearMap.ker (commMapB ctx)))) = 8 := by
  have hDimM : Module.finrank ℂ Matter = 16 := by
    simp [Matter, CMatrix, FixedMediatorWords.Path, Module.finrank_matrix, Fintype.card_prod]
  rw [ker_le_iff_rank_drop_eq, hDimM, finrank_ker_commMapB ctx]

/-- **EXACT STACKED RANK-EQUALITY EQUIVALENCE (Site B):**
`ker L_{W, X} ≤ ker C_B ↔ rank([L_{W, X}; C_B]) = rank(L_{W, X})`. -/
theorem ker_stackedMatterMap_le_commB_iff_stack_rank_eq {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B) :
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapB ctx) ↔
      Module.finrank ℂ (LinearMap.range ((stackedMatterMap W X).prod (commMapB ctx))) =
        Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) :=
  ker_le_iff_prod_rank_eq (stackedMatterMap W X) (commMapB ctx)

/-- **EXACT 8-DIM RANK-DROP EQUIVALENCE (Site A):** -/
theorem ker_stackedMatterMap_le_commA_iff_rank_drop_eq_eight {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B) :
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapA ctx) ↔
      Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) -
        Module.finrank ℂ (LinearMap.range
          ((stackedMatterMap W X).domRestrict (LinearMap.ker (commMapA ctx)))) = 8 := by
  have hDimM : Module.finrank ℂ Matter = 16 := by
    simp [Matter, CMatrix, FixedMediatorWords.Path, Module.finrank_matrix, Fintype.card_prod]
  rw [ker_le_iff_rank_drop_eq, hDimM, finrank_ker_commMapA ctx]

/-- **EXACT STACKED RANK-EQUALITY EQUIVALENCE (Site A):** -/
theorem ker_stackedMatterMap_le_commA_iff_stack_rank_eq {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B) :
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapA ctx) ↔
      Module.finrank ℂ (LinearMap.range ((stackedMatterMap W X).prod (commMapA ctx))) =
        Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) :=
  ker_le_iff_prod_rank_eq (stackedMatterMap W X) (commMapA ctx)

/-- Direct `False` return from `rank(L) - rank(L|_{ker C_B}) = 8`. -/
theorem ctx_false_of_stackedMatterMap_rank_drop_eq_eight_B {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hRank : Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) -
      Module.finrank ℂ (LinearMap.range
        ((stackedMatterMap W X).domRestrict (LinearMap.ker (commMapB ctx)))) = 8) :
    False :=
  ctx_false_of_stackedMatterMap_ker_le_commB ctx W X hW hX
    ((ker_stackedMatterMap_le_commB_iff_rank_drop_eq_eight ctx W X).mpr hRank)

/-- Direct `False` return from `rank([L; C_B]) = rank(L)`. -/
theorem ctx_false_of_stackedMatterMap_stack_rank_eq_B {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hRank : Module.finrank ℂ (LinearMap.range ((stackedMatterMap W X).prod (commMapB ctx))) =
      Module.finrank ℂ (LinearMap.range (stackedMatterMap W X))) :
    False :=
  ctx_false_of_stackedMatterMap_ker_le_commB ctx W X hW hX
    ((ker_stackedMatterMap_le_commB_iff_stack_rank_eq ctx W X).mpr hRank)

/-- Direct `False` return from `rank(L) - rank(L|_{ker C_A}) = 8`. -/
theorem ctx_false_of_stackedMatterMap_rank_drop_eq_eight_A {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hRank : Module.finrank ℂ (LinearMap.range (stackedMatterMap W X)) -
      Module.finrank ℂ (LinearMap.range
        ((stackedMatterMap W X).domRestrict (LinearMap.ker (commMapA ctx)))) = 8) :
    False :=
  ctx_false_of_stackedMatterMap_ker_le_commA ctx W X hW hX
    ((ker_stackedMatterMap_le_commA_iff_rank_drop_eq_eight ctx W X).mpr hRank)

/-- Direct `False` return from `rank([L; C_A]) = rank(L)`. -/
theorem ctx_false_of_stackedMatterMap_stack_rank_eq_A {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (X : ι → BusMat B)
    (hW : ∀ k, W k ∈ ctx.G)
    (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hRank : Module.finrank ℂ (LinearMap.range ((stackedMatterMap W X).prod (commMapA ctx))) =
      Module.finrank ℂ (LinearMap.range (stackedMatterMap W X))) :
    False :=
  ctx_false_of_stackedMatterMap_ker_le_commA ctx W X hW hX
    ((ker_stackedMatterMap_le_commA_iff_stack_rank_eq ctx W X).mpr hRank)

end EigenbasisSliceAndRankDrop

/-! ## Section 2: Native Edge-Corrected Kernel Probes (`E_{ij} - (H_{ji}/H_{xy}) E_{yx}` & `E_{ij} - (H_{ji}/tr(H²)) H`) -/

section EdgeCorrectedProbes

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
/-- Marked-edge paired correction probe `E_{ij} - (H_{ji} / H_{xy}) E_{yx}`. -/
def edgeCorrectedProbePair (H : BusMat B) (x y i j : Label B) : BusMat B :=
  matUnit i j - (H j i / H x y) • matUnit y x

omit [Nonempty B] in
/-- `H`-orthogonal projection correction probe `E_{ij} - (H_{ji} / tr(H²)) H`. -/
def edgeCorrectedProbeProj (H : BusMat B) (i j : Label B) : BusMat B :=
  matUnit i j - (H j i / (H * H).trace) • H

omit [DecidableEq B] [Nonempty B] in
/-- Every nonzero Hermitian matrix has `(H * H).trace ≠ 0` (since `Tr(H²) = ∑ i j ‖H i j‖² > 0`). -/
theorem hermitian_trace_sq_ne_zero {H : BusMat B} (hH : H.IsHermitian) (hNe : H ≠ 0) :
    (H * H).trace ≠ 0 := by
  intro h0
  have hRe0 : (H * H).trace.re = 0 := by rw [h0, Complex.zero_re]
  have hReEq : (H * H).trace.re = ∑ i : Label B, ∑ j : Label B, ‖H j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : H i j = star (H j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
    rw [hij, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hReEq] at hRe0
  have hAll0 : ∀ i : Label B, ∑ j : Label B, ‖H j i‖ ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _).mp hRe0 i (Finset.mem_univ i)
  apply hNe
  ext j i
  have hji : ‖H j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp (hAll0 i) j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hji)

/-- **Paired Edge-Corrected Probe Membership (`E_{ij} - (H_{ji}/H_{xy}) E_{yx} ∈ ker_T`):**
Legal on ANY off-diagonal pair `i ≠ j` (even when `H j i ≠ 0`!) using any marked edge `H x y ≠ 0`. -/
theorem edgeCorrectedProbePair_mem_kernel (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    {x y i j : Label B} (hxy : x ≠ y) (hij : i ≠ j) (hHxy : H x y ≠ 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (edgeCorrectedProbePair H x y i j) := by
  refine (hk _).mpr ⟨fun k => ?_, ?_⟩
  · have h1 : matUnit i j k k = 0 := by
      simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
    have h2 : matUnit y x k k = 0 := by
      simp [matUnit, show ¬ (k = y ∧ k = x) from fun e => hxy (e.2.symm.trans e.1)]
    simp [edgeCorrectedProbePair, h1, h2]
  · simp only [edgeCorrectedProbePair, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, trace_mul_matUnit]
    rw [div_mul_cancel₀ _ hHxy, sub_self]

/-- **Projection Edge-Corrected Probe Membership (`E_{ij} - (H_{ji}/tr(H²)) H ∈ ker_T`):**
Legal on ANY off-diagonal pair `i ≠ j` for any nonzero zero-diagonal Hermitian `H`. -/
theorem edgeCorrectedProbeProj_mem_kernel (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ k, H k k = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    {i j : Label B} (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (edgeCorrectedProbeProj H i j) := by
  refine (hk _).mpr ⟨fun k => ?_, ?_⟩
  · have h1 : matUnit i j k k = 0 := by
      simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
    simp [edgeCorrectedProbeProj, h1, hd k]
  · simp only [edgeCorrectedProbeProj, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, trace_mul_matUnit]
    rw [div_mul_cancel₀ _ (hermitian_trace_sq_ne_zero hH hn), sub_self]

end EdgeCorrectedProbes

/-! ## Section 3: Exact Signed Clock-Conjugate Laws (`gᴴ`, `D * gᴴ`, `g * D * gᴴ`) & Order-0 Kraus Channel -/

section SignedClockKrausLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Single-site `2 × 2` qubit block `siteBlock g r p` of a `SiteGate B`. -/
def siteBlock (g : SiteGate B) (r p : Label B) : QMat :=
  fun a c => g (a, r) (c, p)

omit [Nonempty B] in
/-- Order-`c` (`c = 0` or `c = 1`) Alice/Bob Kraus superoperator on `M₂(ℂ)`:
`orderKrausMap g X c N = ∑ i j, X i j • ∑_{p : p.1 = c} g_{j, p} * N * (g_{i, p})ᴴ`. -/
def orderKrausMap (g : SiteGate B) (X : BusMat B) (c : Qubit) : QMat →ₗ[ℂ] QMat where
  toFun N :=
    ∑ i : Label B, ∑ j : Label B, X i j •
      ∑ p : Label B, if p.1 = c then siteBlock g j p * N * (siteBlock g i p)ᴴ else 0
  map_add' N₁ N₂ := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Matrix.mul_add, Matrix.add_mul]
    · simp
  map_smul' z N := by
    simp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · simp
    · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Exact `matterBlock` of `(localLiftA g)ᴴ` on `(p, i)`: `(siteBlock g i p)ᴴ ⊗ 1`. -/
private theorem matterBlock_localLiftA_adj (g : SiteGate B) (p i : Label B) :
    matterBlock (localLiftA g)ᴴ p i = (siteBlock g i p)ᴴ ⊗ₖ (1 : QMat) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  change star (localLiftA g ((a2, b2), i) ((a1, b1), p)) = _
  rw [HeadlineShadowGQFTExclusion.localLiftA_apply]
  by_cases hb : b1 = b2
  · subst hb
    simp [siteBlock, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  · simp [Matrix.kroneckerMap_apply, hb, Ne.symm hb]

omit [Nonempty B] in
/-- Exact `matterBlock` of `sharedTemporalOp LA LB * (localLiftA g)ᴴ` on `(p, i)`:
`(LA p.1 * (siteBlock g i p)ᴴ) ⊗ LB p.1`. -/
private theorem matterBlock_D_mul_localLiftA_adj (LA LB : Qubit → QMat)
    (g : SiteGate B) (p i : Label B) :
    matterBlock (sharedTemporalOp (B := B) LA LB * (localLiftA g)ᴴ) p i =
      (LA p.1 * (siteBlock g i p)ᴴ) ⊗ₖ LB p.1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  change (sharedTemporalOp (B := B) LA LB * (localLiftA g)ᴴ) ((a1, b1), p) ((a2, b2), i) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  -- `sharedTemporalOp LA LB` is diagonal in mediator label `p`:
  have hDiagD : ∀ (q : Path) (m : Label B),
      sharedTemporalOp LA LB ((a1, b1), p) (q, m) =
        if p = m then LA p.1 a1 q.1 * LB p.1 b1 q.2 else 0 := by
    intro ⟨qa, qb⟩ m
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single p.1]
    · by_cases hpm : p = m
      · subst hpm; simp
      · simp [hpm]
    · intro c _ hc
      by_cases hpm : p = m
      · subst hpm; simp [Ne.symm hc]
      · simp [hpm]
    · simp
  trans ∑ q : Path, sharedTemporalOp LA LB ((a1, b1), p) (q, p) *
      (localLiftA g)ᴴ (q, p) ((a2, b2), i)
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_single p ?_ ?_
    · intro m _ hmp
      exact Finset.sum_eq_zero fun q _ => by rw [hDiagD q m, if_neg (Ne.symm hmp), zero_mul]
    · simp
  · simp_rw [hDiagD _ p]
    simp only [↓reduceIte]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hAdj (qa qb : Qubit) :
        (localLiftA g)ᴴ ((qa, qb), p) ((a2, b2), i) =
          if qb = b2 then (siteBlock g i p)ᴴ qa a2 else 0 := by
      have h := congrFun (congrFun (matterBlock_localLiftA_adj g p i) (qa, qb)) (a2, b2)
      simpa [matterBlock, Matrix.kroneckerMap_apply, Matrix.one_apply] using h
    simp_rw [hAdj]
    calc ∑ qa : Qubit, ∑ qb : Qubit,
            (LA p.1 a1 qa * LB p.1 b1 qb) * (if qb = b2 then (siteBlock g i p)ᴴ qa a2 else 0)
        = ∑ qa : Qubit, (LA p.1 a1 qa * LB p.1 b1 b2) * (siteBlock g i p)ᴴ qa a2 := by
            refine Finset.sum_congr rfl fun qa _ => ?_
            rw [Finset.sum_eq_single b2]
            · simp
            · intro qb _ hqb; simp [hqb]
            · simp
      _ = (∑ qa : Qubit, LA p.1 a1 qa * (siteBlock g i p)ᴴ qa a2) * LB p.1 b1 b2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun qa _ => by ring
      _ = ((LA p.1 * (siteBlock g i p)ᴴ) ⊗ₖ LB p.1) (a1, b1) (a2, b2) := by
            simp [Matrix.kroneckerMap_apply, Matrix.mul_apply]

omit [Nonempty B] in
/-- Exact block formula for `operatorEffect W X (M ⊗ 1)` via `matterBlock W p j` and `matterBlock W p i`. -/
private theorem operatorEffect_matter_eq_sum (W : Gate B) (X : BusMat B) (M : Matter) :
    operatorEffect W X (M ⊗ₖ (1 : BusMat B)) =
      ∑ i : Label B, ∑ j : Label B, X i j •
        ∑ p : Label B, (matterBlock W p j)ᴴ * M * matterBlock W p i := by
  simp only [operatorEffect]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext x y
  change (Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W) (x, j) (y, i) =
    (∑ p : Label B, (matterBlock W p j)ᴴ * M * matterBlock W p i) x y
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  trans ∑ p : Label B, ∑ q : Path, ∑ r : Path,
      star (W (r, p) (x, j)) * M r q * W (q, p) (y, i)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    · intro p' _ hp'
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun r _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp']
    · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.conjTranspose_apply, matterBlock]

omit [Nonempty B] in
/-- **EXACT `gᴴ` KRAUS FORMULA:**
`operatorEffect (localLiftA g)ᴴ X ((Z ⊗ E) ⊗ 1) = (K^(0)_{g, X}(Z) + K^(1)_{g, X}(Z)) ⊗ E`. -/
theorem operatorEffect_liftA_adj_kron (g : SiteGate B) (X : BusMat B) (Z E : QMat) :
    operatorEffect (localLiftA g)ᴴ X ((Z ⊗ₖ E) ⊗ₖ (1 : BusMat B)) =
      (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) ⊗ₖ E := by
  rw [operatorEffect_matter_eq_sum]
  have hTerm (i j : Label B) :
      ∑ p : Label B, (matterBlock (localLiftA g)ᴴ p j)ᴴ * (Z ⊗ₖ E) * matterBlock (localLiftA g)ᴴ p i =
        (∑ p : Label B, siteBlock g j p * Z * (siteBlock g i p)ᴴ) ⊗ₖ E := by
    have hP (p : Label B) :
        (matterBlock (localLiftA g)ᴴ p j)ᴴ * (Z ⊗ₖ E) * matterBlock (localLiftA g)ᴴ p i =
          (siteBlock g j p * Z * (siteBlock g i p)ᴴ) ⊗ₖ E := by
      rw [matterBlock_localLiftA_adj, matterBlock_localLiftA_adj, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hP]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  simp_rw [hTerm]
  have hSplit (i j : Label B) :
      (∑ p : Label B, siteBlock g j p * Z * (siteBlock g i p)ᴴ) =
        (∑ p : Label B, if p.1 = 0 then siteBlock g j p * Z * (siteBlock g i p)ᴴ else 0) +
        (∑ p : Label B, if p.1 = 1 then siteBlock g j p * Z * (siteBlock g i p)ᴴ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h01 : p.1 = 0 ∨ p.1 = 1 := by
      generalize p.1 = q; fin_cases q <;> simp
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp_rw [hSplit]
  simp only [orderKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul, add_mul]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **EXACT `D * gᴴ` EIGENBASIS-SLICE KRAUS FORMULA:**
For ANY diagonalization `(U, lam)` of `relativeClockB ctx`, `E_ab = eigenUnit U a b`,
`M_A = ctx.LA 1 * Z * (ctx.LA 1)ᴴ`, and `M_B = ctx.LB 1 * E_ab * (ctx.LB 1)ᴴ`:
`operatorEffect (D * (localLiftA g)ᴴ) X ((M_A ⊗ M_B) ⊗ 1) =
  ((star (lam a) * lam b) • K^(0)_{g, X}(R_Aᴴ * Z * R_A) + K^(1)_{g, X}(Z)) ⊗ E_ab`. -/
theorem operatorEffect_D_mul_liftA_adj_eigenSlice (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam)
    (g : SiteGate B) (X : BusMat B) (Z : QMat) (a b : Qubit) :
    operatorEffect (sharedTemporalOp ctx.LA ctx.LB * (localLiftA g)ᴴ) X
      (((ctx.LA 1 * Z * (ctx.LA 1)ᴴ) ⊗ₖ (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ)) ⊗ₖ
        (1 : BusMat B)) =
      ((star (lam a) * lam b) • orderKrausMap g X 0 ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) +
        orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b := by
  rw [operatorEffect_matter_eq_sum]
  have hB1 : (ctx.LB 1)ᴴ * (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ) * ctx.LB 1 = eigenUnit U a b := by
    calc (ctx.LB 1)ᴴ * (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ) * ctx.LB 1
        = ((ctx.LB 1)ᴴ * ctx.LB 1) * eigenUnit U a b * ((ctx.LB 1)ᴴ * ctx.LB 1) := by
            simp only [Matrix.mul_assoc]
      _ = eigenUnit U a b := by rw [(ctx.hLB_unit 1).1, Matrix.one_mul, Matrix.mul_one]
  have hB0 : (ctx.LB 0)ᴴ * (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ) * ctx.LB 0 =
      (star (lam a) * lam b) • eigenUnit U a b := by
    have hEq : (ctx.LB 0)ᴴ * (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ) * ctx.LB 0 =
        (relativeClockB ctx)ᴴ * eigenUnit U a b * relativeClockB ctx := by
      simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [hEq, eigenUnit_conj_by_relativeClock hUl hUr hDiag a b]
  have hA1 : (ctx.LA 1)ᴴ * (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) * ctx.LA 1 = Z := by
    calc (ctx.LA 1)ᴴ * (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) * ctx.LA 1
        = ((ctx.LA 1)ᴴ * ctx.LA 1) * Z * ((ctx.LA 1)ᴴ * ctx.LA 1) := by
            simp only [Matrix.mul_assoc]
      _ = Z := by rw [(ctx.hLA_unit 1).1, Matrix.one_mul, Matrix.mul_one]
  have hA0 : (ctx.LA 0)ᴴ * (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) * ctx.LA 0 =
      (relativeClockA ctx)ᴴ * Z * relativeClockA ctx := by
    simp only [relativeClockA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hP (i j p : Label B) :
      (matterBlock (sharedTemporalOp ctx.LA ctx.LB * (localLiftA g)ᴴ) p j)ᴴ *
        ((ctx.LA 1 * Z * (ctx.LA 1)ᴴ) ⊗ₖ (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ)) *
        matterBlock (sharedTemporalOp ctx.LA ctx.LB * (localLiftA g)ᴴ) p i =
      (if p.1 = 0 then
          (star (lam a) * lam b) •
            (siteBlock g j p * ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) * (siteBlock g i p)ᴴ)
        else
          siteBlock g j p * Z * (siteBlock g i p)ᴴ) ⊗ₖ eigenUnit U a b := by
    rw [matterBlock_D_mul_localLiftA_adj, matterBlock_D_mul_localLiftA_adj,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hLeft : (ctx.LA p.1 * (siteBlock g j p)ᴴ)ᴴ * (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) *
          (ctx.LA p.1 * (siteBlock g i p)ᴴ) =
        siteBlock g j p * ((ctx.LA p.1)ᴴ * (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) * ctx.LA p.1) *
          (siteBlock g i p)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hLeft]
    have h01 : p.1 = 0 ∨ p.1 = 1 := by
      generalize p.1 = q; fin_cases q <;> simp
    rcases h01 with h0 | h1
    · simp only [h0, ↓reduceIte, hA0, hB0, Matrix.kronecker_smul, Matrix.smul_kronecker]
    · simp [h1, hA1, hB1]
  simp_rw [hP]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [orderKrausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h01 : p.1 = 0 ∨ p.1 = 1 := by
    generalize p.1 = q; fin_cases q <;> simp
  rcases h01 with h0 | h1
  · simp [h0]; ring
  · simp [h1]; ring

/-- Legal group membership of `gᴴ`, `D * gᴴ`, and `g * D * gᴴ` directly from `ctx.hD_mem`,
`ctx.hG_mul`, `ctx.hG_adj` (ZERO standalone `D_A` / `D_B` premise!). -/
theorem signed_clock_words_mem_G (ctx : QuantumContext B) {g : Gate B} (hg : g ∈ ctx.G) :
    gᴴ ∈ ctx.G ∧
    sharedTemporalOp ctx.LA ctx.LB * gᴴ ∈ ctx.G ∧
    g * sharedTemporalOp ctx.LA ctx.LB * gᴴ ∈ ctx.G :=
  ⟨ctx.hG_adj g hg,
   ctx.hG_mul _ ctx.hD_mem _ (ctx.hG_adj g hg),
   ctx.hG_mul _ (ctx.hG_mul _ hg _ ctx.hD_mem) _ (ctx.hG_adj g hg)⟩

/-- Relative-clock twist superoperator `T_ζ(Z) = ζ • (R_Aᴴ * Z * R_A) - Z` on `M₂(ℂ)`. -/
def clockTwistMapA (ctx : QuantumContext B) (ζ : ℂ) : QMat →ₗ[ℂ] QMat where
  toFun Z := ζ • ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) - Z
  map_add' Z₁ Z₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c Z := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm ζ c, smul_sub, RingHom.id_apply]

/-- **EXACT `D * gᴴ - gᴴ` ORDER-0 KRAUS MEMBERSHIP THEOREM (Site A gate → Site B slice):**
For EVERY admitted Site-A gate `localLiftA g ∈ ctx.G`, EVERY kernel probe `X ∈ ker_T` (missing edge
OR edge-corrected probe!), and EVERY `Z : QMat`:
1. `(K^(0)_{g, X}(Z) + K^(1)_{g, X}(Z)) ⊗ E_B(a, b) ∈ operatorKernelSpan ctx`,
2. `((star (lam a) * lam b) • K^(0)_{g, X}(R_Aᴴ Z R_A) + K^(1)_{g, X}(Z)) ⊗ E_B(a, b) ∈ operatorKernelSpan ctx`,
3. **`K^(0)_{g, X}(clockTwistMapA ctx (star (lam a) * lam b) Z) ⊗ E_B(a, b) ∈ operatorKernelSpan ctx`!** -/
theorem orderKrausMap_zero_clockTwist_mem_operatorKernelSpan (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (Z : QMat) (a b : Qubit) :
    ((orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b ∈ operatorKernelSpan ctx) ∧
    (((star (lam a) * lam b) •
        orderKrausMap g X 0 ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) +
        orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b ∈ operatorKernelSpan ctx) ∧
    (orderKrausMap g X 0 (clockTwistMapA ctx (star (lam a) * lam b) Z) ⊗ₖ eigenUnit U a b ∈
      operatorKernelSpan ctx) := by
  have hMemG := signed_clock_words_mem_G ctx hg
  have h1 : (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b ∈
      operatorKernelSpan ctx := by
    rw [← operatorEffect_liftA_adj_kron g X Z (eigenUnit U a b)]
    have hObs : (Z ⊗ₖ eigenUnit U a b) ⊗ₖ (1 : BusMat B) =
        ((Z ⊗ₖ eigenUnit U a b) ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by
      simp
    rw [hObs]
    exact Submodule.subset_span ⟨(⟨(localLiftA g)ᴴ, hMemG.1⟩, ⟨X, hX⟩, Z ⊗ₖ eigenUnit U a b, fun _ => 0), rfl⟩
  have h2 : ((star (lam a) * lam b) •
        orderKrausMap g X 0 ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) +
        orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b ∈ operatorKernelSpan ctx := by
    rw [← operatorEffect_D_mul_liftA_adj_eigenSlice ctx U lam hUl hUr hDiag g X Z a b]
    let M : Matter := (ctx.LA 1 * Z * (ctx.LA 1)ᴴ) ⊗ₖ (ctx.LB 1 * eigenUnit U a b * (ctx.LB 1)ᴴ)
    have hObs : M ⊗ₖ (1 : BusMat B) =
        (M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0)) := by
      simp
    rw [hObs]
    exact Submodule.subset_span ⟨(⟨sharedTemporalOp ctx.LA ctx.LB * (localLiftA g)ᴴ, hMemG.2.1⟩,
      ⟨X, hX⟩, M, fun _ => 0), rfl⟩
  have h3 : orderKrausMap g X 0 (clockTwistMapA ctx (star (lam a) * lam b) Z) ⊗ₖ eigenUnit U a b ∈
      operatorKernelSpan ctx := by
    have hSub : orderKrausMap g X 0 (clockTwistMapA ctx (star (lam a) * lam b) Z) ⊗ₖ eigenUnit U a b =
        ((star (lam a) * lam b) •
          orderKrausMap g X 0 ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) +
          orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b -
        (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) ⊗ₖ eigenUnit U a b := by
      have hL : orderKrausMap g X 0 (clockTwistMapA ctx (star (lam a) * lam b) Z) =
          ((star (lam a) * lam b) •
            orderKrausMap g X 0 ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) +
            orderKrausMap g X 1 Z) -
          (orderKrausMap g X 0 Z + orderKrausMap g X 1 Z) := by
        change orderKrausMap g X 0
            ((star (lam a) * lam b) • ((relativeClockA ctx)ᴴ * Z * relativeClockA ctx) - Z) = _
        rw [map_sub, map_smul]
        abel
      rw [hL]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.kroneckerMap_apply, sub_mul]
      ring
    rw [hSub]
    exact (operatorKernelSpan ctx).sub_mem h2 h1
  exact ⟨h1, h2, h3⟩

end SignedClockKrausLaws

/-! ## Section 4: NEW UNCONDITIONAL NON-MONOMIAL STRUCTURAL CLOSURES (`S1`, `S2`, `S3`) -/

section UnconditionalStructuralClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Non-Resonant Relative Clocks (`ζ_B ∉ {ζ_A, conj(ζ_A)}`):**
For any diagonalization `(U, lam)` of `relativeClockB ctx`, the twist superoperator
`clockTwistMapA ctx (star (lam 1) * lam 0)` is injective (equivalently bijective on `M₂(ℂ)`). -/
def NonResonantClocks (ctx : QuantumContext B) : Prop :=
  ∀ (U : QMat) (lam : Qubit → ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 →
    Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam → lam 0 ≠ lam 1 →
    LinearMap.ker (clockTwistMapA ctx (star (lam 1) * lam 0)) = ⊥

/-- Surjectivity of `clockTwistMapA ctx ζ` from injectivity on finite-dimensional `M₂(ℂ)`. -/
theorem clockTwistMapA_range_eq_top_of_ker_eq_bot (ctx : QuantumContext B) (ζ : ℂ)
    (hKer : LinearMap.ker (clockTwistMapA ctx ζ) = ⊥) :
    LinearMap.range (clockTwistMapA ctx ζ) = ⊤ :=
  LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hKer))

/-- **UNCONDITIONAL CLOSURE S1-B (Non-Resonant Order-0 Surjective-Kraus Exclusion):**
For ANY non-resonant `QuantumContext B` (arbitrary finite `B`, faithful OR singular `ω`), if ANY
family of admitted Site-A letters `g : ι → SiteGate B` and native kernel probes `X : ι → BusMat B`
has jointly surjective order-0 Kraus maps `⨆ k, range (orderKrausMap (g k) (X k) 0) = ⊤`,
then **`False`**! (Covers `F4`, non-resonant `AdvD`, and all non-resonant non-monomial words!) -/
theorem ctx_false_of_nonresonant_order0_kraus_surj_B {ι : Type*}
    (ctx : QuantumContext B) (hNR : NonResonantClocks ctx)
    (g : ι → SiteGate B) (hg : ∀ k, localLiftA (g k) ∈ ctx.G)
    (X : ι → BusMat B) (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hSurj : (⨆ k : ι, LinearMap.range (orderKrausMap (g k) (X k) 0)) = ⊤) :
    False := by
  obtain ⟨U, lam, hUl, hUr, hDiag, hlam⟩ := exists_relativeClockB_diag ctx
  have hTwistSurj : Function.Surjective (clockTwistMapA ctx (star (lam 1) * lam 0)) :=
    LinearMap.range_eq_top.mp (clockTwistMapA_range_eq_top_of_ker_eq_bot ctx _
      (hNR U lam hUl hUr hDiag hlam))
  let S : Submodule ℂ QMat :=
    { carrier := {A : QMat | A ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx}
      add_mem' := fun {A₁ A₂} h₁ h₂ => by
        change (A₁ + A₂) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.add_kronecker]
        exact (operatorKernelSpan ctx).add_mem h₁ h₂
      zero_mem' := by
        change (0 : QMat) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.zero_kronecker]
        exact (operatorKernelSpan ctx).zero_mem
      smul_mem' := fun c {A} hA => by
        change (c • A) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.smul_kronecker]
        exact (operatorKernelSpan ctx).smul_mem c hA }
  have hTopLe : (⊤ : Submodule ℂ QMat) ≤ S := by
    rw [← hSurj]
    refine iSup_le fun k => ?_
    rintro _ ⟨N, rfl⟩
    obtain ⟨Z, rfl⟩ := hTwistSurj N
    exact (orderKrausMap_zero_clockTwist_mem_operatorKernelSpan ctx U lam hUl hUr hDiag
      (g k) (hg k) (X k) (hX k) Z 1 0).2.2
  exact ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam
    fun A => hTopLe (Submodule.mem_top : A ∈ ⊤)

/-- **UNCONDITIONAL CLOSURE S1-A (Non-Resonant Site-A Mirror via `ctx.swap`):** -/
theorem ctx_false_of_nonresonant_order0_kraus_surj_A {ι : Type*}
    (ctx : QuantumContext B) (hNR : NonResonantClocks ctx.swap)
    (g : ι → SiteGate B) (hg : ∀ k, localLiftB (g k) ∈ ctx.G)
    (X : ι → BusMat B) (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hSurj : (⨆ k : ι, LinearMap.range (orderKrausMap (g k) (X k) 0)) = ⊤) :
    False := by
  refine ctx_false_of_nonresonant_order0_kraus_surj_B ctx.swap hNR g ?_ X ?_ hSurj
  · intro k
    change swapWholeMatrix (localLiftA (g k)) ∈ ctx.G
    have hSw : swapWholeMatrix (localLiftA (g k)) = localLiftB (g k) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
    rw [hSw]; exact hg k
  · intro k; exact (inQuantumShadowKernel_swap_iff ctx (X k)).mpr (hX k)

/-- **CONCRETE 1-KRAUS-TERM INVERTIBLE ORDER-0 OVERLAP COROLLARY (S1-B-1Kraus, covers `F4`!):**
If `NonResonantClocks ctx`, `localLiftA g ∈ ctx.G`, `X = matUnit i j ∈ ker_T` (`i ≠ j`, `H j i = 0`),
and there is a unique order-0 label `p` (`p.1 = 0`) where BOTH `siteBlock g j p` and `siteBlock g i p`
are invertible (`IsUnit`), while every other order-0 `p' ≠ p` has `siteBlock g j p' = 0 ∨ siteBlock g i p' = 0`,
then **`False`**! -/
theorem ctx_false_of_nonresonant_single_invertible_order0_overlap_B (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hNR : NonResonantClocks ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (hMissing : H j i = 0)
    (p : Label B) (hp0 : p.1 = 0)
    (hUnitJ : IsUnit (siteBlock g j p)) (hUnitI : IsUnit (siteBlock g i p))
    (hUnique : ∀ p' : Label B, p'.1 = 0 → p' ≠ p → siteBlock g j p' = 0 ∨ siteBlock g i p' = 0) :
    False := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    refine (hk _).mpr ⟨fun k => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
  obtain ⟨uJ, huJ⟩ := hUnitJ
  obtain ⟨uI, huI⟩ := hUnitI
  have hSurj : LinearMap.range (orderKrausMap g (matUnit i j) 0) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro Y
    refine ⟨uJ.inv * Y * uI.invᴴ, ?_⟩
    change (∑ r : Label B, ∑ s : Label B, matUnit i j r s •
      ∑ q : Label B, if q.1 = 0 then
        siteBlock g s q * (uJ.inv * Y * uI.invᴴ) * (siteBlock g r q)ᴴ else 0) = Y
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [matUnit, and_self, ↓reduceIte, one_smul]
        rw [Finset.sum_eq_single p]
        · rw [if_pos hp0, ← huJ, ← huI]
          have h1 : (uJ : QMat) * uJ.inv = 1 := uJ.val_inv
          have h2 : uI.invᴴ * (uI : QMat)ᴴ = 1 := by
            rw [← Matrix.conjTranspose_mul, uI.val_inv, Matrix.conjTranspose_one]
          calc (uJ : QMat) * (uJ.inv * Y * uI.invᴴ) * (uI : QMat)ᴴ
              = ((uJ : QMat) * uJ.inv) * Y * (uI.invᴴ * (uI : QMat)ᴴ) := by
                  simp only [Matrix.mul_assoc]
            _ = Y := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
        · intro q _ hqp
          by_cases hq0 : q.1 = 0
          · rw [if_pos hq0]
            rcases hUnique q hq0 hqp with h0 | h0 <;> simp [h0]
          · simp [hq0]
        · simp
      · intro s _ hsj; simp [matUnit, hsj]
      · simp
    · intro r _ hri
      exact Finset.sum_eq_zero fun s _ => by simp [matUnit, hri]
    · simp
  refine ctx_false_of_nonresonant_order0_kraus_surj_B (ι := Unit) ctx hNR
    (fun _ => g) (fun _ => hg) (fun _ => matUnit i j) (fun _ => hKer) ?_
  simp [hSurj]

/-- **UNCONDITIONAL CLOSURE S2-B (Arbitrary / Resonant / Commuting-Arm Combined `{gᴴ, D * gᴴ}` Exclusion):**
Works for **EVERY** clock configuration (including resonant `ζ_A = ζ_B` and commuting arms like
`AdvA`, `AdvB`, `AdvC`!) and arbitrary-rank `ω`: if for the diagonalization `(U, lam)` of
`relativeClockB ctx`, the combined `{D * gᴴ - gᴴ, gᴴ}` Kraus images over ANY family of admitted
Site-A letters `g` and native kernel probes `X` span `M₂(ℂ)`, then **`False`**! -/
theorem ctx_false_of_combined_D_adj_kraus_surj_B {ι : Type*}
    (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (g : ι → SiteGate B) (hg : ∀ k, localLiftA (g k) ∈ ctx.G)
    (X : ι → BusMat B) (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hSurj :
      (⨆ k : ι,
        LinearMap.range ((orderKrausMap (g k) (X k) 0).comp
          (clockTwistMapA ctx (star (lam 1) * lam 0))) ⊔
        LinearMap.range (orderKrausMap (g k) (X k) 0 + orderKrausMap (g k) (X k) 1)) = ⊤) :
    False := by
  let S : Submodule ℂ QMat :=
    { carrier := {A : QMat | A ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx}
      add_mem' := fun {A₁ A₂} h₁ h₂ => by
        change (A₁ + A₂) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.add_kronecker]
        exact (operatorKernelSpan ctx).add_mem h₁ h₂
      zero_mem' := by
        change (0 : QMat) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.zero_kronecker]
        exact (operatorKernelSpan ctx).zero_mem
      smul_mem' := fun c {A} hA => by
        change (c • A) ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx
        rw [Matrix.smul_kronecker]
        exact (operatorKernelSpan ctx).smul_mem c hA }
  have hTopLe : (⊤ : Submodule ℂ QMat) ≤ S := by
    rw [← hSurj]
    refine iSup_le fun k => sup_le ?_ ?_
    · rintro _ ⟨Z, rfl⟩
      exact (orderKrausMap_zero_clockTwist_mem_operatorKernelSpan ctx U lam hUl hUr hDiag
        (g k) (hg k) (X k) (hX k) Z 1 0).2.2
    · rintro _ ⟨Z, rfl⟩
      exact (orderKrausMap_zero_clockTwist_mem_operatorKernelSpan ctx U lam hUl hUr hDiag
        (g k) (hg k) (X k) (hX k) Z 1 0).1
  exact ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam
    fun A => hTopLe (Submodule.mem_top : A ∈ ⊤)

/-- **UNCONDITIONAL CLOSURE S2-A (Site-A Mirror via `ctx.swap`):** -/
theorem ctx_false_of_combined_D_adj_kraus_surj_A {ι : Type*}
    (ctx : QuantumContext B)
    (U : QMat) (lam : Qubit → ℂ)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hDiag : Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam) (hlam : lam 0 ≠ lam 1)
    (g : ι → SiteGate B) (hg : ∀ k, localLiftB (g k) ∈ ctx.G)
    (X : ι → BusMat B) (hX : ∀ k, InQuantumShadowKernel ctx.ω.matrix ctx.T (X k))
    (hSurj :
      (⨆ k : ι,
        LinearMap.range ((orderKrausMap (g k) (X k) 0).comp
          (clockTwistMapA ctx.swap (star (lam 1) * lam 0))) ⊔
        LinearMap.range (orderKrausMap (g k) (X k) 0 + orderKrausMap (g k) (X k) 1)) = ⊤) :
    False := by
  refine ctx_false_of_combined_D_adj_kraus_surj_B ctx.swap U lam hUl hUr hDiag hlam g ?_ X ?_ hSurj
  · intro k
    change swapWholeMatrix (localLiftA (g k)) ∈ ctx.G
    have hSw : swapWholeMatrix (localLiftA (g k)) = localLiftB (g k) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
    rw [hSw]; exact hg k
  · intro k; exact (inQuantumShadowKernel_swap_iff ctx (X k)).mpr (hX k)

/-- **UNCONDITIONAL CLOSURE S3 (All-Letters Order-Normalizing Cross-Order Exclusion):**
On ANY strict-B2 cross-order-edge `IGGI_A` context (`H x y ≠ 0`, `x.1 ≠ y.1`), if every letter in
`wordLetters` normalizes physical order (`lᴴ Z_order l = ± Z_order`), then **`False`** via the
marked-edge terminal population annihilator (`OnePureCloseAll.lean:97, 140, 155`).
Equivalently, every surviving cross-order word MUST contain an order-mixing letter! -/
theorem ctx_false_of_word_normalizesPhysicalOrder (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0)
    (wordLetters : List (LocalLetter B)) (hTWord : localCircuit wordLetters = ctx.T)
    (hNorm : ∀ l ∈ wordLetters, NormalizesPhysicalOrder l.toMatrix) :
    False := by
  have hTNorm : NormalizesPhysicalOrder ctx.T :=
    hTWord ▸ localCircuit_normalizesPhysicalOrder_of_letters wordLetters hNorm
  exact ctx_false_of_marked_edge_terminal_pop_zero ctx H hd hn hk x y he
    (fun k => compressedEffect_cross_order_zero_of_normalizesPhysicalOrder ctx hTNorm k x y hCross)

end UnconditionalStructuralClosures

/-! ## Section 5: Core Export `iggi_cross_signed_clock_capture` & Consumer Returns (`11 / 1000`) -/

section CoreExportAndConsumerBridge

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Signed Clock-Capture Contradiction Predicate (`HasSignedClockCaptureOrMarkedEdge`):**
Captures EVERY direct-`False` exit of `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` on an extracted
cross-order `IGGI_A` chart `(ctx, H, x, y, wordLetters)`:
- **Site-B Commutant Capture:**
  - `1B.i` (4-dim single eigenbasis slice `M₂(ℂ) ⊗ E_B(1, 0) ≤ operatorKernelSpan ctx`),
  - `1B.ii` (exact stacked matter-map kernel inclusion `ker L_{W, X} ≤ ker C_B` over any finite family
    `W : Fin k → Gate B`, `X : Fin k → BusMat B`, equivalent to `rank(L) - rank(L|_{ker C_B}) = 8`
    and `rank([L; C_B]) = rank(L)`!),
  - `1B.iii` (`S1-B`: non-resonant order-0 Kraus surjectivity),
  - `1B.iv` (`S2-B`: combined `{gᴴ, D * gᴴ}` Kraus surjectivity for arbitrary/resonant/commuting clocks),
- **Site-A Commutant Capture (`ctx.swap` mirror):**
  - `1A.i`–`1A.iv` (exact Site-A mirrors),
- **Marked-Edge Population Annihilator:**
  - `2.i` (`∀ r, edgePopMatrix ctx x y r ∈ operatorKernelSpan ctx`),
  - `2.ii` (`∀ r, compressedEffect ctx.ω.matrix ctx.T r x y = 0`),
  - `2.iii` (`S3`: `∀ l ∈ wordLetters, NormalizesPhysicalOrder l.toMatrix`). -/
def HasSignedClockCaptureOrMarkedEdge (ctx : QuantumContext B)
    (x y : Label B) (wordLetters : List (LocalLetter B)) : Prop :=
  -- Arm 1B: Site-B commutant capture
  (∃ (U : QMat) (lam : Qubit → ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
    ∀ A : QMat, A ⊗ₖ eigenUnit U 1 0 ∈ operatorKernelSpan ctx) ∨
  (∃ (k : ℕ) (W : Fin k → Gate B) (X : Fin k → BusMat B),
    (∀ i, W i ∈ ctx.G) ∧
    (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapB ctx)) ∨
  (NonResonantClocks ctx ∧
    ∃ (k : ℕ) (g : Fin k → SiteGate B) (X : Fin k → BusMat B),
      (∀ i, localLiftA (g i) ∈ ctx.G) ∧
      (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
      (⨆ i : Fin k, LinearMap.range (orderKrausMap (g i) (X i) 0)) = ⊤) ∨
  (∃ (U : QMat) (lam : Qubit → ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * relativeClockB ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
    ∃ (k : ℕ) (g : Fin k → SiteGate B) (X : Fin k → BusMat B),
      (∀ i, localLiftA (g i) ∈ ctx.G) ∧
      (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
      (⨆ i : Fin k,
        LinearMap.range ((orderKrausMap (g i) (X i) 0).comp
          (clockTwistMapA ctx (star (lam 1) * lam 0))) ⊔
        LinearMap.range (orderKrausMap (g i) (X i) 0 + orderKrausMap (g i) (X i) 1)) = ⊤) ∨
  -- Arm 1A: Site-A commutant capture (exact GI mirror)
  (∃ (U : QMat) (lam : Qubit → ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
    ∀ A : QMat, eigenUnit U 1 0 ⊗ₖ A ∈ operatorKernelSpan ctx) ∨
  (∃ (k : ℕ) (W : Fin k → Gate B) (X : Fin k → BusMat B),
    (∀ i, W i ∈ ctx.G) ∧
    (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
    LinearMap.ker (stackedMatterMap W X) ≤ LinearMap.ker (commMapA ctx)) ∨
  (NonResonantClocks ctx.swap ∧
    ∃ (k : ℕ) (g : Fin k → SiteGate B) (X : Fin k → BusMat B),
      (∀ i, localLiftB (g i) ∈ ctx.G) ∧
      (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
      (⨆ i : Fin k, LinearMap.range (orderKrausMap (g i) (X i) 0)) = ⊤) ∨
  (∃ (U : QMat) (lam : Qubit → ℂ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * relativeClockA ctx * U = Matrix.diagonal lam ∧ lam 0 ≠ lam 1 ∧
    ∃ (k : ℕ) (g : Fin k → SiteGate B) (X : Fin k → BusMat B),
      (∀ i, localLiftB (g i) ∈ ctx.G) ∧
      (∀ i, InQuantumShadowKernel ctx.ω.matrix ctx.T (X i)) ∧
      (⨆ i : Fin k,
        LinearMap.range ((orderKrausMap (g i) (X i) 0).comp
          (clockTwistMapA ctx.swap (star (lam 1) * lam 0))) ⊔
        LinearMap.range (orderKrausMap (g i) (X i) 0 + orderKrausMap (g i) (X i) 1)) = ⊤) ∨
  -- Arm 2: Marked-edge population annihilator & order-normalizing exclusion S3
  (∀ r : Label B, edgePopMatrix ctx x y r ∈ operatorKernelSpan ctx) ∨
  (∀ r : Label B, compressedEffect ctx.ω.matrix ctx.T r x y = 0) ∨
  (∀ l ∈ wordLetters, NormalizesPhysicalOrder l.toMatrix)

/-- **CORE EXPORT (`iggi_cross_signed_clock_capture`):**
Directly discharges **`False`** on ANY strict-B2 cross-order-edge `QuantumContext B` (arbitrary
finite nonempty `B`, singular OR faithful `ω`, IG or GI) satisfying
`HasSignedClockCaptureOrMarkedEdge ctx H x y wordLetters`. -/
theorem iggi_cross_signed_clock_capture (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (wordLetters : List (LocalLetter B)) (hTWord : localCircuit wordLetters = ctx.T)
    (hCap : HasSignedClockCaptureOrMarkedEdge ctx x y wordLetters) :
    False := by
  have hCross : x.1 ≠ y.1 := by rw [hx, hy]; decide
  rcases hCap with
    ⟨U, lam, hUl, hUr, hDiag, hlam, hSlice⟩ |
    ⟨_, W, X, hW, hX, hKerLe⟩ |
    ⟨hNR, _, g, X, hg, hX, hSurj⟩ |
    ⟨U, lam, hUl, hUr, hDiag, hlam, _, g, X, hg, hX, hSurj⟩ |
    ⟨U, lam, hUl, hUr, hDiag, hlam, hSlice⟩ |
    ⟨_, W, X, hW, hX, hKerLe⟩ |
    ⟨hNR, _, g, X, hg, hX, hSurj⟩ |
    ⟨U, lam, hUl, hUr, hDiag, hlam, _, g, X, hg, hX, hSurj⟩ |
    hEdgePopSpan |
    hEdgePopZero |
    hNorm
  · exact ctx_false_of_eigenSlice_in_operatorKernelSpan_B ctx U lam hUl hUr hDiag hlam hSlice
  · exact ctx_false_of_stackedMatterMap_ker_le_commB ctx W X hW hX hKerLe
  · exact ctx_false_of_nonresonant_order0_kraus_surj_B ctx hNR g hg X hX hSurj
  · exact ctx_false_of_combined_D_adj_kraus_surj_B ctx U lam hUl hUr hDiag hlam g hg X hX hSurj
  · exact ctx_false_of_eigenSlice_in_operatorKernelSpan_A ctx U lam hUl hUr hDiag hlam hSlice
  · exact ctx_false_of_stackedMatterMap_ker_le_commA ctx W X hW hX hKerLe
  · exact ctx_false_of_nonresonant_order0_kraus_surj_A ctx hNR g hg X hX hSurj
  · exact ctx_false_of_combined_D_adj_kraus_surj_A ctx U lam hUl hUr hDiag hlam g hg X hX hSurj
  · exact ctx_false_of_marked_edge_pop_in_operatorKernelSpan ctx H hH hd hk x y he hEdgePopSpan
  · exact ctx_false_of_marked_edge_terminal_pop_zero ctx H hd hn hk x y he hEdgePopZero
  · exact ctx_false_of_word_normalizesPhysicalOrder ctx H hd hn hk x y hCross he wordLetters
      hTWord hNorm

/-- **DIRECT CHART-LEVEL CONSUMER RETURN TO MODULE #133 (`11 / 1000`):**
Upgrades `DoubleFaceSpectral.lean:quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`
on the exact same extracted chart so that EITHER `HasSignedClockCaptureOrMarkedEdge` (returning
`False` directly via `iggi_cross_signed_clock_capture`) OR the checked double-face primal /
congruence spectral exit closes `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_signed_clock_capture_or_doubleFace_spectral
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordLetters : List (LocalLetter (Fin rest))) (hTWord : localCircuit wordLetters = ctx.T)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hCaptureOrSpectral :
      HasSignedClockCaptureOrMarkedEdge ctx x y wordLetters ∨
      (∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        ∀ s : ℂ, (s = 1 ∨ s = -1) →
          (∀ P R : Matter,
            P.IsHermitian → P * P = P → P * ctx.ω.matrix * P = ctx.ω.matrix →
            R.IsHermitian → R * R = R →
            R * Classification.partialTranspose ctx.ω.matrix * R =
              Classification.partialTranspose ctx.ω.matrix →
            ∀ z : Label (Fin rest) → ℂ,
              (∀ i : Label (Fin rest), f i ≠ s → z i = 0) →
              (∑ i : Label (Fin rest), star (z i) * z i = 1) →
              ∀ σ : Matter, σ.PosSemidef → (Classification.partialTranspose σ).PosSemidef →
                P * σ * P = σ →
                R * Classification.partialTranspose σ * R = Classification.partialTranspose σ →
                (∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * σ).trace.re = 0) →
                0 ≤ (shiftedPTPullback ctx v z * σ).trace.re) ∨
          ((∀ i : {i : Label (Fin rest) // f i = s}, 0 ≤ shiftedPencilDiag ctx v i.1) ∧
           (∀ i j : {i : Label (Fin rest) // f i = s},
             shiftedPencilDiag ctx v i.1 = 0 →
             (shiftedPencilBeta ctx H v : ℂ) * H i.1 j.1 = 0) ∧
           (∀ k : {i : Label (Fin rest) // f i = s},
             0 ≤ 1 + shiftedPencilBeta ctx H v *
               (congruenceNormalizedH_isHermitian
                 (fun i : {i : Label (Fin rest) // f i = s} => shiftedPencilDiag ctx v i.1)
                 (hH.submatrix Subtype.val)).eigenvalues k)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hCaptureOrSpectral with hCap | hSpec
  · exact (iggi_cross_signed_clock_capture ctx H hH hd hn hk x y hx hy he wordLetters
      hTWord hCap).elim
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hSpec

/-- **SAME-LAYOUT UNIFIED SIGNED CLOCK-CAPTURE MASTER (`V2.V.ROWS.Q.2.IGGI_A`):**
Extracts the `.quantum` model ONCE via `quantum_model_to_context_full_alphabet_with_order`
(`DoubleFaceSpectral.lean:104`) and discharges `¬ thresholdCompatible .pos (entanglementSignal m)
(1 / 100) (1 / 1000)` across ALL proved unconditional subfamilies and exits:
1. Signed clock-conjugate commutant capture (`S1-B/A`, `S2-B/A`, 4-dim eigenbasis slice,
   exact 8-dim stacked rank-drop) & marked-edge / order-normalizing (`S3`),
2. Module #138 unconditional subfamilies `U1` (row-factored), `U2A/U2B` (asymmetric separated IG/GI),
   and `U3A/U3B` (both-low bus-factored interleaved — covering the resonant `AdvD` rank-drop boundary!),
3. Checked sector PSD exit (`Exit CS` / `HasContractiveFactorization`) through Module #133! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_signed_clock_capture_master
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ {rest : ℕ} (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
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
          ∃ (x y : Label (Fin rest)), x.1 = 0 ∧ y.1 = 1 ∧ H x y ≠ 0 ∧
          (HasSignedClockCaptureOrMarkedEdge ctx x y wordLetters ∨
           (HasRowFactoredBob ctx.T ∨ HasRowFactoredAlice ctx.T) ∨
           ((∀ a b, matterClockSliceSubspace ctx a b = ⊤) ∧
            7 ≤ Module.finrank ℂ (crossRectangleImage ctx) ∧
            ∃ wordA wordB : List (LocalLetter (Fin rest)),
              wordLetters = wordA ++ wordB ∧
              (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g) ∧
              (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g)) ∨
           ((∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤) ∧
            7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap) ∧
            ∃ wordB wordA : List (LocalLetter (Fin rest)),
              wordLetters = wordB ++ wordA ∧
              (∀ l ∈ wordB, ∃ g, l = LocalLetter.siteB g) ∧
              (∀ l ∈ wordA, ∃ g, l = LocalLetter.siteA g)) ∨
           (∀ g, LocalLetter.siteB g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
           (∀ g, LocalLetter.siteA g ∈ wordLetters → IsBusFactoredSiteLetter g) ∨
           (∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
             (∀ i, f i = 1 ∨ f i = -1) →
             Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
             reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
               (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
             (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
             ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
             ∀ s : ℂ, (s = 1 ∨ s = -1) →
               HasContractiveFactorization ctx f s v))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, _, wordLetters, temporalLetters,
    hω, _, _, _, _, hWordMem, hTempMem, hTWord, hDWord, hT, hOutEq⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, x, y, hx, hy, he, hCase⟩ :=
    hBranch hrest e hOrder ctx wordLetters temporalLetters hω hWordMem hTempMem hTWord hDWord hT
  let ρ : Density (Qubit × Fin rest) := m.point.mediator.reindex e
  have hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix := hOutEq.symm
  rcases hCase with hCap | hU1 | hU2A | hU2B | hU3A | hU3B | hContr
  · exact (iggi_cross_signed_clock_capture ctx H hH hd hn hk x y hx hy he wordLetters
      hTWord hCap).elim
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_hasRowFactoredBob_or_Alice
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hU1
  · obtain ⟨hFullA, hrA, wordA, wordB, hSplit, hOnlyA, hOnlyB⟩ := hU2A
    have hMemB : ∀ l ∈ wordB, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordA hl)
    have hTApp : ctx.T = localCircuit (wordA ++ wordB) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_IG_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordA wordB hOnlyA hOnlyB hMemB hTApp
      H hH hd hn hk hFullA hrA x y hx hy he ρ hOut
  · obtain ⟨hFullB, hrB, wordB, wordA, hSplit, hOnlyB, hOnlyA⟩ := hU2B
    have hMemA : ∀ l ∈ wordA, l.toMatrix ∈ ctx.G := fun l hl =>
      hWordMem l (hSplit ▸ List.mem_append_right wordB hl)
    have hTApp : ctx.T = localCircuit (wordB ++ wordA) := by rw [← hSplit, hTWord]
    exact quantum_strict_b2_r2_iggi_cross_not_gie_of_GI_separated_word
      kappa m hB hG hBg e hOrder ctx hω hT wordB wordA hOnlyB hOnlyA hMemA hTApp
      H hH hd hn hk hFullB hrB x y hx hy he ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteB_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3A H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_busFactored_siteA_interleaved
      kappa m hB hG hBg e hOrder ctx hω hT wordLetters hTWord.symm hU3B H hH hd hn hk ρ hOut
  · exact quantum_strict_b2_r2_iggi_cross_not_gie_of_contractive_factorization
      kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut hContr

end CoreExportAndConsumerBridge

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISignedClockCapture
