import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

/-!
# Shifted `η = 11/1000` Component-Pinching Margin Consumer, Unconditional All-`|B|`
Type II Bounded Local Reducing Space (`dim ≤ 4|C| ≤ 8`), Type I Bare Bus Cuts (`P_D Q_C`),
Coherence-vs-Annihilation Mixed-Letter Law, and Unified `V2.V.ROWS.Q.3.EQ_TILTED` Assembly

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-PAULI-PACKETS-MARGIN`
Wave:  `WAVE-20261201-EQTILTED-SIGNED-PAULI-PACKETS-MARGIN-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, zero edits to frozen modules,
zero `ω`-invertibility assumptions, zero singular-endpoint exclusions):

1. **Section 1 — Shifted `η = 11/1000` Homogeneous Pencil & Component-Pinching Margin Consumer:**
   - `shiftedEdgePencil ctx H i j η a b` (`a²(D_i + η I) + 2ab C_{ij} + b²|H_{ij}|²(D_j + η I)`),
   - `shifted_edge_posSemidef_of_homogeneous_pencil` (handles singular endpoints directly via real
     homogeneous discriminant — zero division by `D_i` or `D_j`!),
   - `strictB2_matching_shifted_margin_of_homogeneous_pencils` (component pinching on any normalized
     PSD mediator density `ρ` yields `(terminalPT ctx ρ.matrix + η • 1).PosSemidef`),
   - `quantum_strict_b2_r3_eq_tilted_not_gie_of_shifted_margin_pencils` (feeds checked
     `two_qubit_partialTranspose_neg_part_le_of_quadForm_bound` at literal `η = 11/1000` →
     `not_gie_of_posSemidef_add_margin` → `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`).

2. **Section 2 — Unconditional All-`|B|` Type II Bounded Local Reducing Space Theorem:**
   - Exact Pauli-coefficient decomposition `P_g(O) = I ⊗ A_g(O) + X ⊗ X_g(O) + Y ⊗ Y_g(O) + Z ⊗ Z_g(O)`,
   - For every matching component `c` (`|C| ≤ 2`) and every admitted Alice gate `g`, defines
     `typeIICompRange` (`ran P_C`), `typeIIOffPhaseImage` (`U_C = span_O Z_g(O) ran P_C`), and
     `typeIIReducingSpace` (`W_C = ran P_C ⊔ U_C`),
   - Proves unconditionally across arbitrary finite nonempty `B`:
     * `typeII_U_orthogonal_of_ne`: `U_c ⊥ U_d` for `c ≠ d`,
     * `typeII_Z_maps_U_to_ranP`: `Z_g(O) U_c ≤ ran P_c`,
     * `typeII_W_invariant_all_pauli_coeffs`: ALL FOUR Pauli coefficients `(A_g(O), X_g(O), Y_g(O), Z_g(O))`
       preserve `W_c`,
     * `typeII_W_finrank_le`: `Module.finrank ℂ W_c ≤ 4 * |C| ≤ 8` (via `Z_g(1) = 0`),
     * `typeII_W_proj_conjugates_to_bare_bus_proj`: the orthogonal projector `P_{W_c}` conjugates under `g`
       to a bare bus projector `g * (1 ⊗ P_{W_c}) * gᴴ = 1 ⊗ Q_bare` (`Q_bare` Hermitian idempotent!).

3. **Section 3 — Unconditional All-`|B|` Type I Bare Bus Cuts (`P_D Q_C`) & Mixed-Letter Coherence Law:**
   - For every zero-off-phase Alice gate `g` (`eq_tilted_zero_off_phase_component_projector`) and
     components `c, d`: proves `P_d * Q_c = Q_c * P_d` is a Hermitian idempotent of integer trace
     `k ∈ {0, 1, 2}` (`k ≤ |D| ≤ 2`), characterizes `k = 0` (`= 0`) and `k = |D|` (`= P_d`, rank-2
     exact two-fibre intertwiner on phase edges), and proves pullback containment inside `siteSupport C`.
   - Proves `eq_tilted_mixed_letter_bob_controlled_coherence_annihilation`: whenever `localLiftA gA,
     localLiftB gB ∈ ctx.G` with Bob gate `gB = E_{00} ⊗ V_0 + E_{11} ⊗ V_1` controlled in an
     orthonormal Bob basis and `X ∈ InQuantumShadowKernel`, the off-diagonal Bob coherence `ω_B(0, 1) ≠ 0`
     forces `Tr((V_1ᴴ * V_0) * M_{a, a'}) = 0` (the exact coherence-vs-annihilation duality discovered
     in Phase 0A Suite 3).

4. **Section 4 — Unified Master Assembly (`quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin`):**
   - Combines 100% unconditional `PureChoiA` closure (`EqTiltedSignedOrbit.lean:1401`) with the
     shifted `η = 11/1000` homogeneous-pencil consumer on the non-`PureChoiA` branch, exposing
     honestly the sole remaining unpaid mixed-letter non-`PureChoiA` → shifted-pencil step.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonPureClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private embedMatrix embedMatrix_image embedMatrix_off_range from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private cut_of_component siteSupport kron_one_left_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private posSemidef_finset_sum componentBlock_singleton componentBlock_pair
  principal_submatrix_posSemidef matching_component_singleton_or_pair
  partialTranspose_finset_sum terminalPT_smul terminalPT_isHermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open private embedMatrix_terminalPT_eq edgeCouplingPT_isHermitian
  matching_mul_off_phase_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open private unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Shifted `η = 11/1000` Homogeneous Pencil & Component-Pinching Margin Consumer -/

/-- The homogeneous shifted phase-edge partial-transpose pencil at slack `η`:
`a² (D_i + η I) + 2 a b C_{ij} + b² |H_{ij}|² (D_j + η I)`.
Works uniformly even when endpoints `D_i` or `D_j` are singular (never divides by `D_i` or `D_j`). -/
def shiftedEdgePencil (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (i j : Bus B) (η : ℝ) (a b : ℝ) : Matter :=
  ((a * a : ℝ) : ℂ) • (terminalPT ctx (Matrix.single i i 1) + (η : ℂ) • (1 : Matter)) +
  ((2 * a * b : ℝ) : ℂ) • edgeCouplingPT ctx H i j +
  ((b * b * Complex.normSq (H i j) : ℝ) : ℂ) •
    (terminalPT ctx (Matrix.single j j 1) + (η : ℂ) • (1 : Matter))

private theorem real_quad_discriminant_of_nonneg (A B' C' : ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a * a * A + 2 * a * b * C' + b * b * B') :
    C' * C' ≤ A * B' := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hB : 0 ≤ B' := by simpa using h 0 1
  by_cases hB0 : B' = 0
  · subst hB0
    have hC0 : C' = 0 := by
      by_contra hne
      have h2 := h (1 : ℝ) (-(A + 1) / (2 * C'))
      have h2' : (1 : ℝ) * 1 * A + 2 * 1 * (-(A + 1) / (2 * C')) * C' +
          (-(A + 1) / (2 * C')) * (-(A + 1) / (2 * C')) * 0 = -1 := by
        field_simp [hne]; ring
      rw [h2'] at h2
      linarith
    simp [hC0]
  · have hBpos : 0 < B' := lt_of_le_of_ne hB (Ne.symm hB0)
    have hq := h B' (-C')
    have hFact : B' * B' * A + 2 * B' * (-C') * C' + (-C') * (-C') * B' =
        B' * (A * B' - C' * C') := by ring
    rw [hFact] at hq
    have hDiff : 0 ≤ A * B' - C' * C' := nonneg_of_mul_nonneg_right hq hBpos
    linarith

private theorem mat_posSemidef_two_det_nonneg (ρ₂ : QMat) (hρ : ρ₂.PosSemidef) :
    Complex.normSq (ρ₂ 1 0) ≤ (ρ₂ 0 0).re * (ρ₂ 1 1).re := by
  have hH : ρ₂.IsHermitian := hρ.isHermitian
  have h01 : ρ₂ 0 1 = star (ρ₂ 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 0) 1).symm
  have h00_im : (ρ₂ 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h11_im : (ρ₂ 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have hQuad : ∀ a b : ℝ,
      0 ≤ a * a * (ρ₂ 0 0).re + 2 * a * b * Complex.normSq (ρ₂ 1 0) +
        b * b * (Complex.normSq (ρ₂ 1 0) * (ρ₂ 1 1).re) := by
    intro a b
    let w : Qubit → ℂ := ![((a : ℂ)), ((b : ℂ) * ρ₂ 1 0)]
    have hw := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 w)).1
    have hExp :
        star w ⬝ᵥ (ρ₂ *ᵥ w) =
          (((a * a * (ρ₂ 0 0).re + 2 * a * b * Complex.normSq (ρ₂ 1 0) +
            b * b * (Complex.normSq (ρ₂ 1 0) * (ρ₂ 1 1).re) : ℝ)) : ℂ) := by
      have hr0 : ρ₂ 0 0 = ((ρ₂ 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
      have hr1 : ρ₂ 1 1 = ((ρ₂ 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
      have hNorm : star (ρ₂ 1 0) * ρ₂ 1 0 = (Complex.normSq (ρ₂ 1 0) : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj (ρ₂ 1 0)
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_mul', h01]
      rw [hr0, hr1]
      have hStarA : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
      have hStarB : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
      rw [hStarA, hStarB]
      push_cast
      calc
        (a : ℂ) * (((ρ₂ 0 0).re : ℂ) * (a : ℂ) + star (ρ₂ 1 0) * ((b : ℂ) * ρ₂ 1 0)) +
            (b : ℂ) * star (ρ₂ 1 0) * (ρ₂ 1 0 * (a : ℂ) + ((ρ₂ 1 1).re : ℂ) * ((b : ℂ) * ρ₂ 1 0))
            = (a : ℂ) * (a : ℂ) * ((ρ₂ 0 0).re : ℂ) +
              (a : ℂ) * (b : ℂ) * (star (ρ₂ 1 0) * ρ₂ 1 0) +
              (a : ℂ) * (b : ℂ) * (star (ρ₂ 1 0) * ρ₂ 1 0) +
              (b : ℂ) * (b : ℂ) * (star (ρ₂ 1 0) * ρ₂ 1 0) * ((ρ₂ 1 1).re : ℂ) := by ring
        _ = (a : ℂ) * (a : ℂ) * ((ρ₂ 0 0).re : ℂ) +
              2 * (a : ℂ) * (b : ℂ) * (Complex.normSq (ρ₂ 1 0) : ℂ) +
              (b : ℂ) * (b : ℂ) * ((Complex.normSq (ρ₂ 1 0) : ℂ) * ((ρ₂ 1 1).re : ℂ)) := by
              rw [hNorm]; ring
    rw [hExp, Complex.ofReal_re] at hw
    exact hw
  by_cases hN : Complex.normSq (ρ₂ 1 0) = 0
  · rw [hN]
    exact mul_nonneg (Complex.nonneg_iff.mp hρ.diag_nonneg).1 (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  · have hNpos : 0 < Complex.normSq (ρ₂ 1 0) :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hN)
    have hD := real_quad_discriminant_of_nonneg (ρ₂ 0 0).re
      (Complex.normSq (ρ₂ 1 0) * (ρ₂ 1 1).re) (Complex.normSq (ρ₂ 1 0)) hQuad
    have hMul : Complex.normSq (ρ₂ 1 0) * Complex.normSq (ρ₂ 1 0) ≤
        Complex.normSq (ρ₂ 1 0) * ((ρ₂ 0 0).re * (ρ₂ 1 1).re) := by linarith
    exact le_of_mul_le_mul_left hMul hNpos

private theorem herm_quad_im_zero {α : Type*} [Fintype α]
    (M : CMatrix α α) (hM : M.IsHermitian) (y : α → ℂ) :
    (star y ⬝ᵥ (M *ᵥ y)).im = 0 := by
  have hStar : star (star y ⬝ᵥ (M *ᵥ y)) = star y ⬝ᵥ (M *ᵥ y) := by
    calc
      star (star y ⬝ᵥ (M *ᵥ y))
          = ∑ i : α, ∑ j : α, y i * (star (M i j) * star (y j)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
              star_mul', star_star]
      _ = ∑ j : α, ∑ i : α, star (y j) * (M j i * y i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hij : star (M i j) = M j i := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq j) i
            rw [hij]; ring
      _ = star y ⬝ᵥ (M *ᵥ y) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have him := congrArg Complex.im hStar
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- **Shifted Phase-Edge Positivity from Homogeneous Pencil (Handles Singular Endpoints!):**
If `shiftedEdgePencil ctx H (e 0) (e 1) η a b ⪰ 0` for all `a, b : ℝ`, then for EVERY `2 × 2`
PSD block `ρ₂ ⪰ 0`, `terminalPT ctx (embedMatrix e ρ₂) + (η * Tr(ρ₂)) • 1 ⪰ 0`. -/
theorem shifted_edge_posSemidef_of_homogeneous_pencil (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0)
    (η : ℝ)
    (hPen : ∀ a b : ℝ, (shiftedEdgePencil ctx H (e 0) (e 1) η a b).PosSemidef)
    (ρ₂ : QMat) (hρ : ρ₂.PosSemidef) :
    (terminalPT ctx (embedMatrix e ρ₂) + ((η : ℂ) * ρ₂.trace) • (1 : Matter)).PosSemidef := by
  let D0 : Matter := terminalPT ctx (Matrix.single (e 0) (e 0) 1) + (η : ℂ) • (1 : Matter)
  let D1 : Matter := terminalPT ctx (Matrix.single (e 1) (e 1) 1) + (η : ℂ) • (1 : Matter)
  let Ce : Matter := edgeCouplingPT ctx H (e 0) (e 1)
  have h1H : ((η : ℂ) • (1 : Matter)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hS : star (η : ℂ) = (η : ℂ) := Complex.conj_ofReal η
    rw [hS]
  have hSingleH (i : Bus B) : (Matrix.single i i (1 : ℂ) : CMatrix (Bus B) (Bus B)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = b ∧ i = a
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (i = a ∧ i = b) := fun ⟨x, y⟩ => h1 ⟨y, x⟩
      simp [h1, h2]
  have hD0H : D0.IsHermitian :=
    (terminalPT_isHermitian ctx _ (hSingleH (e 0))).add h1H
  have hD1H : D1.IsHermitian :=
    (terminalPT_isHermitian ctx _ (hSingleH (e 1))).add h1H
  have hCeH : Ce.IsHermitian := edgeCouplingPT_isHermitian ctx H hH hNe (e 0) (e 1)
  have hNormPos : 0 < Complex.normSq (H (e 0) (e 1)) := Complex.normSq_pos.mpr hEdge
  have hρH : ρ₂.IsHermitian := hρ.isHermitian
  have h01 : ρ₂ 0 1 = star (ρ₂ 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hρH.eq 0) 1).symm
  have h00_im : (ρ₂ 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hρH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h11_im : (ρ₂ 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hρH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have hr0Eq : ρ₂ 0 0 = ((ρ₂ 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
  have hr1Eq : ρ₂ 1 1 = ((ρ₂ 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
  have hTrρ : ρ₂.trace = ρ₂ 0 0 + ρ₂ 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hMixReal :
      H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1 =
        ((2 * (H (e 0) (e 1) * ρ₂ 1 0).re : ℝ) : ℂ) := by
    rw [h01, ← star_mul']
    have hEq : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
      apply Complex.ext
      · simp; ring
      · simp
    exact hEq (H (e 0) (e 1) * ρ₂ 1 0)
  have hDecomp :
      terminalPT ctx (embedMatrix e ρ₂) + ((η : ℂ) * ρ₂.trace) • (1 : Matter) =
        ((ρ₂ 0 0).re : ℂ) • D0 + ((ρ₂ 1 1).re : ℂ) • D1 +
          (((2 * (H (e 0) (e 1) * ρ₂ 1 0).re / Complex.normSq (H (e 0) (e 1)) : ℝ)) : ℂ) • Ce := by
    rw [embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge ρ₂, hTrρ, hMixReal]
    rw [← hr0Eq, ← hr1Eq]
    dsimp only [D0, D1, Ce]
    push_cast
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hDecomp]
  have hSumH :
      (((ρ₂ 0 0).re : ℂ) • D0 + ((ρ₂ 1 1).re : ℂ) • D1 +
        (((2 * (H (e 0) (e 1) * ρ₂ 1 0).re / Complex.normSq (H (e 0) (e 1)) : ℝ)) : ℂ) • Ce).IsHermitian := by
    have hSmulH (r : ℝ) (M : Matter) (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq]
      have hS : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      rw [hS]
    exact ((hSmulH _ D0 hD0H).add (hSmulH _ D1 hD1H)).add (hSmulH _ Ce hCeH)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hSumH, fun y => ?_⟩
  let d0 : ℝ := (star y ⬝ᵥ (D0 *ᵥ y)).re
  let d1 : ℝ := (star y ⬝ᵥ (D1 *ᵥ y)).re
  let c0 : ℝ := (star y ⬝ᵥ (Ce *ᵥ y)).re
  have hd0Eq : star y ⬝ᵥ (D0 *ᵥ y) = (d0 : ℂ) := Complex.ext rfl (by simp [herm_quad_im_zero D0 hD0H y])
  have hd1Eq : star y ⬝ᵥ (D1 *ᵥ y) = (d1 : ℂ) := Complex.ext rfl (by simp [herm_quad_im_zero D1 hD1H y])
  have hc0Eq : star y ⬝ᵥ (Ce *ᵥ y) = (c0 : ℂ) := Complex.ext rfl (by simp [herm_quad_im_zero Ce hCeH y])
  have hQuadAB : ∀ a b : ℝ,
      0 ≤ a * a * d0 + 2 * a * b * c0 + b * b * (Complex.normSq (H (e 0) (e 1)) * d1) := by
    intro a b
    have hP := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPen a b)).2 y)).1
    have hPenEq : shiftedEdgePencil ctx H (e 0) (e 1) η a b =
        ((a * a : ℝ) : ℂ) • D0 + ((2 * a * b : ℝ) : ℂ) • Ce +
          ((b * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) • D1 := rfl
    rw [hPenEq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hd0Eq, hd1Eq, hc0Eq] at hP
    have hRe : (((a * a : ℝ) : ℂ) * (d0 : ℂ) + ((2 * a * b : ℝ) : ℂ) * (c0 : ℂ) +
        ((b * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) * (d1 : ℂ)).re =
        a * a * d0 + 2 * a * b * c0 + b * b * (Complex.normSq (H (e 0) (e 1)) * d1) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hd0NN : 0 ≤ d0 := by simpa using hQuadAB 1 0
  have hd1NN : 0 ≤ d1 := by
    have h := hQuadAB 0 1
    simp only [zero_mul, mul_zero, zero_add, one_mul] at h
    exact nonneg_of_mul_nonneg_right h hNormPos
  have hDisc : c0 * c0 ≤ d0 * (Complex.normSq (H (e 0) (e 1)) * d1) :=
    real_quad_discriminant_of_nonneg d0 (Complex.normSq (H (e 0) (e 1)) * d1) c0 hQuadAB
  have hr0NN : 0 ≤ (ρ₂ 0 0).re := (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  have hr1NN : 0 ≤ (ρ₂ 1 1).re := (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  have hDetρ : Complex.normSq (ρ₂ 1 0) ≤ (ρ₂ 0 0).re * (ρ₂ 1 1).re :=
    mat_posSemidef_two_det_nonneg ρ₂ hρ
  have hReLeNorm : ((H (e 0) (e 1) * ρ₂ 1 0).re) ^ 2 ≤
      Complex.normSq (H (e 0) (e 1)) * Complex.normSq (ρ₂ 1 0) := by
    rw [← Complex.normSq_mul]
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg (H (e 0) (e 1) * ρ₂ 1 0).im]
  let A_val : ℝ := (ρ₂ 0 0).re * d0
  let B_val : ℝ := (ρ₂ 1 1).re * d1
  let K_val : ℝ := 2 * (H (e 0) (e 1) * ρ₂ 1 0).re / Complex.normSq (H (e 0) (e 1)) * c0
  have hA_nn : 0 ≤ A_val := mul_nonneg hr0NN hd0NN
  have hB_nn : 0 ≤ B_val := mul_nonneg hr1NN hd1NN
  have hKsq : K_val ^ 2 ≤ 4 * A_val * B_val := by
    have hNne : Complex.normSq (H (e 0) (e 1)) ≠ 0 := hNormPos.ne'
    have hStep1 :
        K_val ^ 2 =
          4 * (((H (e 0) (e 1) * ρ₂ 1 0).re) ^ 2 / Complex.normSq (H (e 0) (e 1))) *
            (c0 * c0 / Complex.normSq (H (e 0) (e 1))) := by
      dsimp only [K_val]
      field_simp [hNne]
      ring
    have hStep2 : ((H (e 0) (e 1) * ρ₂ 1 0).re) ^ 2 / Complex.normSq (H (e 0) (e 1)) ≤
        (ρ₂ 0 0).re * (ρ₂ 1 1).re := by
      rw [div_le_iff₀ hNormPos]
      calc
        ((H (e 0) (e 1) * ρ₂ 1 0).re) ^ 2
            ≤ Complex.normSq (H (e 0) (e 1)) * Complex.normSq (ρ₂ 1 0) := hReLeNorm
        _ ≤ Complex.normSq (H (e 0) (e 1)) * ((ρ₂ 0 0).re * (ρ₂ 1 1).re) :=
            mul_le_mul_of_nonneg_left hDetρ hNormPos.le
        _ = (ρ₂ 0 0).re * (ρ₂ 1 1).re * Complex.normSq (H (e 0) (e 1)) := by ring
    have hStep3 : c0 * c0 / Complex.normSq (H (e 0) (e 1)) ≤ d0 * d1 := by
      rw [div_le_iff₀ hNormPos]
      linarith
    have hStep4 :
        (((H (e 0) (e 1) * ρ₂ 1 0).re) ^ 2 / Complex.normSq (H (e 0) (e 1))) *
            (c0 * c0 / Complex.normSq (H (e 0) (e 1))) ≤
          ((ρ₂ 0 0).re * (ρ₂ 1 1).re) * (d0 * d1) :=
      mul_le_mul hStep2 hStep3
        (div_nonneg (mul_self_nonneg c0) hNormPos.le) (mul_nonneg hr0NN hr1NN)
    rw [hStep1]
    dsimp only [A_val, B_val]
    linarith
  have hMainReal : 0 ≤ A_val + B_val + K_val := by
    have hSq : K_val ^ 2 ≤ (A_val + B_val) ^ 2 := by nlinarith [sq_nonneg (A_val - B_val)]
    nlinarith [abs_le_of_sq_le_sq' (by nlinarith) (add_nonneg hA_nn hB_nn)]
  have hEval :
      star y ⬝ᵥ
        ((((ρ₂ 0 0).re : ℂ) • D0 + ((ρ₂ 1 1).re : ℂ) • D1 +
          (((2 * (H (e 0) (e 1) * ρ₂ 1 0).re / Complex.normSq (H (e 0) (e 1)) : ℝ)) : ℂ) • Ce) *ᵥ y) =
        ((A_val + B_val + K_val : ℝ) : ℂ) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hd0Eq, hd1Eq, hc0Eq]
    dsimp only [A_val, B_val, K_val]
    push_cast
    ring
  rw [hEval]
  exact Complex.nonneg_iff.mpr ⟨by simpa using hMainReal, by simp⟩

/-- **Shifted Component-Pinching Margin Theorem (Arbitrary Finite Nonempty `B`):**
If every isolated singleton satisfies `D_i + η I ⪰ 0` and every phase edge `e` satisfies
`shiftedEdgePencil ctx H (e 0) (e 1) η a b ⪰ 0` (`∀ a b : ℝ`), then for EVERY normalized
PSD mediator density `ρ`, `terminalPT ctx ρ.matrix + η I ⪰ 0`. -/
theorem strictB2_matching_shifted_margin_of_homogeneous_pencils (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (η : ℝ)
    (hSing : ∀ i : Bus B, (∀ j, H i j = 0) →
      (terminalPT ctx (Matrix.single i i 1) + (η : ℂ) • (1 : Matter)).PosSemidef)
    (hEdge : ∀ (e : Qubit ↪ Bus B), H (e 0) (e 1) ≠ 0 →
      ∀ a b : ℝ, (shiftedEdgePencil ctx H (e 0) (e 1) η a b).PosSemidef)
    (ρ : Density (Bus B)) :
    (terminalPT ctx ρ.matrix + (η : ℂ) • (1 : Matter)).PosSemidef := by
  have hTrSum : (∑ c : GraphComp H hH, (componentBlock (compOf H hH) c ρ.matrix).trace) = 1 := by
    calc
      (∑ c : GraphComp H hH, (componentBlock (compOf H hH) c ρ.matrix).trace)
          = ∑ c : GraphComp H hH, ∑ i : Bus B,
              if compOf H hH i = c then ρ.matrix i i else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Matrix.trace, Matrix.diag_apply, componentBlock_apply, and_self]
      _ = ∑ i : Bus B, ∑ c : GraphComp H hH,
              if compOf H hH i = c then ρ.matrix i i else 0 := Finset.sum_comm
      _ = ∑ i : Bus B, ρ.matrix i i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (compOf H hH i)]
            · simp
            · intro c _ hc; simp [Ne.symm hc]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
      _ = ρ.matrix.trace := rfl
      _ = 1 := ρ.trace_one
  have hSplit :
      terminalPT ctx ρ.matrix + (η : ℂ) • (1 : Matter) =
        ∑ c : GraphComp H hH,
          (terminalPT ctx (componentBlock (compOf H hH) c ρ.matrix) +
            ((η : ℂ) * (componentBlock (compOf H hH) c ρ.matrix).trace) • (1 : Matter)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hTrSum, mul_one]
    congr 1
    rw [terminalPT, strictB2_componentPinch_eq ctx H hH hKer ctx.T ctx.hT_mem ρ.matrix,
      partialTranspose_finset_sum]
    rfl
  rw [hSplit]
  refine posSemidef_finset_sum Finset.univ _ fun c _ => ?_
  rcases matching_component_singleton_or_pair hH hDiag hSmall c with
    ⟨i, hSet, hIso⟩ | ⟨u, v, huv, hHuv, hSet⟩
  · rw [componentBlock_singleton hH c i hSet ρ.matrix, terminalPT_smul]
    have hTrS : (ρ.matrix i i • (Matrix.single i i (1 : ℂ) : CMatrix (Bus B) (Bus B))).trace =
        ρ.matrix i i := by
      simp [Matrix.trace_single_eq_same]
    rw [hTrS, mul_comm (η : ℂ), mul_smul, ← smul_add]
    exact (hSing i hIso).smul (show (0 : ℂ) ≤ ρ.matrix i i from ρ.positive.diag_nonneg)
  · rw [componentBlock_pair hH c u v huv hSet ρ.matrix]
    let e : Qubit ↪ Bus B :=
      ⟨fun q => if q = 0 then u else v, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    let ρ₂ : QMat := fun a b => ρ.matrix (e a) (e b)
    have hTrE : (embedMatrix e ρ₂).trace = ρ₂.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have hOut : ∀ k : Bus B, k ∉ Finset.image e Finset.univ → embedMatrix e ρ₂ k k = 0 := by
        intro k hk
        have hk' : k ∉ Set.range e := fun ⟨q, hq⟩ => hk (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
        exact embedMatrix_off_range e ρ₂ k k (Or.inl hk')
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
        (fun k _ hk => hOut k hk), Finset.sum_image (fun a _ b _ h => e.injective h)]
      refine Finset.sum_congr rfl fun q _ => by rw [embedMatrix_image]
    change (terminalPT ctx (embedMatrix e ρ₂) + ((η : ℂ) * (embedMatrix e ρ₂).trace) • (1 : Matter)).PosSemidef
    rw [hTrE]
    exact shifted_edge_posSemidef_of_homogeneous_pencil ctx H hH hDiag hNe hKer e
      (by simpa [e] using hHuv) η (hEdge e (by simpa [e] using hHuv)) ρ₂
      (principal_submatrix_posSemidef e ρ.matrix ρ.positive)

/-- **Literal `η = 11/1000` Shifted Homogeneous-Pencil Return (`¬ GIE+`):**
Converts shifted `η = 11/1000` component-pinching positivity directly into the literal headline
verdict `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` via
`two_qubit_partialTranspose_neg_part_le_of_quadForm_bound` (`IGGIMarginPencil.lean:422`). -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_shifted_margin_pencils
    (m : Model) (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (ρ : Density (Bus B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hSing : ∀ i : Bus B, (∀ j, h.H i j = 0) →
      (terminalPT ctx (Matrix.single i i 1) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hEdge : ∀ (e : Qubit ↪ Bus B), h.H (e 0) (e 1) ≠ 0 →
      ∀ a b : ℝ, (shiftedEdgePencil ctx h.H (e 0) (e 1) (11 / 1000 : ℝ) a b).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hShiftPos :=
    strictB2_matching_shifted_margin_of_homogeneous_pencils ctx h.H h.hermitian h.diagonal_zero
      h.nonzero h.kernel h.small (11 / 1000 : ℝ) hSing hEdge ρ
  have hRoutPos : (terminalMatter ctx ρ.matrix).PosSemidef := by
    have h1 := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.positive
    rwa [hOut] at h1
  have hQuadBound : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      -(11 / 1000 : ℝ) ≤
        (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re := by
    intro v hvUnit
    have hPos := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hShiftPos).2 v)).1
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hPos
    have hDot : star v ⬝ᵥ v = 1 := by simpa [dotProduct] using hvUnit
    rw [hDot, mul_one, Complex.add_re, Complex.ofReal_re] at hPos
    change 0 ≤ (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re +
      (11 / 1000 : ℝ) at hPos
    linarith
  obtain ⟨E, hEPos, hAEPos, hTrE⟩ :=
    HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil.two_qubit_partialTranspose_neg_part_le_of_quadForm_bound
      (terminalMatter ctx ρ.matrix) hRoutPos (11 / 1000 : ℝ) (by norm_num) hQuadBound
  apply not_gie_of_posSemidef_add_margin m E hEPos
  · rwa [hOut]
  · exact hTrE

/-! ## Section 2: Unconditional All-`|B|` Type II Bounded Local Reducing Space Theorem -/

/-- Identity (`I`) Pauli coefficient of `P_g(O) = gᴴ (O ⊗ 1) g`. -/
def localAHeisenbergAPart (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  fun i j => ((2 : ℂ)⁻¹) *
    ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, i) (0, j) +
     (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, i) (1, j))

/-- `(0, 1)` off-diagonal block of `P_g(O) = gᴴ (O ⊗ 1) g`. -/
def localAHeisenbergN01 (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  fun i j => (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, i) (1, j)

/-- `(1, 0)` off-diagonal block of `P_g(O) = gᴴ (O ⊗ 1) g`. -/
def localAHeisenbergN10 (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  fun i j => (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, i) (0, j)

/-- `X` Pauli coefficient of `P_g(O) = gᴴ (O ⊗ 1) g`. -/
def localAHeisenbergXPart (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  fun i j => ((2 : ℂ)⁻¹) * (localAHeisenbergN01 g O i j + localAHeisenbergN10 g O i j)

/-- `Y` Pauli coefficient of `P_g(O) = gᴴ (O ⊗ 1) g`. -/
def localAHeisenbergYPart (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  fun i j => (Complex.I / 2) * (localAHeisenbergN01 g O i j - localAHeisenbergN10 g O i j)

omit [Nonempty B] in
/-- Exact Pauli reconstruction:
`gᴴ (O ⊗ 1) g = 1 ⊗ A_g(O) + X ⊗ X_g(O) + Y ⊗ Y_g(O) + Z ⊗ Z_g(O)`. -/
theorem localAHeisenberg_pauli_decomp (g : SiteGate B) (O : QMat) :
    gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g =
      (1 : QMat) ⊗ₖ localAHeisenbergAPart g O +
      pauliX ⊗ₖ localAHeisenbergXPart g O +
      pauliY ⊗ₖ localAHeisenbergYPart g O +
      pauliZ ⊗ₖ localAHeisenbergZPart g O := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, localAHeisenbergAPart,
    localAHeisenbergXPart, localAHeisenbergYPart, localAHeisenbergZPart,
    localAHeisenbergN01, localAHeisenbergN10, pauliX, pauliY, pauliZ]
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, zero_ne_one, one_ne_zero] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- The component coordinate subspace `ran(P_C) ≤ (Bus B → ℂ)`. -/
def typeIICompRange (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) : Submodule ℂ (Bus B → ℂ) :=
  Submodule.span ℂ {v : Bus B → ℂ | ∃ i ∈ compSet H hH c, v = Pi.single i (1 : ℂ)}

/-- The off-phase `Z`-packet image subspace `U_C := span_O Z_g(O) ran(P_C)`. -/
def typeIIOffPhaseImage (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (g : SiteGate B) (c : GraphComp H hH) : Submodule ℂ (Bus B → ℂ) :=
  Submodule.span ℂ {w : Bus B → ℂ | ∃ (O : QMat) (v : Bus B → ℂ),
    v ∈ typeIICompRange H hH c ∧ w = localAHeisenbergZPart g O *ᵥ v}

/-- The bounded local reducing space `W_C := ran(P_C) ⊔ U_C`. -/
def typeIIReducingSpace (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (g : SiteGate B) (c : GraphComp H hH) : Submodule ℂ (Bus B → ℂ) :=
  typeIICompRange H hH c ⊔ typeIIOffPhaseImage H hH g c

omit [Nonempty B] in
private theorem mem_typeIICompRange_iff (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) (v : Bus B → ℂ) :
    v ∈ typeIICompRange H hH c ↔ ∀ k : Bus B, k ∉ compSet H hH c → v k = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun x _ => ∀ k, k ∉ compSet H hH c → x k = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩ k hk
      exact Pi.single_eq_of_ne (fun h => hk (by rwa [h])) _
    · intro k _; rfl
    · intro x y _ _ hx hy k hk; simp [hx k hk, hy k hk]
    · intro a x _ hx k hk; simp [hx k hk]
  · intro hv
    have hEq : v = ∑ i ∈ compSet H hH c, v i • (Pi.single i (1 : ℂ) : Bus B → ℂ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ compSet H hH c
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro hm; exact (hm hk).elim
      · rw [hv k hk]
        exact (Finset.sum_eq_zero fun i hi => by
          have hki : k ≠ i := fun h => hk (h ▸ hi)
          simp [Pi.single_eq_of_ne hki]).symm
    rw [hEq]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, hi, rfl⟩

omit [Nonempty B] in
private theorem matching_block_diag_preserves_compRange
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (M : CMatrix (Bus B) (Bus B))
    (hBlock : ∀ r s : Bus B, r ≠ s → H r s = 0 → M r s = 0)
    (c : GraphComp H hH) (v : Bus B → ℂ) (hv : v ∈ typeIICompRange H hH c) :
    M *ᵥ v ∈ typeIICompRange H hH c := by
  rw [mem_typeIICompRange_iff] at hv ⊢
  intro k hk
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ compSet H hH c
  · have hkj : k ≠ j := fun eq => hk (eq ▸ hj)
    have hOff : H k j = 0 := (cut_of_component hH c k j).resolve_left (by simp [hk, hj])
    rw [hBlock k j hkj hOff, zero_mul]
  · rw [hv j hj, mul_zero]

private theorem visible_pauli_parts_block_diag (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat) :
    (∀ r s : Bus B, r ≠ s → h.H r s = 0 → localAHeisenbergAPart g O r s = 0) ∧
    (∀ r s : Bus B, r ≠ s → h.H r s = 0 → localAHeisenbergN01 g O r s = 0) ∧
    (∀ r s : Bus B, r ≠ s → h.H r s = 0 → localAHeisenbergN10 g O r s = 0) := by
  obtain ⟨_, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg O
  refine ⟨?_, ?_, ?_⟩
  · intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h00 := congrFun (congrFun hz 0) 0
    have h11 := congrFun (congrFun hz 1) 1
    simp only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h11
    change ((2 : ℂ)⁻¹) * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, r) (0, s) +
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, r) (1, s)) = 0
    rw [h00, h11]; ring
  · intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h01 := congrFun (congrFun hz 0) 1
    simpa only [localAHeisenbergN01, hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul,
      pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero] using h01
  · intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h10 := congrFun (congrFun hz 1) 0
    simpa only [localAHeisenbergN10, hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul,
      pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero] using h10

/-- **Type II Law 1 (`U_C ⊥ U_D` for `C ≠ D`):**
For any admitted Alice gate `g` and distinct matching components `c ≠ d`, the off-phase
`Z`-packet images `U_c` and `U_d` are mutually orthogonal in `ℂ^{Bus B}`! -/
theorem typeII_U_orthogonal_of_ne (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    {c d : GraphComp h.H h.hermitian} (hcd : c ≠ d)
    {u w : Bus B → ℂ}
    (hu : u ∈ typeIIOffPhaseImage h.H h.hermitian g c)
    (hw : w ∈ typeIIOffPhaseImage h.H h.hermitian g d) :
    (∑ k : Bus B, star (u k) * w k) = 0 := by
  have hGen : ∀ (O₁ O₂ : QMat) (v₁ v₂ : Bus B → ℂ),
      v₁ ∈ typeIICompRange h.H h.hermitian c →
      v₂ ∈ typeIICompRange h.H h.hermitian d →
      (∑ k : Bus B, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) *
        (localAHeisenbergZPart g O₂ *ᵥ v₂) k) = 0 := by
    intro O₁ O₂ v₁ v₂ hv₁ hv₂
    rw [mem_typeIICompRange_iff] at hv₁ hv₂
    have hExp :
        (∑ k : Bus B, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) *
          (localAHeisenbergZPart g O₂ *ᵥ v₂) k) =
        ∑ i : Bus B, ∑ j : Bus B, star (v₁ i) * v₂ j *
          (∑ k : Bus B, star (localAHeisenbergZPart g O₁ k i) * localAHeisenbergZPart g O₂ k j) := by
      have hLHS1 :
          (∑ k : Bus B, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) *
            (localAHeisenbergZPart g O₂ *ᵥ v₂) k) =
          ∑ k : Bus B, ∑ i : Bus B, ∑ j : Bus B,
            star (localAHeisenbergZPart g O₁ k i) * star (v₁ i) *
              (localAHeisenbergZPart g O₂ k j * v₂ j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hLHS1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hExp]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ compSet h.H h.hermitian c
    · by_cases hj : j ∈ compSet h.H h.hermitian d
      · have hij : i ≠ j := by
          intro eq; subst eq
          have h1 : compOf h.H h.hermitian i = c := (Finset.mem_filter.mp hi).2
          have h2 : compOf h.H h.hermitian i = d := (Finset.mem_filter.mp hj).2
          exact hcd (h1.symm.trans h2)
        have hNotIn : j ∉ compSet h.H h.hermitian c := by
          intro hjc
          have h1 : compOf h.H h.hermitian j = c := (Finset.mem_filter.mp hjc).2
          have h2 : compOf h.H h.hermitian j = d := (Finset.mem_filter.mp hj).2
          exact hcd (h1.symm.trans h2)
        have hOff : h.H i j = 0 := (cut_of_component h.hermitian c i j).resolve_left (by simp [hi, hNotIn])
        rw [eq_tilted_localA_Z_part_cols_orthogonal ctx h g hg O₁ O₂ i j hij hOff, mul_zero]
      · rw [hv₂ j hj, mul_zero, zero_mul]
    · rw [hv₁ i hi, star_zero, zero_mul, zero_mul]
  refine Submodule.span_induction
    (p := fun x _ => ∀ y ∈ typeIIOffPhaseImage h.H h.hermitian g d, (∑ k, star (x k) * y k) = 0)
    ?_ ?_ ?_ ?_ hu w hw
  · rintro _ ⟨O₁, v₁, hv₁, rfl⟩ y hy
    refine Submodule.span_induction
      (p := fun z _ => (∑ k, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) * z k) = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨O₂, v₂, hv₂, rfl⟩
      exact hGen O₁ O₂ v₁ v₂ hv₁ hv₂
    · simp
    · intro a b _ _ ha hb
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
    · intro r a _ ha
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ k, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) * (r * a k)
            = r * ∑ k, star ((localAHeisenbergZPart g O₁ *ᵥ v₁) k) * a k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [ha, mul_zero]
  · intro y _; simp
  · intro a b _ _ ha hb y hy
    simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, ha y hy, hb y hy, add_zero]
  · intro r a _ ha y hy
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    calc
      ∑ k, star r * star (a k) * y k
          = star r * ∑ k, star (a k) * y k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [ha y hy, mul_zero]

/-- **Type II Law 2 (`Z_g(O) U_C ⊆ ran(P_C)`):**
Because `Z_g(O) * Z_g(O')` is matching-block diagonal, `Z_g(O)` maps `U_C` back into `ran(P_C)`. -/
theorem typeII_Z_maps_U_to_ranP (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) (O : QMat)
    {u : Bus B → ℂ} (hu : u ∈ typeIIOffPhaseImage h.H h.hermitian g c) :
    localAHeisenbergZPart g O *ᵥ u ∈ typeIICompRange h.H h.hermitian c := by
  refine Submodule.span_induction
    (p := fun x _ => localAHeisenbergZPart g O *ᵥ x ∈ typeIICompRange h.H h.hermitian c)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨O', v, hv, rfl⟩
    rw [Matrix.mulVec_mulVec]
    exact matching_block_diag_preserves_compRange h.H h.hermitian
      (localAHeisenbergZPart g O * localAHeisenbergZPart g O')
      (fun r s hrs hOff => eq_tilted_localA_Z_part_mul_block_diagonal ctx h g hg O O' r s hrs hOff)
      c v hv
  · simp [Matrix.mulVec_zero]
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ r hx

omit [Nonempty B] in
private theorem localAHeisenberg_block_mul_identities (g : SiteGate B) (hgU : gᴴ * g = 1)
    (O O' : QMat) :
    localAHeisenbergAPart g O * localAHeisenbergZPart g O' +
      localAHeisenbergZPart g O * localAHeisenbergAPart g O' +
      ((2 : ℂ)⁻¹) • (localAHeisenbergN01 g O * localAHeisenbergN10 g O' -
        localAHeisenbergN10 g O * localAHeisenbergN01 g O') =
      localAHeisenbergZPart g (O * O') ∧
    localAHeisenbergN01 g O * localAHeisenbergZPart g O' =
      localAHeisenbergAPart g O * localAHeisenbergN01 g O' +
      localAHeisenbergZPart g O * localAHeisenbergN01 g O' +
      localAHeisenbergN01 g O * localAHeisenbergAPart g O' -
      localAHeisenbergN01 g (O * O') ∧
    localAHeisenbergN10 g O * localAHeisenbergZPart g O' =
      localAHeisenbergN10 g (O * O') -
      localAHeisenbergN10 g O * localAHeisenbergAPart g O' -
      localAHeisenbergAPart g O * localAHeisenbergN10 g O' +
      localAHeisenbergZPart g O * localAHeisenbergN10 g O' := by
  let P (Q : QMat) : SiteGate B := gᴴ * (Q ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hP_mul : P O * P O' = P (O * O') := by
    calc
      P O * P O' = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((g * gᴴ) * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * g := by
        simp only [P, Matrix.mul_assoc]
      _ = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by rw [hgR, Matrix.one_mul]
      _ = P (O * O') := by simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hEntry (a b : Qubit) (i j : Bus B) :
      P (O * O') (a, i) (b, j) =
        ∑ k : Bus B, (P O (a, i) (0, k) * P O' (0, k) (b, j) +
          P O (a, i) (1, k) * P O' (1, k) (b, j)) := by
    rw [← hP_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  have hA_def (Q : QMat) (i j : Bus B) :
      localAHeisenbergAPart g Q i j = ((2 : ℂ)⁻¹) * (P Q (0, i) (0, j) + P Q (1, i) (1, j)) := rfl
  have hZ_def (Q : QMat) (i j : Bus B) :
      localAHeisenbergZPart g Q i j = ((2 : ℂ)⁻¹) * (P Q (0, i) (0, j) - P Q (1, i) (1, j)) := rfl
  have h01_def (Q : QMat) (i j : Bus B) :
      localAHeisenbergN01 g Q i j = P Q (0, i) (1, j) := rfl
  have h10_def (Q : QMat) (i j : Bus B) :
      localAHeisenbergN10 g Q i j = P Q (1, i) (0, j) := rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hA_def, hZ_def, h01_def, h10_def]
    rw [hEntry 0 0 i j, hEntry 1 1 i j, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hA_def, hZ_def, h01_def]
    rw [hEntry 0 1 i j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hA_def, hZ_def, h10_def]
    rw [hEntry 1 0 i j, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- **Type II Law 3 (All Four Pauli Coefficients Reduce `W_C = ran(P_C) ⊔ U_C`):**
For every admitted Alice gate `g`, every matching component `c`, and every `O : QMat`, ALL FOUR
Pauli coefficients `A_g(O), X_g(O), Y_g(O), Z_g(O)` (and `N01_g(O), N10_g(O)`) leave
`W_C = typeIIReducingSpace h.H h.hermitian g c` invariant! -/
theorem typeII_W_invariant_all_pauli_coeffs (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) (O : QMat)
    {w : Bus B → ℂ} (hw : w ∈ typeIIReducingSpace h.H h.hermitian g c) :
    localAHeisenbergAPart g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c ∧
    localAHeisenbergN01 g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c ∧
    localAHeisenbergN10 g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c ∧
    localAHeisenbergXPart g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c ∧
    localAHeisenbergYPart g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c ∧
    localAHeisenbergZPart g O *ᵥ w ∈ typeIIReducingSpace h.H h.hermitian g c := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  let ranP := typeIICompRange h.H h.hermitian c
  let U := typeIIOffPhaseImage h.H h.hermitian g c
  let W := typeIIReducingSpace h.H h.hermitian g c
  have hVisO := visible_pauli_parts_block_diag ctx h g hg O
  -- Helper: prove any matrix `M` preserves `W` by proving it maps `ranP` into `W` and generators of `U` into `W`
  have hStep (M : CMatrix (Bus B) (Bus B))
      (hP : ∀ v ∈ ranP, M *ᵥ v ∈ W)
      (hU : ∀ (O' : QMat) (v : Bus B → ℂ), v ∈ ranP → M *ᵥ (localAHeisenbergZPart g O' *ᵥ v) ∈ W) :
      M *ᵥ w ∈ W := by
    rcases Submodule.mem_sup.mp hw with ⟨p, hp, u, hu, rfl⟩
    rw [Matrix.mulVec_add]
    refine Submodule.add_mem _ (hP p hp) ?_
    refine Submodule.span_induction (p := fun x _ => M *ᵥ x ∈ W) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨O', v, hv, rfl⟩; exact hU O' v hv
    · simp [Matrix.mulVec_zero]
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hx
  have hA : localAHeisenbergAPart g O *ᵥ w ∈ W := by
    refine hStep (localAHeisenbergAPart g O)
      (fun v hv => Submodule.mem_sup_left
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.1 c v hv))
      (fun O' v hv => ?_)
    have hVisO' := visible_pauli_parts_block_diag ctx h g hg O'
    have hId := (localAHeisenberg_block_mul_identities g hgU O O').1
    have hEq : localAHeisenbergAPart g O * localAHeisenbergZPart g O' =
        localAHeisenbergZPart g (O * O') -
        localAHeisenbergZPart g O * localAHeisenbergAPart g O' -
        ((2 : ℂ)⁻¹) • (localAHeisenbergN01 g O * localAHeisenbergN10 g O' -
          localAHeisenbergN10 g O * localAHeisenbergN01 g O') := by
      ext r s
      have h1 := congrFun (congrFun hId r) s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination h1
    rw [Matrix.mulVec_mulVec, hEq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : localAHeisenbergZPart g (O * O') *ᵥ v ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨O * O', v, hv, rfl⟩)
    have h2 : localAHeisenbergZPart g O *ᵥ (localAHeisenbergAPart g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨O, localAHeisenbergAPart g O' *ᵥ v,
        matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.1 c v hv, rfl⟩)
    have h3 : localAHeisenbergN01 g O *ᵥ (localAHeisenbergN10 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.1 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.2 c v hv))
    have h4 : localAHeisenbergN10 g O *ᵥ (localAHeisenbergN01 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.2 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.1 c v hv))
    exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ h3 h4))
  have hN01 : localAHeisenbergN01 g O *ᵥ w ∈ W := by
    refine hStep (localAHeisenbergN01 g O)
      (fun v hv => Submodule.mem_sup_left
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.1 c v hv))
      (fun O' v hv => ?_)
    have hVisO' := visible_pauli_parts_block_diag ctx h g hg O'
    have hVisOO' := visible_pauli_parts_block_diag ctx h g hg (O * O')
    have hId := (localAHeisenberg_block_mul_identities g hgU O O').2.1
    rw [Matrix.mulVec_mulVec, hId, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : localAHeisenbergAPart g O *ᵥ (localAHeisenbergN01 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.1 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.1 c v hv))
    have h2 : localAHeisenbergZPart g O *ᵥ (localAHeisenbergN01 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨O, localAHeisenbergN01 g O' *ᵥ v,
        matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.1 c v hv, rfl⟩)
    have h3 : localAHeisenbergN01 g O *ᵥ (localAHeisenbergAPart g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.1 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.1 c v hv))
    have h4 : localAHeisenbergN01 g (O * O') *ᵥ v ∈ W :=
      Submodule.mem_sup_left
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisOO'.2.1 c v hv)
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4
  have hN10 : localAHeisenbergN10 g O *ᵥ w ∈ W := by
    refine hStep (localAHeisenbergN10 g O)
      (fun v hv => Submodule.mem_sup_left
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.2 c v hv))
      (fun O' v hv => ?_)
    have hVisO' := visible_pauli_parts_block_diag ctx h g hg O'
    have hVisOO' := visible_pauli_parts_block_diag ctx h g hg (O * O')
    have hId := (localAHeisenberg_block_mul_identities g hgU O O').2.2
    rw [Matrix.mulVec_mulVec, hId, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : localAHeisenbergN10 g (O * O') *ᵥ v ∈ W :=
      Submodule.mem_sup_left
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisOO'.2.2 c v hv)
    have h2 : localAHeisenbergN10 g O *ᵥ (localAHeisenbergAPart g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.2.2 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.1 c v hv))
    have h3 : localAHeisenbergAPart g O *ᵥ (localAHeisenbergN10 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_left (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO.1 c _
        (matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.2 c v hv))
    have h4 : localAHeisenbergZPart g O *ᵥ (localAHeisenbergN10 g O' *ᵥ v) ∈ W :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨O, localAHeisenbergN10 g O' *ᵥ v,
        matching_block_diag_preserves_compRange h.H h.hermitian _ hVisO'.2.2 c v hv, rfl⟩)
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3) h4
  have hX : localAHeisenbergXPart g O *ᵥ w ∈ W := by
    have hEq : localAHeisenbergXPart g O =
        ((2 : ℂ)⁻¹) • (localAHeisenbergN01 g O + localAHeisenbergN10 g O) := by
      ext i j; simp [localAHeisenbergXPart]
    rw [hEq, Matrix.smul_mulVec, Matrix.add_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hN01 hN10)
  have hY : localAHeisenbergYPart g O *ᵥ w ∈ W := by
    have hEq : localAHeisenbergYPart g O =
        (Complex.I / 2) • (localAHeisenbergN01 g O - localAHeisenbergN10 g O) := by
      ext i j; simp [localAHeisenbergYPart]
    rw [hEq, Matrix.smul_mulVec, Matrix.sub_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hN01 hN10)
  have hZ : localAHeisenbergZPart g O *ᵥ w ∈ W := by
    rcases Submodule.mem_sup.mp hw with ⟨p, hp, u, hu, rfl⟩
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span ⟨O, p, hp, rfl⟩))
      (Submodule.mem_sup_left (typeII_Z_maps_U_to_ranP ctx h g hg c O hu))
  exact ⟨hA, hN01, hN10, hX, hY, hZ⟩

/-- **Type II Law 4 (`finrank W_C ≤ 4 * |C| ≤ 8` Uniformly Across Arbitrary `B`):**
Because `Z_g(1) = 0`, `U_C` is spanned by the images of `{E_{01}, E_{10}, Z}` on `ran(P_C)`,
so `dim(ran(P_C) ⊔ U_C) ≤ |C| + 3|C| = 4|C| ≤ 8`. -/
theorem typeII_W_finrank_le (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) :
    Module.finrank ℂ (typeIIReducingSpace h.H h.hermitian g c) ≤
      4 * (compSet h.H h.hermitian c).card ∧
    Module.finrank ℂ (typeIIReducingSpace h.H h.hermitian g c) ≤ 8 := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hZ_one : localAHeisenbergZPart g (1 : QMat) = 0 := by
    ext i j
    have hK : (1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = (1 : SiteGate B) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
    simp only [localAHeisenbergZPart, hK, Matrix.mul_one, hgU, Matrix.one_apply, Prod.mk.injEq,
      true_and, Matrix.zero_apply]
    ring
  have hZ_add (O₁ O₂ : QMat) :
      localAHeisenbergZPart g (O₁ + O₂) = localAHeisenbergZPart g O₁ + localAHeisenbergZPart g O₂ := by
    ext i j
    simp only [localAHeisenbergZPart, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_apply]
    ring
  have hZ_smul (a : ℂ) (O : QMat) :
      localAHeisenbergZPart g (a • O) = a • localAHeisenbergZPart g O := by
    ext i j
    simp only [localAHeisenbergZPart, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    ring
  let E01 : QMat := Matrix.single 0 1 1
  let E10 : QMat := Matrix.single 1 0 1
  have hO_decomp (O : QMat) :
      O = ((2 : ℂ)⁻¹ * (O 0 0 + O 1 1)) • (1 : QMat) +
          ((2 : ℂ)⁻¹ * (O 0 0 - O 1 1)) • pauliZ +
          (O 0 1) • E01 + (O 1 0) • E10 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [E01, E10, pauliZ] <;> ring
  let S := compSet h.H h.hermitian c
  let genF : Fin 4 × {i : Bus B // i ∈ S} → (Bus B → ℂ) := fun ⟨k, i⟩ =>
    match k with
    | 0 => Pi.single i.1 (1 : ℂ)
    | 1 => localAHeisenbergZPart g pauliZ *ᵥ Pi.single i.1 (1 : ℂ)
    | 2 => localAHeisenbergZPart g E01 *ᵥ Pi.single i.1 (1 : ℂ)
    | 3 => localAHeisenbergZPart g E10 *ᵥ Pi.single i.1 (1 : ℂ)
  have hSpan : typeIIReducingSpace h.H h.hermitian g c ≤
      Submodule.span ℂ (Set.range genF) := by
    refine sup_le ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨(0, ⟨i, hi⟩), rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨O, v, hv, rfl⟩
      have hZ_O : localAHeisenbergZPart g O =
          ((2 : ℂ)⁻¹ * (O 0 0 - O 1 1)) • localAHeisenbergZPart g pauliZ +
          (O 0 1) • localAHeisenbergZPart g E01 +
          (O 1 0) • localAHeisenbergZPart g E10 := by
        conv_lhs => rw [hO_decomp O]
        rw [hZ_add, hZ_add, hZ_add, hZ_smul, hZ_smul, hZ_smul, hZ_smul, hZ_one, smul_zero, zero_add]
      rw [hZ_O, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec]
      have hOnRan (k : Fin 4) (M : CMatrix (Bus B) (Bus B))
          (hM : ∀ (i : Bus B) (hi : i ∈ S), M *ᵥ Pi.single i (1 : ℂ) = genF (k, ⟨i, hi⟩)) :
          M *ᵥ v ∈ Submodule.span ℂ (Set.range genF) := by
        refine Submodule.span_induction (p := fun x _ => M *ᵥ x ∈ Submodule.span ℂ (Set.range genF))
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, hi, rfl⟩
          rw [hM i hi]
          exact Submodule.subset_span ⟨(k, ⟨i, hi⟩), rfl⟩
        · simp [Matrix.mulVec_zero]
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
        · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hx
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (hOnRan 1 _ fun i hi => rfl)
      · exact Submodule.smul_mem _ _ (hOnRan 2 _ fun i hi => rfl)
      · exact Submodule.smul_mem _ _ (hOnRan 3 _ fun i hi => rfl)
  have hLe1 : Module.finrank ℂ (typeIIReducingSpace h.H h.hermitian g c) ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range genF)) :=
    Submodule.finrank_mono hSpan
  have hLe2 : Module.finrank ℂ (Submodule.span ℂ (Set.range genF)) ≤
      Fintype.card (Fin 4 × {i : Bus B // i ∈ S}) :=
    finrank_range_le_card (M := Bus B → ℂ) genF
  have hCard : Fintype.card (Fin 4 × {i : Bus B // i ∈ S}) = 4 * S.card := by
    simp [Fintype.card_prod, Fintype.card_coe]
  have hFinLe : Module.finrank ℂ (typeIIReducingSpace h.H h.hermitian g c) ≤ 4 * S.card := by
    omega
  have hSmallC : S.card ≤ 2 := h.small c
  exact ⟨hFinLe, by omega⟩

/-- **Type II Law 5 (Bare Bus Projector Conjugation of `P_{W_C}`):**
For every admitted Alice gate `g` and matching component `c`, there exist Hermitian idempotent
bus matrices `P_W` (the orthogonal projector onto `W_C`) and `Q_bare` such that:
1. `P_W` is the exact orthogonal projector onto `W_C` (`P_W *ᵥ v = v ↔ v ∈ W_C`),
2. `g * ((1 : QMat) ⊗ₖ P_W) * gᴴ = (1 : QMat) ⊗ₖ Q_bare`,
3. `Q_bare` is a Hermitian idempotent bare bus projector with `Q_bare.trace = P_W.trace`. -/
theorem typeII_W_proj_conjugates_to_bare_bus_proj (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) :
    ∃ P_W Q_bare : CMatrix (Bus B) (Bus B),
      P_W.IsHermitian ∧ P_W * P_W = P_W ∧
      (∀ v : Bus B → ℂ, P_W *ᵥ v ∈ typeIIReducingSpace h.H h.hermitian g c) ∧
      (∀ v ∈ typeIIReducingSpace h.H h.hermitian g c, P_W *ᵥ v = v) ∧
      g * ((1 : QMat) ⊗ₖ P_W) * gᴴ = (1 : QMat) ⊗ₖ Q_bare ∧
      Q_bare.IsHermitian ∧ Q_bare * Q_bare = Q_bare ∧
      Q_bare.trace = P_W.trace := by
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  -- Build exact orthogonal projector `P_W` on `EuclideanSpace ℂ (Bus B)` via `Submodule.orthogonalProjection`!
  let toEuc : (Bus B → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Bus B) :=
    (EuclideanSpace.equiv (Bus B) ℂ).symm.toLinearEquiv
  let W := typeIIReducingSpace h.H h.hermitian g c
  let WE : Submodule ℂ (EuclideanSpace ℂ (Bus B)) := W.map toEuc.toLinearMap
  let projE : EuclideanSpace ℂ (Bus B) →ₗ[ℂ] EuclideanSpace ℂ (Bus B) :=
    WE.subtype.comp (Submodule.orthogonalProjection WE).toLinearMap
  let P_lin : (Bus B → ℂ) →ₗ[ℂ] (Bus B → ℂ) :=
    toEuc.symm.toLinearMap.comp (projE.comp toEuc.toLinearMap)
  let P_W : CMatrix (Bus B) (Bus B) := LinearMap.toMatrix' P_lin
  have hP_apply (v : Bus B → ℂ) : P_W *ᵥ v = P_lin v := by
    change Matrix.toLin' (LinearMap.toMatrix' P_lin) v = P_lin v
    rw [Matrix.toLin'_toMatrix']
  have hInnerEq (u v : Bus B → ℂ) :
      @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (toEuc u) (toEuc v) = ∑ k : Bus B, star (u k) * v k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, toEuc]
    refine Finset.sum_congr rfl fun k _ => ?_
    change v k * star (u k) = star (u k) * v k
    exact mul_comm _ _
  have hPW_mem (v : Bus B → ℂ) : P_W *ᵥ v ∈ W := by
    rw [hP_apply]
    have hMem : projE (toEuc v) ∈ WE := (Submodule.orthogonalProjection WE (toEuc v)).2
    rcases Submodule.mem_map.mp hMem with ⟨x, hx, hxEq⟩
    have hEq : toEuc.symm (projE (toEuc v)) = x := by
      rw [← hxEq]; exact toEuc.symm_apply_apply x
    simpa [P_lin, hEq] using hx
  have hPW_fix (v : Bus B → ℂ) (hv : v ∈ W) : P_W *ᵥ v = v := by
    rw [hP_apply]
    have hMem : toEuc v ∈ WE := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    have hFix : projE (toEuc v) = toEuc v := by
      change (Submodule.orthogonalProjection WE (toEuc v) : EuclideanSpace ℂ (Bus B)) = toEuc v
      rw [Submodule.orthogonalProjection_mem_subspace_eq_self (⟨toEuc v, hMem⟩ : WE)]
    simp [P_lin, hFix]
  have hPW_sq : P_W * P_W = P_W := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hPW_fix _ (hPW_mem _)]
  have hPW_herm : P_W.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have hSymm : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (toEuc (Pi.single i 1))
        (projE (toEuc (Pi.single j 1))) =
      @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE (toEuc (Pi.single i 1)))
        (toEuc (Pi.single j 1)) := by
      let x := toEuc (Pi.single i 1)
      let y := toEuc (Pi.single j 1)
      have hxOrth : x - projE x ∈ WEᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hyOrth : y - projE y ∈ WEᗮ := Submodule.sub_starProjection_mem_orthogonal y
      have h1 : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (x - projE x) (projE y) = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Submodule.orthogonalProjection WE y).2 hxOrth
      have h2 : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE x) (y - projE y) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.orthogonalProjection WE x).2 hyOrth
      rw [inner_sub_left] at h1
      rw [inner_sub_right] at h2
      have hEq1 : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ x (projE y) =
          @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE x) (projE y) := sub_eq_zero.mp h1
      have hEq2 : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE x) y =
          @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE x) (projE y) := sub_eq_zero.mp h2
      exact hEq1.trans hEq2.symm
    have hL : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (toEuc (Pi.single i 1))
        (projE (toEuc (Pi.single j 1))) = P_W i j := by
      have h1 : projE (toEuc (Pi.single j 1)) = toEuc (P_W *ᵥ Pi.single j 1) := by
        rw [hP_apply]; simp [P_lin]
      rw [h1, hInnerEq]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mulVec_single]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · simp
    have hR : @inner ℂ (EuclideanSpace ℂ (Bus B)) _ (projE (toEuc (Pi.single i 1)))
        (toEuc (Pi.single j 1)) = star (P_W j i) := by
      have h1 : projE (toEuc (Pi.single i 1)) = toEuc (P_W *ᵥ Pi.single i 1) := by
        rw [hP_apply]; simp [P_lin]
      rw [h1, hInnerEq]
      rw [Finset.sum_eq_single j]
      · simp [Matrix.mulVec_single]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · simp
    rw [hL, hR] at hSymm
    simpa [Matrix.conjTranspose_apply] using hSymm.symm
  -- Step 1: Every `M` with `M W ≤ W` and `Mᴴ W ≤ W` commutes with `P_W`!
  have hCommPW (M : CMatrix (Bus B) (Bus B))
      (hM : ∀ v ∈ W, M *ᵥ v ∈ W) (hM' : ∀ v ∈ W, Mᴴ *ᵥ v ∈ W) :
      P_W * M = M * P_W := by
    have hPM : P_W * M * P_W = M * P_W := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hPW_fix _ (hM _ (hPW_mem _))
    have hPM' : P_W * Mᴴ * P_W = Mᴴ * P_W := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hPW_fix _ (hM' _ (hPW_mem _))
    have hAdj := congrArg Matrix.conjTranspose hPM'
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPW_herm.eq,
      Matrix.mul_assoc] at hAdj
    rw [← Matrix.mul_assoc P_W M P_W, hPM] at hAdj
    exact hAdj.symm
  -- Step 2: `(1 : QMat) ⊗ₖ P_W` commutes with `P_g(O)` for EVERY `O : QMat`!
  have hAdjA (O : QMat) : (localAHeisenbergAPart g O)ᴴ = localAHeisenbergAPart g Oᴴ := by
    ext i j
    have hP : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ =
        gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    have h0 := congrFun (congrFun hP (0, i)) (0, j)
    have h1 := congrFun (congrFun hP (1, i)) (1, j)
    simp only [Matrix.conjTranspose_apply] at h0 h1 ⊢
    simp only [localAHeisenbergAPart, star_mul', star_add]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2, h0, h1]
  have hAdjN01 (O : QMat) : (localAHeisenbergN01 g O)ᴴ = localAHeisenbergN10 g Oᴴ := by
    ext i j
    have hP : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ =
        gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    simpa [localAHeisenbergN01, localAHeisenbergN10, Matrix.conjTranspose_apply] using
      congrFun (congrFun hP (1, i)) (0, j)
  have hAdjN10 (O : QMat) : (localAHeisenbergN10 g O)ᴴ = localAHeisenbergN01 g Oᴴ := by
    ext i j
    have hP : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ =
        gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    simpa [localAHeisenbergN01, localAHeisenbergN10, Matrix.conjTranspose_apply] using
      congrFun (congrFun hP (0, i)) (1, j)
  have hAdjX (O : QMat) : (localAHeisenbergXPart g O)ᴴ = localAHeisenbergXPart g Oᴴ := by
    have hEq (Q : QMat) : localAHeisenbergXPart g Q =
        ((2 : ℂ)⁻¹) • (localAHeisenbergN01 g Q + localAHeisenbergN10 g Q) := by
      ext i j; simp [localAHeisenbergXPart]
    rw [hEq O, hEq Oᴴ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hAdjN01, hAdjN10,
      add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hAdjY (O : QMat) : (localAHeisenbergYPart g O)ᴴ = localAHeisenbergYPart g Oᴴ := by
    have hEq (Q : QMat) : localAHeisenbergYPart g Q =
        (Complex.I / 2) • (localAHeisenbergN01 g Q - localAHeisenbergN10 g Q) := by
      ext i j; simp [localAHeisenbergYPart]
    rw [hEq O, hEq Oᴴ, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hAdjN01, hAdjN10]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, map_div₀,
      Complex.conj_I, map_ofNat]
    ring
  have hCommP (O : QMat) :
      ((1 : QMat) ⊗ₖ P_W) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) =
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * ((1 : QMat) ⊗ₖ P_W) := by
    have hCA := hCommPW (localAHeisenbergAPart g O)
      (fun v hv => (typeII_W_invariant_all_pauli_coeffs ctx h g hg c O hv).1)
      (fun v hv => by rw [hAdjA]; exact (typeII_W_invariant_all_pauli_coeffs ctx h g hg c Oᴴ hv).1)
    have hCX := hCommPW (localAHeisenbergXPart g O)
      (fun v hv => (typeII_W_invariant_all_pauli_coeffs ctx h g hg c O hv).2.2.2.1)
      (fun v hv => by rw [hAdjX]; exact (typeII_W_invariant_all_pauli_coeffs ctx h g hg c Oᴴ hv).2.2.2.1)
    have hCY := hCommPW (localAHeisenbergYPart g O)
      (fun v hv => (typeII_W_invariant_all_pauli_coeffs ctx h g hg c O hv).2.2.2.2.1)
      (fun v hv => by rw [hAdjY]; exact (typeII_W_invariant_all_pauli_coeffs ctx h g hg c Oᴴ hv).2.2.2.2.1)
    have hCZ := hCommPW (localAHeisenbergZPart g O)
      (fun v hv => (typeII_W_invariant_all_pauli_coeffs ctx h g hg c O hv).2.2.2.2.2)
      (fun v hv => by
        rw [localAHeisenbergZPart_conjTranspose]
        exact (typeII_W_invariant_all_pauli_coeffs ctx h g hg c Oᴴ hv).2.2.2.2.2)
    rw [localAHeisenberg_pauli_decomp g O]
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hCA, hCX, hCY, hCZ]
  -- Step 3: Conjugate by `g` -> `R` commutes with `O ⊗ 1` for all `O` -> `R = 1 ⊗ Q_bare`!
  let R : SiteGate B := g * ((1 : QMat) ⊗ₖ P_W) * gᴴ
  have hCommR (O : QMat) :
      R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R := by
    calc
      R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
          = g * (((1 : QMat) ⊗ₖ P_W) * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)) * gᴴ := by
            simp only [R, Matrix.mul_assoc, hgR, Matrix.mul_one]
      _ = g * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * ((1 : QMat) ⊗ₖ P_W)) * gᴴ := by
            rw [hCommP O]
      _ = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R := by
            simp only [R, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
  let Q_bare : CMatrix (Bus B) (Bus B) := fun i j => R (0, i) (0, j)
  have hR_eq : R = (1 : QMat) ⊗ₖ Q_bare := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Q_bare]
    have hE (p q : Qubit) : R (p, i) (q, j) = if p = q then R (0, i) (0, j) else 0 := by
      have hC := congrFun (congrFun (hCommR (Matrix.single 0 p 1)) (0, i)) (q, j)
      have hMulL (x y : Qubit × Bus B) (O : QMat) :
          (R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) x y = ∑ r : Qubit, R x (r, y.2) * O r y.1 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single y.2]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hMulR (x y : Qubit × Bus B) (O : QMat) :
          ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R) x y = ∑ r : Qubit, O x.1 r * R (r, x.2) y := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single x.2]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hk)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hMulL, hMulR] at hC
      simp only [Matrix.single_apply, Fin.sum_univ_two] at hC
      by_cases hpq : p = q
      · subst hpq; fin_cases p <;> simp_all
      · fin_cases p <;> fin_cases q <;> simp_all
    rw [hE a b]
    by_cases hab : a = b <;> simp [hab]
  have h1PW_H : ((1 : QMat) ⊗ₖ P_W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPW_herm.eq]
  have h1PW_sq : ((1 : QMat) ⊗ₖ P_W) * ((1 : QMat) ⊗ₖ P_W) = (1 : QMat) ⊗ₖ P_W := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPW_sq]
  have hRH : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1PW_H.eq,
      Matrix.mul_assoc]
  have hRsq : R * R = R := by
    calc
      R * R = g * (((1 : QMat) ⊗ₖ P_W) * ((gᴴ * g) * ((1 : QMat) ⊗ₖ P_W))) * gᴴ := by
            simp only [R, Matrix.mul_assoc]
      _ = g * (((1 : QMat) ⊗ₖ P_W) * ((1 : QMat) ⊗ₖ P_W)) * gᴴ := by rw [hgL, Matrix.one_mul]
      _ = R := by rw [h1PW_sq]
  have hQH : Q_bare.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have h0 := congrFun (congrFun hRH.eq (0, i)) (0, j)
    simpa only [hR_eq, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul] using h0
  have hQsq : Q_bare * Q_bare = Q_bare := by
    have h0 : (1 : QMat) ⊗ₖ (Q_bare * Q_bare) = (1 : QMat) ⊗ₖ Q_bare := by
      rw [← hR_eq, ← hRsq, hR_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact kron_one_left_injective h0
  have hQtr : Q_bare.trace = P_W.trace := by
    have hTrR : R.trace = ((1 : QMat) ⊗ₖ P_W).trace := by
      dsimp only [R]
      rw [Matrix.trace_mul_cycle, hgL, Matrix.one_mul]
    rw [hR_eq, Matrix.trace_kronecker, Matrix.trace_kronecker] at hTrR
    have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [hT1] at hTrR
    exact mul_left_cancel₀ (by norm_num) hTrR
  exact ⟨P_W, Q_bare, hPW_herm, hPW_sq, hPW_mem, hPW_fix, hR_eq, hQH, hQsq, hQtr⟩

/-! ## Section 3: Type I Bare Bus Cuts (`P_D Q_C`) & Mixed-Letter Coherence-vs-Annihilation Law -/

omit [Nonempty B] in
/-- **Type I Cut Law 1 (`P_D` and `Q_C` Commute):**
Every `Q ∈ InStrictB2LReal H` commutes with every component support projection `P_D`. -/
theorem typeI_cut_commute (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (d : GraphComp H hH) {Q : CMatrix (Bus B) (Bus B)} (hQ : InStrictB2LReal H Q) :
    mediatorSupportProj (compSet H hH d) * Q = Q * mediatorSupportProj (compSet H hH d) := by
  rcases hQ with ⟨r, α, rfl⟩
  let S := compSet H hH d
  ext i j
  simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hCut : i ∈ S ↔ j ∈ S
  · by_cases hi : i ∈ S
    · have hj : j ∈ S := hCut.mp hi
      dsimp only [S] at hi hj
      simp [hi, hj]
    · have hj : j ∉ S := mt hCut.mpr hi
      dsimp only [S] at hi hj
      simp [hi, hj]
  · have hij : i ≠ j := fun eq => hCut (by simp [eq])
    have hOff : H i j = 0 := (cut_of_component hH d i j).resolve_left hCut
    simp [hij, hOff]

omit [Nonempty B] in
/-- **Type I Cut Law 2 (`P_D Q_C` is a Hermitian Idempotent Bare Bus Projection):** -/
theorem typeI_cut_isHermitian_idempotent (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (d : GraphComp H hH) {Q : CMatrix (Bus B) (Bus B)}
    (hQH : Q.IsHermitian) (hQsq : Q * Q = Q) (hQL : InStrictB2LReal H Q) :
    let P_d := mediatorSupportProj (compSet H hH d)
    (P_d * Q).IsHermitian ∧ (P_d * Q) * (P_d * Q) = P_d * Q := by
  intro P_d
  have hComm : P_d * Q = Q * P_d := typeI_cut_commute H hH d hQL
  have hPdH : P_d.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [P_d, mediatorSupportProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; by_cases hi : j ∈ compSet H hH d <;> simp [hi]
    · simp [hij, Ne.symm hij]
  have hPdsq : P_d * P_d = P_d := by
    simp only [P_d, mediatorSupportProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; by_cases hk : k ∈ compSet H hH d <;> simp [hk]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQH.eq, hPdH.eq, hComm]
  · calc
      (P_d * Q) * (P_d * Q) = P_d * (Q * P_d) * Q := by simp only [Matrix.mul_assoc]
      _ = P_d * (P_d * Q) * Q := by rw [← hComm]
      _ = (P_d * P_d) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P_d * Q := by rw [hPdsq, hQsq]

omit [Nonempty B] in
/-- Any Hermitian idempotent matrix `E` has trace equal to the natural number `finrank (range E)`. -/
private theorem herm_idempotent_trace_eq_finrank {α : Type*} [Fintype α] [DecidableEq α]
    (E : CMatrix α α) (hEH : E.IsHermitian) (hEsq : E * E = E) :
    E.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' E)) : ℂ) := by
  let ev : α → ℝ := hEH.eigenvalues
  let U : CMatrix α α := hEH.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hEH.eigenvectorUnitary
  have hSpec : E = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hEH.spectral_theorem
  have hEv01 : ∀ k : α, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hDiagSq : Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ)) =
        Matrix.diagonal (fun i => (ev i : ℂ)) := by
      have h1 : Uᴴ * (E * E) * U = Uᴴ * E * U := by rw [hEsq]
      rw [hSpec] at h1
      have hL : Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)) * U =
          Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ)) := by
        calc
          Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)) * U
              = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
                  Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ)) := by
                rw [hUl, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      have hR : Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) * U =
          Matrix.diagonal (fun i => (ev i : ℂ)) := by
        calc
          Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (ev i : ℂ)) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
      rwa [hL, hR] at h1
    have hk := congrFun (congrFun hDiagSq k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hk
    have hkR : ev k * ev k = ev k := by exact_mod_cast hk
    have hFac : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hFac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hTrE : E.trace = ((Finset.univ.filter fun k : α => ev k = 1).card : ℂ) := by
    have h1 : E.trace = (Matrix.diagonal (fun k => (ev k : ℂ))).trace := by
      rw [hSpec, Matrix.trace_mul_cycle, hUl, Matrix.one_mul]
    rw [h1, Matrix.trace_diagonal]
    have hSum : (∑ k : α, (ev k : ℂ)) =
        ∑ k : α, if ev k = 1 then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hEv01 k with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hSum, Finset.sum_boole]
  -- Also `finrank (range E) = card {k | ev k = 1}` via unitary equivalence `U`!
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  let D : CMatrix α α := Matrix.diagonal (fun k => (ev k : ℂ))
  have hRankEq : Module.finrank ℂ (LinearMap.range (Matrix.toLin' E)) =
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' D)) := by
    let eU : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) :=
      LinearEquiv.ofLinear (Matrix.toLin' U) (Matrix.toLin' Uᴴ)
        (by ext v; simp [← Matrix.toLin'_mul, hUr])
        (by ext v; simp [← Matrix.toLin'_mul, hUl])
    have hRangeEq : LinearMap.range (Matrix.toLin' E) =
        (LinearMap.range (Matrix.toLin' D)).map eU.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, eU, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨Matrix.toLin' D (Matrix.toLin' Uᴴ x), ⟨Matrix.toLin' Uᴴ x, rfl⟩, ?_⟩
        change U *ᵥ (D *ᵥ (Uᴴ *ᵥ x)) = E *ᵥ x
        rw [hSpec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨Matrix.toLin' U z, ?_⟩
        change E *ᵥ (U *ᵥ z) = U *ᵥ (D *ᵥ z)
        rw [hSpec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * D), hUl, Matrix.mul_one,
          Matrix.mulVec_mulVec]
    rw [hRangeEq, LinearEquiv.finrank_map_eq]
  have hRankD : Module.finrank ℂ (LinearMap.range (Matrix.toLin' D)) =
      (Finset.univ.filter fun k : α => ev k = 1).card := by
    let S1 := Finset.univ.filter fun k : α => ev k = 1
    have hRangeD : LinearMap.range (Matrix.toLin' D) =
        Submodule.span ℂ (Set.range fun k : {k : α // k ∈ S1} => (Pi.single k.1 (1 : ℂ) : α → ℂ)) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        have hEq : Matrix.toLin' D x = ∑ k ∈ S1, x k • (Pi.single k (1 : ℂ) : α → ℂ) := by
          ext i
          simp only [Matrix.toLin'_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          by_cases hi : i ∈ S1
          · have h1 : ev i = 1 := (Finset.mem_filter.mp hi).2
            rw [Finset.sum_eq_single i]
            · simp [h1]
            · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
            · intro hm; exact (hm hi).elim
          · have h0 : ev i = 0 := by
              rcases hEv01 i with h0 | h1
              · exact h0
              · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)).elim
            simp only [h0, Complex.ofReal_zero, zero_mul]
            exact (Finset.sum_eq_zero fun j hj => by
              have hij : i ≠ j := fun eq => hi (eq ▸ hj)
              simp [Pi.single_eq_of_ne hij]).symm
        rw [hEq]
        refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · intro hv
        refine Submodule.span_induction (p := fun y _ => y ∈ LinearMap.range (Matrix.toLin' D))
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨⟨k, hk⟩, rfl⟩
          refine ⟨Pi.single k (1 : ℂ), ?_⟩
          have h1 : ev k = 1 := (Finset.mem_filter.mp hk).2
          ext i
          simp only [Matrix.toLin'_apply, D, Matrix.mulVec_diagonal]
          by_cases hik : i = k
          · subst hik; simp [h1]
          · simp [Pi.single_eq_of_ne hik]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro r x _ hx; exact Submodule.smul_mem _ r hx
    have hLI : LinearIndependent ℂ (fun k : {k : α // k ∈ S1} => (Pi.single k.1 (1 : ℂ) : α → ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨k, hk⟩
      have hEval := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEval
      rw [Finset.sum_eq_single ⟨k, hk⟩] at hEval
      · simpa using hEval
      · intro j _ hjk
        have hne : k ≠ j.1 := fun eq => hjk (Subtype.ext eq.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hRangeD, finrank_span_eq_card hLI, Fintype.card_coe]
  rw [hTrE, hRankEq, hRankD]

omit [Nonempty B] in
/-- **Type I Cut Law 3 (Rank-`0 / 1 / 2` Bare Bus Cut Classification):**
For every Type I bare bus cut `P_d * Q_c`, its trace is a natural number `k ≤ |D| ≤ 2`:
- `k = 0`: `P_d * Q_c = 0` (disjoint),
- `k = 1`: rank-1 bare bus projection (product-ray transition),
- `k = |D|` (in particular `k = 2` on a phase edge): `P_d * Q_c = P_d` (exact two-fibre intertwiner!). -/
theorem typeI_cut_rank_classification (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (d : GraphComp H hH) {Q : CMatrix (Bus B) (Bus B)}
    (hQH : Q.IsHermitian) (hQsq : Q * Q = Q) (hQL : InStrictB2LReal H Q) :
    let P_d := mediatorSupportProj (compSet H hH d)
    ∃ k : ℕ, k ≤ (compSet H hH d).card ∧ k ≤ 2 ∧ (P_d * Q).trace = (k : ℂ) ∧
      (k = 0 → P_d * Q = 0) ∧
      (k = (compSet H hH d).card → P_d * Q = P_d) := by
  intro P_d
  obtain ⟨hCutH, hCutSq⟩ := typeI_cut_isHermitian_idempotent H hH d hQH hQsq hQL
  have hPdH : P_d.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [P_d, mediatorSupportProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; by_cases hi : j ∈ compSet H hH d <;> simp [hi]
    · simp [hij, Ne.symm hij]
  have hPdsq : P_d * P_d = P_d := by
    simp only [P_d, mediatorSupportProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; by_cases hk : k ∈ compSet H hH d <;> simp [hk]
  have hRangeLe : LinearMap.range (Matrix.toLin' (P_d * Q)) ≤ LinearMap.range (Matrix.toLin' P_d) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Matrix.toLin' Q x, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
  have hTrPd : P_d.trace = ((compSet H hH d).card : ℂ) := by
    simp [P_d, mediatorSupportProj, Matrix.trace_diagonal, Finset.sum_ite_mem]
  have hFinPd : Module.finrank ℂ (LinearMap.range (Matrix.toLin' P_d)) = (compSet H hH d).card := by
    have h1 := herm_idempotent_trace_eq_finrank P_d hPdH hPdsq
    rw [hTrPd] at h1
    exact_mod_cast h1.symm
  let k := Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P_d * Q)))
  have hkLeD : k ≤ (compSet H hH d).card := by
    rw [← hFinPd]; exact Submodule.finrank_mono hRangeLe
  have hkLe2 : k ≤ 2 := hkLeD.trans (hSmall d)
  have hTrCut : (P_d * Q).trace = (k : ℂ) := herm_idempotent_trace_eq_finrank (P_d * Q) hCutH hCutSq
  refine ⟨k, hkLeD, hkLe2, hTrCut, ?_, ?_⟩
  · intro hk0
    have hBot : LinearMap.range (Matrix.toLin' (P_d * Q)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hk0
    apply Matrix.ext_of_mulVec_single
    intro j
    have hMem : (P_d * Q) *ᵥ Pi.single j 1 ∈ (⊥ : Submodule ℂ (Bus B → ℂ)) := by
      rw [← hBot]; exact ⟨Pi.single j 1, rfl⟩
    simpa using hMem
  · intro hkFull
    have hDiffH : (P_d - P_d * Q).IsHermitian := hPdH.sub hCutH
    have hDiffSq : (P_d - P_d * Q) * (P_d - P_d * Q) = P_d - P_d * Q := by
      have hL : P_d * (P_d * Q) = P_d * Q := by rw [← Matrix.mul_assoc, hPdsq]
      have hR : (P_d * Q) * P_d = P_d * Q := by
        rw [Matrix.mul_assoc, ← typeI_cut_commute H hH d hQL, ← Matrix.mul_assoc, hPdsq]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPdsq, hL, hR, hCutSq]
      abel
    have hTrDiff : (P_d - P_d * Q).trace = 0 := by
      rw [Matrix.trace_sub, hTrPd, hTrCut, hkFull, sub_self]
    have hFinDiff : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P_d - P_d * Q))) = 0 := by
      have h1 := herm_idempotent_trace_eq_finrank (P_d - P_d * Q) hDiffH hDiffSq
      rw [hTrDiff] at h1
      exact_mod_cast h1.symm
    have hBot : LinearMap.range (Matrix.toLin' (P_d - P_d * Q)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hFinDiff
    have hDiff0 : P_d - P_d * Q = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have hMem : (P_d - P_d * Q) *ᵥ Pi.single j 1 ∈ (⊥ : Submodule ℂ (Bus B → ℂ)) := by
        rw [← hBot]; exact ⟨Pi.single j 1, rfl⟩
      simpa using hMem
    exact (sub_eq_zero.mp hDiff0).symm

/-- **Type I Cut Law 4 (Pullback of `1 ⊗ P_D Q_C` Sits Inside `siteSupport C`):**
For any zero-off-phase Alice gate `g` (`g * siteSupport C * gᴴ = 1 ⊗ Q_C`), the pullback
`gᴴ * (1 ⊗ P_D Q_C) * g` is a Hermitian idempotent absorbed by `siteSupport C`. -/
theorem typeI_cut_pullback_sub_comp (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c d : GraphComp h.H h.hermitian)
    {Q_c : CMatrix (Bus B) (Bus B)}
    (hConj : g * siteSupport (compSet h.H h.hermitian c) * gᴴ = (1 : QMat) ⊗ₖ Q_c)
    (hQH : Q_c.IsHermitian) (hQsq : Q_c * Q_c = Q_c) (hQL : InStrictB2LReal h.H Q_c) :
    let P_d := mediatorSupportProj (compSet h.H h.hermitian d)
    let K := gᴴ * ((1 : QMat) ⊗ₖ (P_d * Q_c)) * g
    K.IsHermitian ∧ K * K = K ∧
      siteSupport (compSet h.H h.hermitian c) * K = K ∧
      K * siteSupport (compSet h.H h.hermitian c) = K := by
  intro P_d K
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  obtain ⟨hCutH, hCutSq⟩ := typeI_cut_isHermitian_idempotent h.H h.hermitian d hQH hQsq hQL
  have hPullC : siteSupport (compSet h.H h.hermitian c) = gᴴ * ((1 : QMat) ⊗ₖ Q_c) * g := by
    calc
      siteSupport (compSet h.H h.hermitian c)
          = (gᴴ * g) * siteSupport (compSet h.H h.hermitian c) * (gᴴ * g) := by
            rw [hgL, Matrix.one_mul, Matrix.mul_one]
      _ = gᴴ * (g * siteSupport (compSet h.H h.hermitian c) * gᴴ) * g := by
            simp only [Matrix.mul_assoc]
      _ = gᴴ * ((1 : QMat) ⊗ₖ Q_c) * g := by rw [hConj]
  have h1CutH : ((1 : QMat) ⊗ₖ (P_d * Q_c)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hCutH.eq]
  have h1CutSq : ((1 : QMat) ⊗ₖ (P_d * Q_c)) * ((1 : QMat) ⊗ₖ (P_d * Q_c)) =
      (1 : QMat) ⊗ₖ (P_d * Q_c) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hCutSq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1CutH.eq,
      Matrix.mul_assoc]
  · calc
      K * K = gᴴ * (((1 : QMat) ⊗ₖ (P_d * Q_c)) * ((g * gᴴ) * ((1 : QMat) ⊗ₖ (P_d * Q_c)))) * g := by
            simp only [K, Matrix.mul_assoc]
      _ = gᴴ * (((1 : QMat) ⊗ₖ (P_d * Q_c)) * ((1 : QMat) ⊗ₖ (P_d * Q_c))) * g := by
            rw [hgR, Matrix.one_mul]
      _ = K := by rw [h1CutSq]
  · calc
      siteSupport (compSet h.H h.hermitian c) * K
          = gᴴ * (((1 : QMat) ⊗ₖ Q_c) * ((g * gᴴ) * ((1 : QMat) ⊗ₖ (P_d * Q_c)))) * g := by
            rw [hPullC]; simp only [K, Matrix.mul_assoc]
      _ = gᴴ * ((1 : QMat) ⊗ₖ (Q_c * (P_d * Q_c))) * g := by
            rw [hgR, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = K := by
            have hAbs : Q_c * (P_d * Q_c) = P_d * Q_c := by
              rw [← Matrix.mul_assoc, ← typeI_cut_commute h.H h.hermitian d hQL,
                Matrix.mul_assoc, hQsq]
            rw [hAbs]
  · calc
      K * siteSupport (compSet h.H h.hermitian c)
          = gᴴ * (((1 : QMat) ⊗ₖ (P_d * Q_c)) * ((g * gᴴ) * ((1 : QMat) ⊗ₖ Q_c))) * g := by
            rw [hPullC]; simp only [K, Matrix.mul_assoc]
      _ = gᴴ * ((1 : QMat) ⊗ₖ ((P_d * Q_c) * Q_c)) * g := by
            rw [hgR, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = K := by
            have hAbs : (P_d * Q_c) * Q_c = P_d * Q_c := by rw [Matrix.mul_assoc, hQsq]
            rw [hAbs]

/-- **Mixed-Letter Coherence-vs-Annihilation Law (Arbitrary Finite Nonempty `B`):**
Suppose `localLiftA gA ∈ ctx.G` and `localLiftB gB ∈ ctx.G` where `gB` is controlled in the
computational Bob basis (`gB = E_{00} ⊗ V_0 + E_{11} ⊗ V_1` for bus matrices `V_0, V_1`), and
`ctx.ω.matrix = ωA ⊗ₖ ωB`. Then for EVERY `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T` and
EVERY Alice indices `a₁, a₂ : Qubit`, the off-diagonal Bob coherence `ωB 0 1` multiplies the
cross-branch bus trace `((V_1ᴴ * V_0) * M_{a₁, a₂}).trace` to ZERO!
Hence whenever `ωB 0 1 ≠ 0`, `ctx.hAnn` forces `((V_1ᴴ * V_0) * M_{a₁, a₂}).trace = 0` — directly
ruling out entangling controlled-phase gates (`V_1ᴴ * V_0 = Z_{01}`) whenever `gA` maps `X` to
an equatorial cancellation `M_{a₁, a₂} = ωA_{00} E_{00} - ωA_{11} E_{11}`! -/
theorem eq_tilted_mixed_letter_bob_controlled_coherence_annihilation (ctx : QuantumContext B)
    (ωA ωB : QMat) (hωProd : ctx.ω.matrix = ωA ⊗ₖ ωB)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (V₀ V₁ : CMatrix (Bus B) (Bus B))
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (hgB_form : gB = Matrix.single (0 : Qubit) 0 (1 : ℂ) ⊗ₖ V₀ +
      Matrix.single (1 : Qubit) 1 (1 : ℂ) ⊗ₖ V₁)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a₁ a₂ : Qubit) :
    let M : CMatrix (Bus B) (Bus B) := fun i j =>
      (gA * (ωA ⊗ₖ X) * gAᴴ) (a₁, i) (a₂, j)
    ωB 0 1 * ((V₁ᴴ * V₀) * M).trace = 0 := by
  intro M
  have hMem : localLiftB gB * localLiftA gA ∈ ctx.G := ctx.hG_mul _ hgB _ hgA
  have hAnnMat := (ctx.hAnn _ hMem X hX).1
  have hEntry0 := congrFun (congrFun hAnnMat (a₁, 0)) (a₂, 1)
  have hLiftB (b₁ b₂ : Qubit) (m₁ m₂ : Bus B) (a : Qubit) :
      localLiftB gB ((a, b₁), m₁) ((a, b₂), m₂) =
        if b₁ = 0 ∧ b₂ = 0 then V₀ m₁ m₂
        else if b₁ = 1 ∧ b₂ = 1 then V₁ m₁ m₂
        else 0 := by
    simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, ↓reduceIte, hgB_form,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> simp
  have hStep :
      partialTraceRight ((localLiftB gB * localLiftA gA) * (ctx.ω.matrix ⊗ₖ X) *
        (localLiftB gB * localLiftA gA)ᴴ) (a₁, 0) (a₂, 1) =
        ωB 0 1 * ((V₁ᴴ * V₀) * M).trace := by
    let Y := localLiftA gA * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gA)ᴴ
    have hY_apply (p₁ q₁ p₂ q₂ : Qubit) (i j : Bus B) :
        Y ((p₁, q₁), i) ((p₂, q₂), j) = ωB q₁ q₂ * (gA * (ωA ⊗ₖ X) * gAᴴ) (p₁, i) (p₂, j) := by
      dsimp only [Y]
      rw [hωProd]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Fintype.sum_prod_type]
      have hL :
          (∑ a' : Qubit, ∑ b' : Qubit, ∑ k' : Bus B,
            (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ k'' : Bus B,
              (if q₁ = b'' then gA (p₁, i) (a'', k'') else 0) *
                ((ωA a'' a' * ωB b'' b') * X k'' k')) *
            star (if q₂ = b' then gA (p₂, j) (a', k') else 0)) =
          ωB q₁ q₂ * (∑ a' : Qubit, ∑ k' : Bus B,
            (∑ a'' : Qubit, ∑ k'' : Bus B, gA (p₁, i) (a'', k'') * (ωA a'' a' * X k'' k')) *
            star (gA (p₂, j) (a', k'))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single q₂]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [↓reduceIte]
          have hIn :
              (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ k'' : Bus B,
                (if q₁ = b'' then gA (p₁, i) (a'', k'') else 0) *
                  ((ωA a'' a' * ωB b'' q₂) * X k'' k')) =
              ωB q₁ q₂ * ∑ a'' : Qubit, ∑ k'' : Bus B, gA (p₁, i) (a'', k'') * (ωA a'' a' * X k'' k') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a'' _ => ?_
            rw [Finset.sum_eq_single q₁]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k'' _ => by simp; ring
            · intro b'' _ hb''; simp [Ne.symm hb'']
            · simp
          rw [hIn]; ring
        · intro b' _ hb'; simp [Ne.symm hb']
        · simp
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type] using hL
    have hAssoc :
        (localLiftB gB * localLiftA gA) * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gB * localLiftA gA)ᴴ =
          localLiftB gB * Y * (localLiftB gB)ᴴ := by
      simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc]
    simp only [partialTraceRight]
    have hTerm (m : Bus B) :
        (localLiftB gB * Y * (localLiftB gB)ᴴ) ((a₁, 0), m) ((a₂, 1), m) =
        ωB 0 1 * ∑ k' : Bus B, ∑ k'' : Bus B,
          star (V₁ m k') * V₀ m k'' * M k'' k' := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single (1 : Qubit)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [hLiftB 1 1 m k' a₂]
          simp only [Fin.isValue, one_ne_zero, and_self, ↓reduceIte]
          have hIn :
              (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ k'' : Bus B,
                localLiftB gB ((a₁, 0), m) ((a'', b''), k'') *
                  Y ((a'', b''), k'') ((a₂, 1), k')) =
              ωB 0 1 * ∑ k'' : Bus B, V₀ m k'' * M k'' k' := by
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single (0 : Qubit)]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k'' _ => ?_
                rw [hLiftB 0 0 m k'' a₁, hY_apply]
                simp only [and_self, ↓reduceIte, M]
                ring
              · intro b'' _ hb''
                refine Finset.sum_eq_zero fun k'' _ => ?_
                rw [hLiftB 0 b'' m k'' a₁]
                simp [hb'']
              · simp
            · intro a'' _ ha''
              refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun k'' _ => ?_
              simp [Ne.symm ha'']
            · simp
          rw [hIn, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k'' _ => by ring
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun k' _ => ?_
          rw [hLiftB 1 b' m k' a₂]
          simp [hb']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k' _ => ?_
        simp [Ne.symm ha']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hTerm, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    calc
      ∑ m : Bus B, ∑ k' : Bus B, ∑ k'' : Bus B, star (V₁ m k') * V₀ m k'' * M k'' k'
          = ∑ k' : Bus B, ∑ m : Bus B, ∑ k'' : Bus B, star (V₁ m k') * V₀ m k'' * M k'' k' :=
            Finset.sum_comm
      _ = ∑ k' : Bus B, ∑ k'' : Bus B, ∑ m : Bus B, star (V₁ m k') * V₀ m k'' * M k'' k' :=
            Finset.sum_congr rfl fun k' _ => Finset.sum_comm
  rw [← hStep]
  exact hEntry0

/-! ## Section 4: Unified Master Assembly for `V2.V.ROWS.Q.3.EQ_TILTED` -/

/-- **Unified Master Return for `V2.V.ROWS.Q.3.EQ_TILTED` (`PureChoiA` Unconditional + Non-`PureChoiA` Shifted `η = 11/1000` Margin):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`:
- **Unconditionally (ZERO extra premises!)** whenever every admitted Alice lift satisfies `IsPureChoiA h.H`
  (directly invoking `quantum_strict_b2_r3_eq_tilted_pureChoiA_not_gie`, `EqTiltedSignedOrbit.lean:1401`);
- **Via the shifted `η = 11/1000` homogeneous edge/singleton margin consumer** (Section 1) on the
  remaining non-`PureChoiA` branch (Type I + Type II). -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_nonPure_shifted_margin
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPureChoiA h.H g) →
          (∀ i : Bus (Fin rest), (∀ j, h.H i j = 0) →
            (terminalPT ctx (Matrix.single i i 1) + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
          (∀ (ed : Qubit ↪ Bus (Fin rest)), h.H (ed 0) (ed 1) ≠ 0 →
            ∀ a b : ℝ, (shiftedEdgePencil ctx h.H (ed 0) (ed 1) (11 / 1000 : ℝ) a b).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hNonPureMargin⟩ := hCtx rest hrest e ctx hLayout hω hCirc
  by_cases hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g
  · -- Branch 1: 100% UNCONDITIONAL `PureChoiA` closure (ZERO extra premises!)
    by_cases hCount : 2 ≤ h.edgeCount
    · exact (eq_tilted_pureChoiA_ge2_impossible ctx h hCount hPureA word hWord hT).elim
    · have hPos := edgeCount_pos h
      have hOne : h.edgeCount = 1 := by omega
      obtain ⟨c, u, v, he, _, hOnly⟩ := unique_edge_data h hOne
      by_cases hSame : u.1 = v.1
      · have hAllSame : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact hSame.symm
        exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hAllSame
          word hWord hT).elim
      · have hAllCross : ∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 ≠ j.1 := by
          intro i j hij
          rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hSame
          · exact Ne.symm hSame
        obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
          ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
        apply not_gie_of_ppt_return m
        rw [← hOut]
        exact eq_tilted_pureChoiA_cross_order_one_edge_ppt_or_false ctx h hPureA hOne hAllCross
          word hWord hT (K * ctx.ω.matrix) f hCompare _ (m.point.mediator.reindex e).positive
  · -- Branch 2: Non-`PureChoiA` (Type I + Type II) discharged by shifted `η = 11/1000` margin consumer!
    push_neg at hPureA
    obtain ⟨hSing, hEdge⟩ := hNonPureMargin hPureA
    exact quantum_strict_b2_r3_eq_tilted_not_gie_of_shifted_margin_pencils m ctx h
      (m.point.mediator.reindex e) hOut.symm hSing hEdge

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
