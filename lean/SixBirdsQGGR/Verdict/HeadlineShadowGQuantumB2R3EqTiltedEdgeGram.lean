import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! # Skew-Hermitian Edge-Gram Return Bridge, `PureChoiA` Branch Closures, and
Non-`PureChoiA` Clock-Order / Matching-Square Rigidity for `V2.V.ROWS.Q.3.EQ_TILTED`.

Route: `ROUTE-B2-R3-EQTILTED-ACTUALKERNEL-EDGEGRAM` (`WAVE-20261201-EQTILTED-ACTUALKERNEL-EDGEGRAM-NEON`).

Contents:
1. **Section 1 (Skew-Hermitian Edge-Gram → Full-Cone Native PPT → Literal `¬ GIE+`):**
   Defines the `8 × 8` block matrix
     `skewEdgeGram ctx H i j S := Matrix.fromBlocks D_i (C + S) (C - S) (|h|² • D_j)`
   for any phase edge `(i, j)` (`h = H i j ≠ 0`, `D_i = terminalPT ctx (E_{ii})`,
   `C = (|h|² / (H * H).trace) • terminalPT ctx H`, skew-Hermitian `Sᴴ = -S`).
   Proves exact real-congruence `S`-cancellation, complex-phase reduction via discriminant
   and real-extremal convex combinations, exact iff characterization of 2×2 edge PPT,
   full-cone native PPT via `strictB2_matching_full_cone_ppt_of_components`, and the literal
   headline GIE exclusion `quantum_strict_b2_r3_eq_tilted_not_gie_of_skewGram`.
2. **Section 2 (Literal-Domain `PureChoiA` Active-Equatorial Branch Closures):**
   Lifts any `EquatorialTiltedMatchingContext ctx` with `∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g`
   directly into `MatchingRayData ctx` (`lamA = -1`, using `eq_tilted_localB_pureChoi` for `pureB`),
   closing (a) the unique same-order edge branch for arbitrary active equatorial `PureChoiA` Alice,
   and (b) the `3 ≤ edgeCount` active-Bob branch with ZERO `lamA ≠ -1` hypothesis.
3. **Section 3 (Non-`PureChoiA` Clock-Order Dichotomy & Off-Phase `Z_mat²` Matching Rigidity):**
   Proves from `eq_tilted_localA_off_phase_clock_transport` and `ctx.hTO_not_prop.1` that no
   admitted `EquatorialTiltedMatchingContext` can simultaneously host a same-order and a
   cross-order off-phase Alice `Z`-block, yielding an exhaustive 3-way literal-domain dichotomy.
   Also proves from `eq_tilted_localA_offDiagonal_phase_mod_Z` and `strictB2_matching_H_sq_offdiag_zero`
   that `Z_mat(g, O)²` vanishes identically on every off-phase pair `(i, j)` (`i ≠ j, H i j = 0`)
   for every admitted Alice gate `g` and every Hermitian involution `O`.
4. **Section 4 (Scalar Reached-Sign Half-Support Rigidity):**
   Proves that under scalar reached comparison `K * ω = ε • ω`, all phase edges of `H` lie in a
   single reached-sign half `S_s`, and every terminal population effect on the opposite physical
   output order is diagonal and supported on the opposite half `S_{-s}`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private liftA_mem_swap_iff swap_kernel small_component_vertices
  monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private embedMatrix embedMatrix_image embedMatrix_off_range siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private MovesMatchingComponents tilted_moves_components_of_active_alphabet
  monomial_moves_components_of_opposite_tilt word_moves_whole_supports cut_of_component
  siteSupport from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private two_moved_edges_force_diagonal_populations from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private MatchingRayData MatchingRayData.mk EdgeData EdgeData.mk
  same_order_one_edge_impossible unique_edge_data edgeCount_pos from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private terminalPT_isHermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Exact Skew-Hermitian Edge-Gram → Full-Cone Native PPT → Literal `¬ GIE+` -/

/-- The normalized phase-edge coupling matrix `C_e = (|H_{ij}|² / tr(H²)) • terminalPT ctx H`. -/
def edgeCouplingPT (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (i j : Bus B) : CMatrix Path Path :=
  ((Complex.normSq (H i j) : ℂ) / (H * H).trace) • terminalPT ctx H

/-- The `8 × 8` skew-Hermitian component Gram block matrix
`[[D_i, C_e + S], [C_e - S, |H_{ij}|² • D_j]]` on `Path ⊕ Path`. -/
def skewEdgeGram (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (i j : Bus B) (S : CMatrix Path Path) : CMatrix (Path ⊕ Path) (Path ⊕ Path) :=
  Matrix.fromBlocks
    (terminalPT ctx (Matrix.single i i 1))
    (edgeCouplingPT ctx H i j + S)
    (edgeCouplingPT ctx H i j - S)
    ((Complex.normSq (H i j) : ℂ) • terminalPT ctx (Matrix.single j j 1))

omit [Fintype B] [Nonempty B] in
private theorem single_diag_isHermitian (i : Bus B) :
    (Matrix.single i i (1 : ℂ) : CMatrix (Bus B) (Bus B)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]

private theorem trace_H_sq_real_pos {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hNe : H ≠ 0) :
    0 < ((H * H).trace).re ∧ ((H * H).trace).im = 0 := by
  have hSq : (H * H).trace = ∑ i : M, ∑ j : M, (Complex.normSq (H i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : H j i = starRingEnd ℂ (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hji, Complex.mul_conj]
  have hRe : ((H * H).trace).re = ∑ i : M, ∑ j : M, Complex.normSq (H i j) := by
    rw [hSq]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hIm : ((H * H).trace).im = 0 := by
    rw [hSq]
    simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  obtain ⟨i0, j0, h0⟩ : ∃ i j : M, H i j ≠ 0 := by
    by_contra h; push_neg at h; exact hNe (Matrix.ext h)
  have hPos : 0 < ((H * H).trace).re := by
    rw [hRe]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
      ⟨i0, Finset.mem_univ _, Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨j0, Finset.mem_univ _, Complex.normSq_pos.mpr h0⟩⟩
  exact ⟨hPos, hIm⟩

private theorem edgeCouplingPT_isHermitian (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hNe : H ≠ 0) (i j : Bus B) :
    (edgeCouplingPT ctx H i j).IsHermitian := by
  have hPT : (terminalPT ctx H).IsHermitian := terminalPT_isHermitian ctx H hH
  have hIm : ((H * H).trace).im = 0 := (trace_H_sq_real_pos H hH hNe).2
  have hStarTr : star ((H * H).trace) = (H * H).trace := by
    apply Complex.ext
    · simp
    · simp [hIm]
  rw [Matrix.IsHermitian, edgeCouplingPT, Matrix.conjTranspose_smul, hPT.eq,
    star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hStarTr]

/-- `skewEdgeGram` is Hermitian whenever `H` is Hermitian and `S` is skew-Hermitian (`Sᴴ = -S`). -/
theorem skewEdgeGram_isHermitian (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (i j : Bus B) (S : CMatrix Path Path) (hS : Sᴴ = -S) :
    (skewEdgeGram ctx H i j S).IsHermitian := by
  have hDi : (terminalPT ctx (Matrix.single i i 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian i)
  have hDj : (terminalPT ctx (Matrix.single j j 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian j)
  have hC : (edgeCouplingPT ctx H i j).IsHermitian :=
    edgeCouplingPT_isHermitian ctx H hH hNe i j
  rw [Matrix.IsHermitian, skewEdgeGram, Matrix.fromBlocks_conjTranspose, hDi.eq,
    Matrix.conjTranspose_add, hC.eq, hS, Matrix.conjTranspose_sub, hC.eq, hS,
    Matrix.conjTranspose_smul, hDj.eq]
  simp only [sub_neg_eq_add, Complex.star_def, Complex.conj_ofReal]
  rfl

private theorem hermitian_quadForm_real {ι : Type*} [Fintype ι]
    (A : CMatrix ι ι) (hA : A.IsHermitian) (y : ι → ℂ) :
    ((star y ⬝ᵥ A.mulVec y).re : ℂ) = star y ⬝ᵥ A.mulVec y := by
  have hStar : star (star y ⬝ᵥ A.mulVec y) = star y ⬝ᵥ A.mulVec y := by
    calc
      star (star y ⬝ᵥ A.mulVec y)
          = star (A.mulVec y) ⬝ᵥ star (star y) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, mul_comm]
      _ = (star y ᵥ* Aᴴ) ⬝ᵥ y := by
            rw [star_star, Matrix.star_mulVec]
      _ = star y ⬝ᵥ Aᴴ.mulVec y := (Matrix.dotProduct_mulVec (star y) Aᴴ y).symm
      _ = star y ⬝ᵥ A.mulVec y := by rw [hA.eq]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hStar
    rw [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem add_nonneg_of_sq_le_sq {s x : ℝ} (hs : 0 ≤ s) (h : x ^ 2 ≤ s ^ 2) :
    0 ≤ s + x := by
  nlinarith

/-- **Exact Real-Congruence `S`-Cancellation:**
Congruencing `skewEdgeGram ctx H i j S` by the real-weighted column `(a • y, b • y)` (`a, b : ℝ`)
cancels ANY skew-Hermitian gauge `S` (`Sᴴ = -S`) identically! -/
theorem skewEdgeGram_real_quadForm (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (i j : Bus B)
    (S : CMatrix Path Path) (hS : Sᴴ = -S)
    (a b : ℝ) (y : Path → ℂ) :
    let v : Path ⊕ Path → ℂ := Sum.elim ((a : ℂ) • y) ((b : ℂ) • y)
    star v ⬝ᵥ (skewEdgeGram ctx H i j S).mulVec v =
      ((a * a : ℝ) : ℂ) * (star y ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec y) +
      ((2 * a * b : ℝ) : ℂ) * (star y ⬝ᵥ (edgeCouplingPT ctx H i j).mulVec y) +
      ((b * b * Complex.normSq (H i j) : ℝ) : ℂ) *
        (star y ⬝ᵥ (terminalPT ctx (Matrix.single j j 1)).mulVec y) := by
  intro v
  have hv_star : star v = Sum.elim ((a : ℂ) • star y) ((b : ℂ) • star y) := by
    ext x; cases x <;> simp [v, Pi.star_apply]
  have hMul : (skewEdgeGram ctx H i j S).mulVec v =
      Sum.elim
        ((terminalPT ctx (Matrix.single i i 1)).mulVec ((a : ℂ) • y) +
          (edgeCouplingPT ctx H i j + S).mulVec ((b : ℂ) • y))
        ((edgeCouplingPT ctx H i j - S).mulVec ((a : ℂ) • y) +
          ((Complex.normSq (H i j) : ℂ) • terminalPT ctx (Matrix.single j j 1)).mulVec ((b : ℂ) • y)) := by
    simp only [skewEdgeGram, v, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hv_star, hMul]
  have hSplit : Sum.elim ((a : ℂ) • star y) ((b : ℂ) • star y) ⬝ᵥ
      Sum.elim
        ((terminalPT ctx (Matrix.single i i 1)).mulVec ((a : ℂ) • y) +
          (edgeCouplingPT ctx H i j + S).mulVec ((b : ℂ) • y))
        ((edgeCouplingPT ctx H i j - S).mulVec ((a : ℂ) • y) +
          ((Complex.normSq (H i j) : ℂ) • terminalPT ctx (Matrix.single j j 1)).mulVec ((b : ℂ) • y)) =
      (∑ p : Path, ((a : ℂ) * star (y p)) *
        ((a : ℂ) * ((terminalPT ctx (Matrix.single i i 1)).mulVec y p) +
          (b : ℂ) * ((edgeCouplingPT ctx H i j).mulVec y p + S.mulVec y p))) +
      (∑ p : Path, ((b : ℂ) * star (y p)) *
        ((a : ℂ) * ((edgeCouplingPT ctx H i j).mulVec y p - S.mulVec y p) +
          (b : ℂ) * ((Complex.normSq (H i j) : ℂ) *
            ((terminalPT ctx (Matrix.single j j 1)).mulVec y p)))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.mulVec_smul,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hSplit]
  have h1 : (∑ p : Path, ((a : ℂ) * star (y p)) *
      ((a : ℂ) * ((terminalPT ctx (Matrix.single i i 1)).mulVec y p) +
        (b : ℂ) * ((edgeCouplingPT ctx H i j).mulVec y p + S.mulVec y p))) =
      ((a : ℂ) * (a : ℂ)) * (star y ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec y) +
      ((a : ℂ) * (b : ℂ)) * (star y ⬝ᵥ (edgeCouplingPT ctx H i j).mulVec y) +
      ((a : ℂ) * (b : ℂ)) * (star y ⬝ᵥ S.mulVec y) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have h2 : (∑ p : Path, ((b : ℂ) * star (y p)) *
      ((a : ℂ) * ((edgeCouplingPT ctx H i j).mulVec y p - S.mulVec y p) +
        (b : ℂ) * ((Complex.normSq (H i j) : ℂ) *
          ((terminalPT ctx (Matrix.single j j 1)).mulVec y p)))) =
      ((b : ℂ) * (a : ℂ)) * (star y ⬝ᵥ (edgeCouplingPT ctx H i j).mulVec y) -
      ((b : ℂ) * (a : ℂ)) * (star y ⬝ᵥ S.mulVec y) +
      ((b : ℂ) * (b : ℂ) * (Complex.normSq (H i j) : ℂ)) *
        (star y ⬝ᵥ (terminalPT ctx (Matrix.single j j 1)).mulVec y) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h2]
  have _ := hS
  push_cast
  ring

/-- `skewEdgeGram ctx H i j S ⪰ 0` implies every real-weighted pencil
`a² • D_i + (2ab) • C_e + b² |h|² • D_j` is positive semidefinite. -/
theorem strictB2_edge_real_pencil_posSemidef_of_skewGram (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (i j : Bus B) (S : CMatrix Path Path) (hS : Sᴴ = -S)
    (hG : (skewEdgeGram ctx H i j S).PosSemidef) (a b : ℝ) :
    (((a * a : ℝ) : ℂ) • terminalPT ctx (Matrix.single i i 1) +
      ((2 * a * b : ℝ) : ℂ) • edgeCouplingPT ctx H i j +
      ((b * b * Complex.normSq (H i j) : ℝ) : ℂ) •
        terminalPT ctx (Matrix.single j j 1)).PosSemidef := by
  have hDi : (terminalPT ctx (Matrix.single i i 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian i)
  have hDj : (terminalPT ctx (Matrix.single j j 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian j)
  have hC : (edgeCouplingPT ctx H i j).IsHermitian :=
    edgeCouplingPT_isHermitian ctx H hH hNe i j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hDi.eq, hDj.eq, hC.eq,
      Complex.star_def, Complex.conj_ofReal]
  · have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG).2
      (Sum.elim ((a : ℂ) • y) ((b : ℂ) • y))
    rw [skewEdgeGram_real_quadForm ctx H i j S hS a b y] at hv
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] using hv

private theorem real_quadratic_nonneg_discriminant {A B' C' : ℝ}
    (h : ∀ a b : ℝ, 0 ≤ a * a * A + 2 * a * b * C' + b * b * B') :
    0 ≤ A ∧ 0 ≤ B' ∧ C' * C' ≤ A * B' := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hB : 0 ≤ B' := by simpa using h 0 1
  refine ⟨hA, hB, ?_⟩
  by_cases hB0 : B' = 0
  · subst hB0
    have hC0 : C' = 0 := by
      by_contra hne
      have h1 := h (-C') (A + 1)
      have hNeg : (-C') * (-C') * A + 2 * (-C') * (A + 1) * C' + (A + 1) * (A + 1) * 0 =
          -(C' * C' * (A + 2)) := by ring
      rw [hNeg] at h1
      have hPos : 0 < C' * C' * (A + 2) := mul_pos (mul_self_pos.mpr hne) (by linarith)
      linarith
    simp [hC0]
  · have hBpos : 0 < B' := lt_of_le_of_ne hB (Ne.symm hB0)
    have hq := h B' (-C')
    have hFact : B' * B' * A + 2 * B' * (-C') * C' + (-C') * (-C') * B' =
        B' * (A * B' - C' * C') := by ring
    rw [hFact] at hq
    have hDiff : 0 ≤ A * B' - C' * C' := nonneg_of_mul_nonneg_right hq hBpos
    linarith

omit [Nonempty B] in
private theorem embedMatrix_trace_H_eq (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (e : Qubit ↪ Bus B) (ρ₂ : QMat) :
    (H * embedMatrix e ρ₂).trace =
      H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1 := by
  have h10 : H (e 1) (e 0) = star (H (e 0) (e 1)) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq (e 1)) (e 0)).symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hOutA : ∀ a : Bus B, a ∉ Finset.image e Finset.univ →
      (∑ b : Bus B, H a b * embedMatrix e ρ₂ b a) = 0 := by
    intro a ha
    have ha' : a ∉ Set.range e := by
      intro ⟨q, hq⟩
      exact ha (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [embedMatrix_off_range e ρ₂ b a (Or.inr ha'), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
    (fun a _ ha => hOutA a ha), Finset.sum_image (fun q1 _ q2 _ h => e.injective h)]
  have hTerm (p : Qubit) :
      (∑ b : Bus B, H (e p) b * embedMatrix e ρ₂ b (e p)) =
        ∑ q : Qubit, H (e p) (e q) * ρ₂ q p := by
    have hOutB : ∀ b : Bus B, b ∉ Finset.image e Finset.univ →
        H (e p) b * embedMatrix e ρ₂ b (e p) = 0 := by
      intro b hb
      have hb' : b ∉ Set.range e := by
        intro ⟨q, hq⟩; exact hb (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
      rw [embedMatrix_off_range e ρ₂ b (e p) (Or.inl hb'), mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
      (fun b _ hb => hOutB b hb), Finset.sum_image (fun q1 _ q2 _ h => e.injective h)]
    refine Finset.sum_congr rfl fun q _ => by rw [embedMatrix_image]
  simp_rw [hTerm, Fin.sum_univ_two, hDiag, zero_mul, zero_add, add_zero, h10]

private theorem embedMatrix_terminalPT_eq (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0) (ρ₂ : QMat) :
    terminalPT ctx (embedMatrix e ρ₂) =
      ρ₂ 0 0 • terminalPT ctx (Matrix.single (e 0) (e 0) 1) +
      ρ₂ 1 1 • terminalPT ctx (Matrix.single (e 1) (e 1) 1) +
      ((H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1) /
        (Complex.normSq (H (e 0) (e 1)) : ℂ)) • edgeCouplingPT ctx H (e 0) (e 1) := by
  rw [strictB2_terminalPT_decomposition ctx H hH hDiag hNe hKer (embedMatrix e ρ₂)]
  have hDiagSum :
      (∑ k : Bus B, embedMatrix e ρ₂ k k • terminalPT ctx (Matrix.single k k 1)) =
        ρ₂ 0 0 • terminalPT ctx (Matrix.single (e 0) (e 0) 1) +
        ρ₂ 1 1 • terminalPT ctx (Matrix.single (e 1) (e 1) 1) := by
    have hOut : ∀ k : Bus B, k ∉ Finset.image e Finset.univ →
        embedMatrix e ρ₂ k k • terminalPT ctx (Matrix.single k k 1) = 0 := by
      intro k hk
      have hk' : k ∉ Set.range e := by
        intro ⟨q, hq⟩; exact hk (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
      rw [embedMatrix_off_range e ρ₂ k k (Or.inl hk'), zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
      (fun k _ hk => hOut k hk), Finset.sum_image (fun q1 _ q2 _ h => e.injective h),
      Fin.sum_univ_two, embedMatrix_image, embedMatrix_image]
  rw [hDiagSum, embedMatrix_trace_H_eq H hH hDiag e ρ₂, edgeCouplingPT, smul_smul]
  have hNormNe : (Complex.normSq (H (e 0) (e 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hEdge).ne'
  congr 1
  congr 1
  field_simp [hNormNe]

/-- **Exact Phase-Edge PPT ↔ Discriminant Criterion:**
For any Strict B2 phase edge `e` (`H (e 0) (e 1) ≠ 0`), full `2 × 2` PSD edge positivity
`∀ ρ₂ ⪰ 0, terminalPT ctx (embedMatrix e ρ₂) ⪰ 0` holds if and only if
`D_{e 0} ⪰ 0`, `D_{e 1} ⪰ 0`, and every vector `y` satisfies the discriminant bound
`(yᴴ C_e y).re² ≤ (yᴴ D_{e 0} y).re * (|H_{e 0, e 1}|² * (yᴴ D_{e 1} y).re)`. -/
theorem strictB2_edge_ppt_iff_discriminant (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0) :
    (∀ ρ₂ : QMat, ρ₂.PosSemidef → (terminalPT ctx (embedMatrix e ρ₂)).PosSemidef) ↔
      (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).PosSemidef ∧
      (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).PosSemidef ∧
      ∀ y : Path → ℂ,
        ((star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re) ^ 2 ≤
          (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).mulVec y).re *
          (Complex.normSq (H (e 0) (e 1)) *
            (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).mulVec y).re) := by
  have hDiH : (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian (e 0))
  have hDjH : (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).IsHermitian :=
    terminalPT_isHermitian ctx _ (single_diag_isHermitian (e 1))
  have hCH : (edgeCouplingPT ctx H (e 0) (e 1)).IsHermitian :=
    edgeCouplingPT_isHermitian ctx H hH hNe (e 0) (e 1)
  have hNormPos : 0 < Complex.normSq (H (e 0) (e 1)) := Complex.normSq_pos.mpr hEdge
  constructor
  · intro hAll
    have hE0 : (Matrix.single (0 : Qubit) 0 (1 : ℂ) : QMat).PosSemidef := by
      have hEq : (Matrix.single (0 : Qubit) 0 (1 : ℂ) : QMat) =
          Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply]
      rw [hEq]
      exact Matrix.posSemidef_vecMulVec_self_star ![1, 0]
    have hE1 : (Matrix.single (1 : Qubit) 1 (1 : ℂ) : QMat).PosSemidef := by
      have hEq : (Matrix.single (1 : Qubit) 1 (1 : ℂ) : QMat) =
          Matrix.vecMulVec ![0, 1] (star ![0, 1]) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply]
      rw [hEq]
      exact Matrix.posSemidef_vecMulVec_self_star ![0, 1]
    have hD0 : (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).PosSemidef := by
      have h := hAll _ hE0
      rw [embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge] at h
      simpa using h
    have hD1 : (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).PosSemidef := by
      have h := hAll _ hE1
      rw [embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge] at h
      simpa using h
    refine ⟨hD0, hD1, fun y => ?_⟩
    have hQuad : ∀ a b : ℝ,
        0 ≤ a * a * (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).mulVec y).re +
          2 * a * b * (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re +
          b * b * (Complex.normSq (H (e 0) (e 1)) *
            (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).mulVec y).re) := by
      intro a b
      let v : Qubit → ℂ := ![((a : ℂ)), ((b : ℂ) * star (H (e 0) (e 1)))]
      let ρ₂ : QMat := Matrix.vecMulVec v (star v)
      have hρ₂ : ρ₂.PosSemidef := by
        simpa [ρ₂, Matrix.posSemidef_iff_dotProduct_mulVec] using Matrix.posSemidef_vecMulVec_self_star v
      have hPos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hAll ρ₂ hρ₂)).2 y
      rw [embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge ρ₂] at hPos
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul] at hPos
      have hρ00 : ρ₂ 0 0 = ((a * a : ℝ) : ℂ) := by
        simp [ρ₂, v]
      have hρ11 : ρ₂ 1 1 = ((b * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) := by
        change ((b : ℂ) * star (H (e 0) (e 1))) * star ((b : ℂ) * star (H (e 0) (e 1))) = _
        rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
        push_cast
        have hNM : (starRingEnd ℂ) (H (e 0) (e 1)) * H (e 0) (e 1) =
            (Complex.normSq (H (e 0) (e 1)) : ℂ) := by rw [mul_comm, Complex.mul_conj]
        calc
          (b : ℂ) * (starRingEnd ℂ) (H (e 0) (e 1)) * ((b : ℂ) * H (e 0) (e 1))
              = (b : ℂ) * (b : ℂ) * ((starRingEnd ℂ) (H (e 0) (e 1)) * H (e 0) (e 1)) := by ring
          _ = _ := by rw [hNM]
      have hρMix : H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1 =
          ((2 * a * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) := by
        change H (e 0) (e 1) * (((b : ℂ) * star (H (e 0) (e 1))) * star (a : ℂ)) +
            star (H (e 0) (e 1)) * ((a : ℂ) * star ((b : ℂ) * star (H (e 0) (e 1)))) = _
        rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast
        have hNM : H (e 0) (e 1) * (starRingEnd ℂ) (H (e 0) (e 1)) =
            (Complex.normSq (H (e 0) (e 1)) : ℂ) := Complex.mul_conj _
        have hMN : (starRingEnd ℂ) (H (e 0) (e 1)) * H (e 0) (e 1) =
            (Complex.normSq (H (e 0) (e 1)) : ℂ) := by rw [mul_comm, Complex.mul_conj]
        calc
          H (e 0) (e 1) * ((b : ℂ) * (starRingEnd ℂ) (H (e 0) (e 1)) * (a : ℂ)) +
              (starRingEnd ℂ) (H (e 0) (e 1)) * ((a : ℂ) * ((b : ℂ) * H (e 0) (e 1)))
              = (a : ℂ) * (b : ℂ) * (H (e 0) (e 1) * (starRingEnd ℂ) (H (e 0) (e 1))) +
                (a : ℂ) * (b : ℂ) * ((starRingEnd ℂ) (H (e 0) (e 1)) * H (e 0) (e 1)) := by ring
          _ = _ := by rw [hNM, hMN]; ring
      rw [hρ00, hρ11, hρMix] at hPos
      have hDiv : ((2 * a * b * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) /
          (Complex.normSq (H (e 0) (e 1)) : ℂ) = ((2 * a * b : ℝ) : ℂ) := by
        have hNz : (Complex.normSq (H (e 0) (e 1)) : ℂ) ≠ 0 := by exact_mod_cast hNormPos.ne'
        push_cast
        field_simp [hNz]
      rw [hDiv] at hPos
      have hRe := (Complex.le_def.mp hPos).1
      simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hRe
      linarith
    have hDisc := (real_quadratic_nonneg_discriminant hQuad).2.2
    linarith [sq (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re]
  · rintro ⟨hD0, hD1, hDisc⟩ ρ₂ hρ₂
    have hHermEmb : (embedMatrix e ρ₂).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext a b
      by_cases ha : a ∈ Set.range e
      · obtain ⟨p, rfl⟩ := ha
        by_cases hb : b ∈ Set.range e
        · obtain ⟨q, rfl⟩ := hb
          simp only [Matrix.conjTranspose_apply, embedMatrix_image]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρ₂.isHermitian.eq p) q
        · simp only [Matrix.conjTranspose_apply,
            embedMatrix_off_range e ρ₂ b (e p) (Or.inl hb),
            embedMatrix_off_range e ρ₂ (e p) b (Or.inr hb), star_zero]
      · simp only [Matrix.conjTranspose_apply,
          embedMatrix_off_range e ρ₂ b a (Or.inr ha),
          embedMatrix_off_range e ρ₂ a b (Or.inl ha), star_zero]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨terminalPT_isHermitian ctx _ hHermEmb, fun y => ?_⟩
    rw [embedMatrix_terminalPT_eq ctx H hH hDiag hNe hKer e hEdge ρ₂]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have hρ00_nonneg : 0 ≤ (ρ₂ 0 0).re ∧ (ρ₂ 0 0).im = 0 := by
      have h := Complex.le_def.mp (show (0 : ℂ) ≤ ρ₂ 0 0 from hρ₂.diag_nonneg)
      exact ⟨h.1, h.2.symm⟩
    have hρ11_nonneg : 0 ≤ (ρ₂ 1 1).re ∧ (ρ₂ 1 1).im = 0 := by
      have h := Complex.le_def.mp (show (0 : ℂ) ≤ ρ₂ 1 1 from hρ₂.diag_nonneg)
      exact ⟨h.1, h.2.symm⟩
    have hρ10 : ρ₂ 1 0 = star (ρ₂ 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hρ₂.isHermitian.eq 1) 0).symm
    have hρ00_eq : ρ₂ 0 0 = ((ρ₂ 0 0).re : ℂ) := Complex.ext rfl hρ00_nonneg.2
    have hρ11_eq : ρ₂ 1 1 = ((ρ₂ 1 1).re : ℂ) := Complex.ext rfl hρ11_nonneg.2
    -- Cauchy–Schwarz on `2 × 2` PSD `ρ₂`: `|ρ₂ 0 1|² ≤ ρ₂ 0 0 * ρ₂ 1 1`
    have hρCS : Complex.normSq (ρ₂ 0 1) ≤ (ρ₂ 0 0).re * (ρ₂ 1 1).re := by
      have hQuadρ : ∀ a b : ℝ,
          0 ≤ a * a * (ρ₂ 0 0).re + 2 * a * b * (Complex.normSq (ρ₂ 0 1)) +
            b * b * (Complex.normSq (ρ₂ 0 1) * (ρ₂ 1 1).re) := by
        intro a b
        let w : Qubit → ℂ := ![((a : ℂ) * ρ₂ 0 1), ((b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ))]
        have hw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ₂).2 w
        have hEval : star w ⬝ᵥ ρ₂.mulVec w =
            ((a * a * Complex.normSq (ρ₂ 0 1) * (ρ₂ 0 0).re +
              2 * a * b * Complex.normSq (ρ₂ 0 1) * Complex.normSq (ρ₂ 0 1) +
              b * b * Complex.normSq (ρ₂ 0 1) * Complex.normSq (ρ₂ 0 1) * (ρ₂ 1 1).re : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, w,
            Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.star_def, map_mul, Complex.conj_ofReal]
          rw [hρ00_eq, hρ11_eq, hρ10]
          simp only [Complex.ofReal_re]
          have hNM : (starRingEnd ℂ) (ρ₂ 0 1) * ρ₂ 0 1 = (Complex.normSq (ρ₂ 0 1) : ℂ) := by
            rw [mul_comm, Complex.mul_conj]
          push_cast
          calc
            (a : ℂ) * (starRingEnd ℂ) (ρ₂ 0 1) *
                (((ρ₂ 0 0).re : ℂ) * ((a : ℂ) * ρ₂ 0 1) +
                  ρ₂ 0 1 * ((b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ))) +
              (b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ) *
                (star (ρ₂ 0 1) * ((a : ℂ) * ρ₂ 0 1) +
                  ((ρ₂ 1 1).re : ℂ) * ((b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ)))
                = ((a : ℂ) * (a : ℂ) * ((ρ₂ 0 0).re : ℂ)) * ((starRingEnd ℂ) (ρ₂ 0 1) * ρ₂ 0 1) +
                  (2 * (a : ℂ) * (b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ)) *
                    ((starRingEnd ℂ) (ρ₂ 0 1) * ρ₂ 0 1) +
                  (b : ℂ) * (b : ℂ) * (Complex.normSq (ρ₂ 0 1) : ℂ) *
                    (Complex.normSq (ρ₂ 0 1) : ℂ) * ((ρ₂ 1 1).re : ℂ) := by
                  simp only [Complex.star_def]; ring
            _ = _ := by rw [hNM]; ring
        by_cases h01 : ρ₂ 0 1 = 0
        · simp [h01, mul_nonneg (mul_self_nonneg a) hρ00_nonneg.1]
        · have hNpos : 0 < Complex.normSq (ρ₂ 0 1) := Complex.normSq_pos.mpr h01
          rw [hEval] at hw
          have hRe := (Complex.le_def.mp hw).1
          simp only [Complex.zero_re, Complex.ofReal_re] at hRe
          have hFact : a * a * Complex.normSq (ρ₂ 0 1) * (ρ₂ 0 0).re +
              2 * a * b * Complex.normSq (ρ₂ 0 1) * Complex.normSq (ρ₂ 0 1) +
              b * b * Complex.normSq (ρ₂ 0 1) * Complex.normSq (ρ₂ 0 1) * (ρ₂ 1 1).re =
              Complex.normSq (ρ₂ 0 1) *
                (a * a * (ρ₂ 0 0).re + 2 * a * b * Complex.normSq (ρ₂ 0 1) +
                  b * b * (Complex.normSq (ρ₂ 0 1) * (ρ₂ 1 1).re)) := by ring
          rw [hFact] at hRe
          exact nonneg_of_mul_nonneg_right hRe hNpos
      by_cases h01 : ρ₂ 0 1 = 0
      · simp [h01, mul_nonneg hρ00_nonneg.1 hρ11_nonneg.1]
      · have hNpos : 0 < Complex.normSq (ρ₂ 0 1) := Complex.normSq_pos.mpr h01
        have hD := (real_quadratic_nonneg_discriminant hQuadρ).2.2
        have hFact : Complex.normSq (ρ₂ 0 1) * Complex.normSq (ρ₂ 0 1) ≤
            Complex.normSq (ρ₂ 0 1) * ((ρ₂ 0 0).re * (ρ₂ 1 1).re) := by linarith
        exact le_of_mul_le_mul_left hFact hNpos
    -- Rewrite the Hermitian quadratic form as a pure real number and bound using `hDisc` + `hρCS`!
    let r0 : ℝ := (ρ₂ 0 0).re
    let r1 : ℝ := (ρ₂ 1 1).re
    let h2 : ℝ := Complex.normSq (H (e 0) (e 1))
    let q01 : ℝ := Complex.normSq (ρ₂ 0 1)
    let d0 : ℝ := (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).mulVec y).re
    let d1 : ℝ := (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).mulVec y).re
    let c0 : ℝ := (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re
    let m : ℝ := 2 * (star (H (e 0) (e 1)) * ρ₂ 0 1).re
    have hr0 : 0 ≤ r0 := hρ00_nonneg.1
    have hr1 : 0 ≤ r1 := hρ11_nonneg.1
    have hh2 : 0 < h2 := hNormPos
    have hq01 : 0 ≤ q01 := Complex.normSq_nonneg _
    have hqCS : q01 ≤ r0 * r1 := hρCS
    have hd0 : 0 ≤ d0 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hD0).2 y)).1
    have hd1 : 0 ≤ d1 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hD1).2 y)).1
    have hMixEq : H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1 = (m : ℂ) := by
      have hConj : H (e 0) (e 1) * ρ₂ 1 0 = star (star (H (e 0) (e 1)) * ρ₂ 0 1) := by
        rw [star_mul', star_star, hρ10, mul_comm]
      rw [hConj, add_comm]
      apply Complex.ext
      · simp only [m, Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.star_def, Complex.conj_im]; ring
    have hExpr : ρ₂ 0 0 * (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).mulVec y) +
        ρ₂ 1 1 * (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).mulVec y) +
        (H (e 0) (e 1) * ρ₂ 1 0 + star (H (e 0) (e 1)) * ρ₂ 0 1) /
          (Complex.normSq (H (e 0) (e 1)) : ℂ) *
          (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y) =
        ((r0 * d0 + r1 * d1 + (m / h2) * c0 : ℝ) : ℂ) := by
      rw [hρ00_eq, hρ11_eq, hMixEq, ← hermitian_quadForm_real _ hDiH y,
        ← hermitian_quadForm_real _ hDjH y, ← hermitian_quadForm_real _ hCH y]
      push_cast
      rfl
    rw [hExpr, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have hmSq : m ^ 2 ≤ 4 * h2 * q01 := by
      have h1 : ((star (H (e 0) (e 1)) * ρ₂ 0 1).re) ^ 2 ≤
          Complex.normSq (star (H (e 0) (e 1)) * ρ₂ 0 1) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (star (H (e 0) (e 1)) * ρ₂ 0 1).im]
      rw [map_mul, Complex.star_def, Complex.normSq_conj] at h1
      have h1' : ((star (H (e 0) (e 1)) * ρ₂ 0 1).re) ^ 2 ≤ h2 * q01 := by
        simpa only [Complex.star_def] using h1
      dsimp only [m]
      nlinarith
    have hC_bound : c0 ^ 2 ≤ d0 * (h2 * d1) := hDisc y
    have hNonneg4 : 0 ≤ 4 * h2 * q01 :=
      mul_nonneg (mul_nonneg (by norm_num) hh2.le) hq01
    have hProd : m ^ 2 * c0 ^ 2 ≤ (4 * h2 * q01) * (d0 * (h2 * d1)) :=
      mul_le_mul hmSq hC_bound (sq_nonneg c0) hNonneg4
    have hFactorNonneg : 0 ≤ 4 * h2 ^ 2 * d0 * d1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg h2)) hd0) hd1
    have hProd2 : q01 * (4 * h2 ^ 2 * d0 * d1) ≤ (r0 * r1) * (4 * h2 ^ 2 * d0 * d1) :=
      mul_le_mul_of_nonneg_right hqCS hFactorNonneg
    have hEq4a : (4 * h2 * q01) * (d0 * (h2 * d1)) = q01 * (4 * h2 ^ 2 * d0 * d1) := by ring
    have hEq4b : (r0 * r1) * (4 * h2 ^ 2 * d0 * d1) = h2 ^ 2 * (4 * (r0 * d0) * (r1 * d1)) := by ring
    have hMC : m ^ 2 * c0 ^ 2 ≤ h2 ^ 2 * (4 * (r0 * d0) * (r1 * d1)) := by
      calc
        m ^ 2 * c0 ^ 2 ≤ (4 * h2 * q01) * (d0 * (h2 * d1)) := hProd
        _ = q01 * (4 * h2 ^ 2 * d0 * d1) := hEq4a
        _ ≤ (r0 * r1) * (4 * h2 ^ 2 * d0 * d1) := hProd2
        _ = h2 ^ 2 * (4 * (r0 * d0) * (r1 * d1)) := hEq4b
    have hTermSq : ((m / h2) * c0) ^ 2 ≤ 4 * (r0 * d0) * (r1 * d1) := by
      have hDivEq : ((m / h2) * c0) ^ 2 = (m ^ 2 * c0 ^ 2) / h2 ^ 2 := by
        field_simp [hh2.ne']
      rw [hDivEq, div_le_iff₀ (sq_pos_of_pos hh2), mul_comm (4 * (r0 * d0) * (r1 * d1)) (h2 ^ 2)]
      exact hMC
    have hSumNonneg : 0 ≤ r0 * d0 + r1 * d1 := add_nonneg (mul_nonneg hr0 hd0) (mul_nonneg hr1 hd1)
    have hAMGM : 4 * (r0 * d0) * (r1 * d1) ≤ (r0 * d0 + r1 * d1) ^ 2 :=
      four_mul_le_sq_add (r0 * d0) (r1 * d1)
    exact add_nonneg_of_sq_le_sq hSumNonneg (le_trans hTermSq hAMGM)

/-- **Skew-Hermitian Edge-Gram Implies Full `2 × 2` PSD Phase-Edge PPT:**
Any skew-Hermitian `S` (`Sᴴ = -S`) with `skewEdgeGram ctx H (e 0) (e 1) S ⪰ 0` certifies
`(terminalPT ctx (embedMatrix e ρ₂)).PosSemidef` for EVERY `2 × 2` PSD matrix `ρ₂ ⪰ 0`. -/
theorem strictB2_edge_ppt_of_skewGram (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0)
    (S : CMatrix Path Path) (hS : Sᴴ = -S)
    (hG : (skewEdgeGram ctx H (e 0) (e 1) S).PosSemidef) :
    ∀ ρ₂ : QMat, ρ₂.PosSemidef → (terminalPT ctx (embedMatrix e ρ₂)).PosSemidef := by
  rw [strictB2_edge_ppt_iff_discriminant ctx H hH hDiag hNe hKer e hEdge]
  have hD0 : (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).PosSemidef := by
    simpa using strictB2_edge_real_pencil_posSemidef_of_skewGram ctx H hH hNe (e 0) (e 1) S hS hG 1 0
  have hD1 : (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).PosSemidef := by
    have h := strictB2_edge_real_pencil_posSemidef_of_skewGram ctx H hH hNe (e 0) (e 1) S hS hG 0 1
    have hPos : 0 < Complex.normSq (H (e 0) (e 1)) := Complex.normSq_pos.mpr hEdge
    have hInv : (0 : ℂ) ≤ (((Complex.normSq (H (e 0) (e 1)))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.le_def]; simp [inv_nonneg.mpr hPos.le]
    have hScaled := h.smul hInv
    have hEq : (((Complex.normSq (H (e 0) (e 1)))⁻¹ : ℝ) : ℂ) •
        (((0 * 0 : ℝ) : ℂ) • terminalPT ctx (Matrix.single (e 0) (e 0) 1) +
          ((2 * 0 * 1 : ℝ) : ℂ) • edgeCouplingPT ctx H (e 0) (e 1) +
          ((1 * 1 * Complex.normSq (H (e 0) (e 1)) : ℝ) : ℂ) •
            terminalPT ctx (Matrix.single (e 1) (e 1) 1)) =
        terminalPT ctx (Matrix.single (e 1) (e 1) 1) := by
      simp only [mul_zero, zero_mul, one_mul, Complex.ofReal_zero, zero_smul, zero_add, smul_smul]
      have hCancel : (((Complex.normSq (H (e 0) (e 1)))⁻¹ : ℝ) : ℂ) *
          (Complex.normSq (H (e 0) (e 1)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hPos.ne', Complex.ofReal_one]
      rw [hCancel, one_smul]
    rwa [hEq] at hScaled
  refine ⟨hD0, hD1, fun y => ?_⟩
  have hQuad : ∀ a b : ℝ,
      0 ≤ a * a * (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 0) (e 0) 1)).mulVec y).re +
        2 * a * b * (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re +
        b * b * (Complex.normSq (H (e 0) (e 1)) *
          (star y ⬝ᵥ (terminalPT ctx (Matrix.single (e 1) (e 1) 1)).mulVec y).re) := by
    intro a b
    have hP := strictB2_edge_real_pencil_posSemidef_of_skewGram ctx H hH hNe (e 0) (e 1) S hS hG a b
    have hy := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 y
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hy
    have hRe := (Complex.le_def.mp hy).1
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hRe
    simpa [mul_assoc] using hRe
  have hDisc := (real_quadratic_nonneg_discriminant hQuad).2.2
  linarith [sq (star y ⬝ᵥ (edgeCouplingPT ctx H (e 0) (e 1)).mulVec y).re]

/-- **Full-Cone Native PPT from Singleton Positivity + Skew-Hermitian Edge Grams:**
Directly supplies `strictB2_matching_full_cone_ppt_of_components` across all finite nonempty buses `B`
and arbitrary native PSD mediator inputs `ρ ⪰ 0`. -/
theorem strictB2_matching_full_cone_ppt_of_skewGram (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hSing : ∀ i : Bus B, (∀ j, H i j = 0) → (terminalPT ctx (Matrix.single i i 1)).PosSemidef)
    (hGram : ∀ (i j : Bus B), H i j ≠ 0 →
      ∃ S : CMatrix Path Path, Sᴴ = -S ∧ (skewEdgeGram ctx H i j S).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  refine strictB2_matching_full_cone_ppt_of_components ctx H hH hDiag hKer hSmall hSing ?_ ρ hρ
  intro e hEdge
  obtain ⟨S, hS, hG⟩ := hGram (e 0) (e 1) hEdge
  exact strictB2_edge_ppt_of_skewGram ctx H hH hDiag hNe hKer e hEdge S hS hG

/-- **Literal Headline `.quantum` GIE Exclusion via Skew-Hermitian Edge-Gram Return Bridge:**
Whenever an `EquatorialTiltedMatchingContext` supplies singleton PT positivity and a skew-Hermitian
component Gram certificate `[[D_i, C+S], [C-S, |h|² D_j]] ⪰ 0` on each phase edge, the literal
model `m` fails the positive GIE threshold at `1/100 ± 1/1000` via `not_gie_of_ppt_return`. -/
theorem quantum_strict_b2_r3_eq_tilted_not_gie_of_skewGram
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (word : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word → localCircuit word = ctx.T →
        (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ i : Bus (Fin rest), (∀ j, h.H i j = 0) →
            (terminalPT ctx (Matrix.single i i 1)).PosSemidef) ∧
          (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
            ∃ S : CMatrix Path Path, Sᴴ = -S ∧ (skewEdgeGram ctx h.H i j S).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hSing, hGram⟩ := hBranch rest hrest e ctx word hLayout hω hCirc hT hWord
  apply not_gie_of_ppt_return m
  rw [← hOut]
  exact strictB2_matching_full_cone_ppt_of_skewGram ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel h.small hSing hGram _ (m.point.mediator.reindex e).positive

/-! ## Section 2: Literal-Domain `PureChoiA` Branch Closures (Active Equatorial Alice Included!) -/

/-- Any `EquatorialTiltedMatchingContext ctx` whose admitted Alice gates satisfy `IsPureChoiA h.H`
(even when Alice is active!) directly populates `MatchingRayData ctx` with `lamA = -1` and
`pureB := eq_tilted_localB_pureChoi`. -/
private def matchingRayDataOfPureChoiA {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g) : MatchingRayData ctx :=
  MatchingRayData.mk h.H h.hermitian h.diagonal_zero h.nonzero h.small h.kernel
    (-1) h.lamB (by norm_num) h.hhiB.ne
    (fun Y => by rw [h.sliceA]; simp [← sub_eq_add_neg, sub_eq_zero])
    h.sliceB hPureA
    (fun g hg => r3_tilted_isPureChoiA ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
      (fun X => (swap_kernel ctx X).trans (h.kernel X))
      h.lamB h.hloB.le h.hhiB h.hloB.ne' h.sliceB g hg)

/-- **Active-Equatorial `PureChoiA` Unique Same-Order Edge Exclusion:**
Even when Alice is active (non-diagonal mediator orbit), if every admitted Alice gate satisfies
`IsPureChoiA h.H` and `H` has a unique same-order phase edge, no local terminal word exists. -/
theorem eq_tilted_pureChoiA_same_order_one_edge_impossible
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (hOne : h.edgeCount = 1)
    (hSame : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 = j.1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False := by
  obtain ⟨c, u, v, he, hC, hOnly⟩ := unique_edge_data h hOne
  exact same_order_one_edge_impossible ctx (matchingRayDataOfPureChoiA h hPureA)
    (EdgeData.mk c u v (fun eq => he (eq ▸ h.diagonal_zero u)) he hC hOnly)
    (hSame u v he) word hWord hT

/-- **Active `PureChoiA` Alice Letters Move Matching Components at `3 ≤ edgeCount` (Zero `lamA ≠ -1`):**
On any `EquatorialTiltedMatchingContext` with `3 ≤ h.edgeCount`, every active `PureChoiA` Alice
letter `g` preserves the matching component partition (`MovesMatchingComponents h.hermitian g`). -/
private theorem eq_tilted_pureChoiA_active_letter_moves_components
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 3 ≤ h.edgeCount)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g) :
    MovesMatchingComponents h.hermitian g := by
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR : g * gᴴ = 1 := mul_eq_one_comm.mp hL
  have hActAdj : ¬ HasDiagonalMediatorOrbit gᴴ := by
    intro hDiagAdj
    apply hAct
    -- `HasDiagonalMediatorOrbit gᴴ` implies `gᴴ` is monomial on `≥ 2` edges, hence so is `g = (gᴴ)ᴴ`!
    obtain ⟨u, v, x, y, he, hf, hDiff⟩ :
        ∃ u v x y : Bus B, h.H u v ≠ 0 ∧ h.H x y ≠ 0 ∧
          compOf h.H h.hermitian u ≠ compOf h.H h.hermitian x := by
      have hTwo : 2 ≤ h.edgeCount := by omega
      obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < h.edgeCount)
      have hc1' : (compSet h.H h.hermitian c1).card = 2 := (Finset.mem_filter.mp hc1).2
      have hc2' : (compSet h.H h.hermitian c2).card = 2 := (Finset.mem_filter.mp hc2).2
      rcases small_component_vertices h.H h.hermitian c1 (h.small c1) with ⟨i, hi⟩ | ⟨u, v, _, huv, hS1⟩
      · rw [hi, Finset.card_singleton] at hc1'; omega
      rcases small_component_vertices h.H h.hermitian c2 (h.small c2) with ⟨i, hi⟩ | ⟨x, y, _, hxy, hS2⟩
      · rw [hi, Finset.card_singleton] at hc2'; omega
      have hu : compOf h.H h.hermitian u = c1 :=
        (Finset.mem_filter.mp (show u ∈ compSet h.H h.hermitian c1 by rw [hS1]; simp)).2
      have hx : compOf h.H h.hermitian x = c2 :=
        (Finset.mem_filter.mp (show x ∈ compSet h.H h.hermitian c2 by rw [hS2]; simp)).2
      exact ⟨u, v, x, y, huv, hxy, by rw [hu, hx]; exact hne⟩
    have hMonoAdj := siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel u v x y he hf hDiff gᴴ hgAdj hDiagAdj
    obtain ⟨π, U, _, hForm⟩ := monomial_columns_of_empty_split gᴴ (by simpa using hR) hMonoAdj
    -- `g (a1, m) (b1, i) = star (gᴴ (b1, i) (a1, m)) = 0` unless `i = π m`!
    intro O a b i j hij
    have hgZero (a1 b1 : Qubit) (m k : Bus B) (hmk : k ≠ π m) : g (a1, m) (b1, k) = 0 := by
      have h1 : gᴴ (b1, k) (a1, m) = 0 := by rw [hForm b1 k a1 m, if_neg hmk]
      have h2 : g (a1, m) (b1, k) = star (gᴴ (b1, k) (a1, m)) := by
        simp [Matrix.conjTranspose_apply]
      rw [h2, h1, star_zero]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases him : i = π m
    · have hjm : j ≠ π m := fun eq => hij (him.trans eq.symm)
      have hR0 : ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (p, m) (b, j) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hmr : m = r
        · subst r; simp [hgZero q b m j hjm]
        · simp [hmr]
      rw [hR0, mul_zero]
    · have hL0 : gᴴ (a, i) (p, m) = 0 := by rw [hForm a i p m, if_neg him]
      rw [hL0, zero_mul]
  intro c
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨i, hSet⟩ | ⟨u, v, huv, _, hSet⟩
  · -- Singleton component `{i}`: `1 < 3 ≤ edgeCount` gives a 1-element destination `{m}`,
    -- which MUST itself be a singleton of `H` (otherwise `gᴴ` maps its 2-edge component back onto `{i}`!).
    obtain ⟨T, hTcard, hMove⟩ := r3_pure_choi_coordinate_destination ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel h.small g hg (hPureA g hg)
      (compSet h.H h.hermitian c) (cut_of_component h.hermitian c)
      (by rw [hSet, Finset.card_singleton]; change 1 < h.edgeCount; omega)
    have hT1 : T.card = 1 := hTcard.trans (by rw [hSet, Finset.card_singleton])
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hT1
    let d := compOf h.H h.hermitian m
    have hm_mem : m ∈ compSet h.H h.hermitian d := by simp [compSet, d]
    have hd_card : (compSet h.H h.hermitian d).card = 1 := by
      by_contra hne1
      have hd2 : (compSet h.H h.hermitian d).card = 2 := by
        have hpos : 0 < (compSet h.H h.hermitian d).card := Finset.card_pos.mpr ⟨m, hm_mem⟩
        have hle := h.small d
        omega
      obtain ⟨c', hc'2, hBack⟩ := r3_active_pure_choi_edge_destination ctx h.H h.hermitian
        h.diagonal_zero h.nonzero h.kernel h.small hCount gᴴ hgAdj
        (hPureA gᴴ hgAdj) (by simpa using hPureA g hg) hActAdj d hd2
      -- Conjugating `hMove` by `gᴴ` gives `siteSupport {i} = gᴴ * siteSupport {m} * g`,
      -- and `{m} ⊆ compSet d`, so `siteSupport {i} ≤ siteSupport (compSet c')` ⇒ `i ∈ compSet c'`!
      have hBack' : gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj {m}) * g =
          (1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c) := by
        calc
          gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj {m}) * g
              = gᴴ * (g * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c)) * gᴴ) * g := by
                rw [hMove]
          _ = (gᴴ * g) * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c)) * (gᴴ * g) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hL, Matrix.one_mul, Matrix.mul_one]
      -- Multiply `hBack` on the right by `siteSupport {i}`? Easier: trace of `P_{c'} * P_{c} = P_c`!
      have hSub : ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian d)) *
          ((1 : QMat) ⊗ₖ mediatorSupportProj {m}) = (1 : QMat) ⊗ₖ mediatorSupportProj {m} := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1
        ext x y
        simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst y
          by_cases hxm : x ∈ ({m} : Finset (Bus B))
          · have hx : x = m := Finset.mem_singleton.mp hxm
            subst x
            simp [hm_mem]
          · simp [hxm]
        · simp [hxy]
      have hProd : ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c')) *
          ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c)) =
          (1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c) := by
        calc
          ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c')) *
              ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c))
              = (gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian d)) * g) *
                  (gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj {m}) * g) := by
                rw [← hBack', ← (by simpa using hBack :
                  gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian d)) * g =
                    (1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian c'))]
          _ = gᴴ * (((1 : QMat) ⊗ₖ mediatorSupportProj (compSet h.H h.hermitian d)) *
                ((g * gᴴ) * ((1 : QMat) ⊗ₖ mediatorSupportProj {m}))) * g := by
                simp only [Matrix.mul_assoc]
          _ = gᴴ * ((1 : QMat) ⊗ₖ mediatorSupportProj {m}) * g := by
                rw [hR, Matrix.one_mul, hSub]
          _ = _ := hBack'
      have hEntry := congrFun (congrFun hProd (0, i)) (0, i)
      have hiC : i ∈ compSet h.H h.hermitian c := by rw [hSet]; simp
      simp only [← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, mediatorSupportProj, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, hiC, ↓reduceIte, mul_one] at hEntry
      have hiC' : i ∈ compSet h.H h.hermitian c' := by
        by_contra hni
        simp [hni] at hEntry
      have hEqComp : c' = c := by
        have h1 : compOf h.H h.hermitian i = c := (Finset.mem_filter.mp hiC).2
        have h2 : compOf h.H h.hermitian i = c' := (Finset.mem_filter.mp hiC').2
        exact h2.symm.trans h1
      rw [hEqComp, hSet, Finset.card_singleton] at hc'2
      omega
    have hdSet : compSet h.H h.hermitian d = {m} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hm_mem, fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd_card
        rw [hy] at hx hm_mem
        exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hm_mem).symm⟩)
    refine ⟨d, by rw [hd_card, hSet, Finset.card_singleton], ?_⟩
    simpa only [siteSupport, hdSet] using hMove
  · -- Edge component `{u, v}` (`card = 2`): directly discharged by `r3_active_pure_choi_edge_destination`!
    have hc2 : (compSet h.H h.hermitian c).card = 2 := by rw [hSet, Finset.card_pair huv]
    obtain ⟨d, hd2, hMove⟩ := r3_active_pure_choi_edge_destination ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel h.small hCount g hg (hPureA g hg)
      (hPureA gᴴ hgAdj) hAct c hc2
    exact ⟨d, hd2.trans hc2.symm, by simpa only [siteSupport] using hMove⟩

/-- **`3 ≤ edgeCount` + `PureChoiA` + Active Bob Exclusion (Active OR Inactive Alice!):**
On any `EquatorialTiltedMatchingContext` with `3 ≤ h.edgeCount`, `IsPureChoiA` on Alice, and an
active tilted Bob alphabet, EVERY letter in `word` moves matching components, forcing diagonal
terminal populations and contradicting strict phase `H ≠ 0`. -/
theorem eq_tilted_pureChoiA_ge3_activeB_impossible
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 3 ≤ h.edgeCount)
    (hPureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g)
    (hActB : ∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False := by
  obtain ⟨kB, hkB, hActB'⟩ := hActB
  have hkB' : localLiftA kB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx kB).mpr hkB
  have hKern' := fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  obtain ⟨u, v, x, y, he, hf, hDiff⟩ :
      ∃ u v x y : Bus B, h.H u v ≠ 0 ∧ h.H x y ≠ 0 ∧
        compOf h.H h.hermitian u ≠ compOf h.H h.hermitian x := by
    obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < h.edgeCount)
    have hc1' : (compSet h.H h.hermitian c1).card = 2 := (Finset.mem_filter.mp hc1).2
    have hc2' : (compSet h.H h.hermitian c2).card = 2 := (Finset.mem_filter.mp hc2).2
    rcases small_component_vertices h.H h.hermitian c1 (h.small c1) with ⟨i, hi⟩ | ⟨u, v, _, huv, hS1⟩
    · rw [hi, Finset.card_singleton] at hc1'; omega
    rcases small_component_vertices h.H h.hermitian c2 (h.small c2) with ⟨i, hi⟩ | ⟨x, y, _, hxy, hS2⟩
    · rw [hi, Finset.card_singleton] at hc2'; omega
    have hu : compOf h.H h.hermitian u = c1 :=
      (Finset.mem_filter.mp (show u ∈ compSet h.H h.hermitian c1 by rw [hS1]; simp)).2
    have hx : compOf h.H h.hermitian x = c2 :=
      (Finset.mem_filter.mp (show x ∈ compSet h.H h.hermitian c2 by rw [hS2]; simp)).2
    exact ⟨u, v, x, y, huv, hxy, by rw [hu, hx]; exact hne⟩
  have hMove : ∀ l ∈ word, match l with
      | .siteA g => MovesMatchingComponents h.hermitian g
      | .siteB g => MovesMatchingComponents h.hermitian g := by
    intro l hl
    have hMem := hWord l hl
    cases l with
    | siteA g =>
      by_cases hDiag : HasDiagonalMediatorOrbit g
      · have hOpp : localLiftB g ∈ ctx.swap.G := by
          apply (liftA_mem_swap_iff ctx.swap g).mp
          simpa only [hSwap] using hMem
        exact monomial_moves_components_of_opposite_tilt ctx.swap h.H h.hermitian
          h.diagonal_zero h.nonzero hKern' h.lamB h.hloB h.hhiB h.sliceB kB g hkB' hOpp hActB'
          (siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero
            h.kernel u v x y he hf hDiff g hMem hDiag)
      · exact eq_tilted_pureChoiA_active_letter_moves_components ctx h hCount hPureA g hMem hDiag
    | siteB g =>
      have hg := (liftA_mem_swap_iff ctx g).mpr hMem
      exact tilted_moves_components_of_active_alphabet ctx.swap h.H h.hermitian
        h.diagonal_zero h.nonzero hKern' h.small hCount h.lamB h.hloB h.hhiB
        h.sliceB kB g hkB' hActB' hg
  have hWordMem : localCircuit word ∈ ctx.G := by
    rw [hT]; exact ctx.hT_mem
  have hPop := two_moved_edges_force_diagonal_populations ctx h.H h.hermitian
    h.diagonal_zero h.nonzero h.kernel (by change 2 ≤ h.edgeCount; omega)
    (localCircuit word) hWordMem
    (word_moves_whole_supports h.hermitian word hMove)
  rw [hT] at hPop
  obtain ⟨m, i, j, hij, hRead⟩ :=
    r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
  exact hRead (hPop m i j hij)

/-- **Literal `.quantum` GIE Exclusion for Active-Equatorial `PureChoiA` Unique Same-Order Edge:** -/
theorem quantum_strict_b2_r3_eq_tilted_pureChoiA_same_order_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g) ∧
          h.edgeCount = 1 ∧ (∀ i j, h.H i j ≠ 0 → i.1 = j.1)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, _⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hPureA, hOne, hSame⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  exact (eq_tilted_pureChoiA_same_order_one_edge_impossible ctx h hPureA hOne hSame word hWord hT).elim

/-- **Literal `.quantum` GIE Exclusion for `3 ≤ edgeCount` + `PureChoiA` + Active Bob:** -/
theorem quantum_strict_b2_r3_eq_tilted_pureChoiA_ge3_activeB_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          3 ≤ h.edgeCount ∧
          (∀ g, localLiftA g ∈ ctx.G → IsPureChoiA h.H g) ∧
          (∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, _⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, hCount, hPureA, hActB⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  exact (eq_tilted_pureChoiA_ge3_activeB_impossible ctx h hCount hPureA hActB word hWord hT).elim

/-! ## Section 3: Non-`PureChoiA` Clock-Order Dichotomy & Off-Phase `Z_mat²` Matching Rigidity -/

private theorem pauliZ_sq : pauliZ * pauliZ = (1 : QMat) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem clock_same_and_cross_Z_contradiction (ctx : QuantumContext B)
    (c : Qubit) (w1 w2 : ℂ)
    (hSame : (ctx.LA c)ᴴ * pauliZ * ctx.LA c = w1 • pauliZ)
    (hCross : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w2 • pauliZ) : False := by
  have hU0L : (ctx.LA 0)ᴴ * ctx.LA 0 = 1 := (ctx.hLA_unit 0).1
  have hU0R : ctx.LA 0 * (ctx.LA 0)ᴴ = 1 := mul_eq_one_comm.mp hU0L
  have hU1L : (ctx.LA 1)ᴴ * ctx.LA 1 = 1 := (ctx.hLA_unit 1).1
  have hU1R : ctx.LA 1 * (ctx.LA 1)ᴴ = 1 := mul_eq_one_comm.mp hU1L
  have hCross' : pauliZ * ctx.LA 1 = w2 • (ctx.LA 0 * pauliZ) := by
    calc
      pauliZ * ctx.LA 1 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * (pauliZ * ctx.LA 1) := by
        rw [hU0R, Matrix.one_mul]
      _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
      _ = w2 • (ctx.LA 0 * pauliZ) := by rw [hCross, Matrix.mul_smul]
  have hZ1 : ctx.LA 1 = w2 • (pauliZ * ctx.LA 0 * pauliZ) := by
    calc
      ctx.LA 1 = (pauliZ * pauliZ) * ctx.LA 1 := by rw [pauliZ_sq, Matrix.one_mul]
      _ = pauliZ * (pauliZ * ctx.LA 1) := by rw [Matrix.mul_assoc]
      _ = w2 • (pauliZ * ctx.LA 0 * pauliZ) := by
        rw [hCross', Matrix.mul_smul, Matrix.mul_assoc]
  fin_cases c
  · have hSame0 : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = w1 • pauliZ := hSame
    have hZ0 : pauliZ * ctx.LA 0 * pauliZ = w1 • ctx.LA 0 := by
      calc
        pauliZ * ctx.LA 0 * pauliZ
            = (ctx.LA 0 * (ctx.LA 0)ᴴ) * pauliZ * ctx.LA 0 * pauliZ := by
              rw [hU0R, Matrix.one_mul]
        _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * pauliZ := by
              simp only [Matrix.mul_assoc]
        _ = w1 • (ctx.LA 0 * (pauliZ * pauliZ)) := by
              rw [hSame0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = w1 • ctx.LA 0 := by rw [pauliZ_sq, Matrix.mul_one]
    have hProp : ctx.LA 1 = (w2 * w1) • ctx.LA 0 := by
      rw [hZ1, hZ0, smul_smul]
    have hWne : w2 * w1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hProp
      have h10 := hU1L
      rw [hProp, Matrix.conjTranspose_zero, Matrix.zero_mul] at h10
      exact zero_ne_one (congrFun (congrFun h10 0) 0)
    have hProp0 : ctx.LA 0 = (w2 * w1)⁻¹ • ctx.LA 1 := by
      rw [hProp, smul_smul, inv_mul_cancel₀ hWne, one_smul]
    exact ctx.hTO_not_prop.1 (w2 * w1)⁻¹ hProp0
  · have hSame1 : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = w1 • pauliZ := hSame
    have hZ1self : pauliZ * ctx.LA 1 * pauliZ = w1 • ctx.LA 1 := by
      calc
        pauliZ * ctx.LA 1 * pauliZ
            = (ctx.LA 1 * (ctx.LA 1)ᴴ) * pauliZ * ctx.LA 1 * pauliZ := by
              rw [hU1R, Matrix.one_mul]
        _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 1) * pauliZ := by
              simp only [Matrix.mul_assoc]
        _ = w1 • (ctx.LA 1 * (pauliZ * pauliZ)) := by
              rw [hSame1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = w1 • ctx.LA 1 := by rw [pauliZ_sq, Matrix.mul_one]
    have hCrossRev : (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 = star w2 • pauliZ := by
      have hH := congrArg Matrix.conjTranspose hCross
      have hPZ : pauliZᴴ = pauliZ := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, hPZ, Matrix.mul_assoc] using hH
    have hZ0 : ctx.LA 0 = star w2 • (pauliZ * ctx.LA 1 * pauliZ) := by
      have hStep : pauliZ * ctx.LA 0 = star w2 • (ctx.LA 1 * pauliZ) := by
        calc
          pauliZ * ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * (pauliZ * ctx.LA 0) := by
            rw [hU1R, Matrix.one_mul]
          _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * pauliZ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
          _ = star w2 • (ctx.LA 1 * pauliZ) := by rw [hCrossRev, Matrix.mul_smul]
      calc
        ctx.LA 0 = (pauliZ * pauliZ) * ctx.LA 0 := by rw [pauliZ_sq, Matrix.one_mul]
        _ = pauliZ * (pauliZ * ctx.LA 0) := by rw [Matrix.mul_assoc]
        _ = star w2 • (pauliZ * ctx.LA 1 * pauliZ) := by
          rw [hStep, Matrix.mul_smul, Matrix.mul_assoc]
    have hProp : ctx.LA 0 = (star w2 * w1) • ctx.LA 1 := by
      rw [hZ0, hZ1self, smul_smul]
    exact ctx.hTO_not_prop.1 (star w2 * w1) hProp

/-- **No Mixed-Order Off-Phase Alice `Z`-Blocks (Literal-Domain Law A):**
In ANY `EquatorialTiltedMatchingContext ctx`, it is impossible to simultaneously have a nonzero
same-order off-phase Alice Heisenberg block and a nonzero cross-order off-phase Alice Heisenberg
block (even on two different admitted Alice gates `g₁, g₂`!). -/
theorem eq_tilted_localA_no_mixed_order_off_phase (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (O₁ O₂ : QMat)
    (i₁ j₁ : Bus B) (hij₁ : i₁ ≠ j₁) (hOff₁ : h.H i₁ j₁ = 0) (hSame₁ : i₁.1 = j₁.1)
    (hNz₁ : (fun a b : Qubit =>
      (g₁ᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g₁) (a, i₁) (b, j₁)) ≠ (0 : QMat))
    (i₂ j₂ : Bus B) (hij₂ : i₂ ≠ j₂) (hOff₂ : h.H i₂ j₂ = 0) (hCross₂ : i₂.1 ≠ j₂.1)
    (hNz₂ : (fun a b : Qubit =>
      (g₂ᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g₂) (a, i₂) (b, j₂)) ≠ (0 : QMat)) :
    False := by
  obtain ⟨w₁, hw₁⟩ :=
    (eq_tilted_localA_off_phase_clock_transport ctx h g₁ hg₁ O₁ i₁ j₁ hij₁ hOff₁).resolve_left hNz₁
  obtain ⟨w₂, hw₂⟩ :=
    (eq_tilted_localA_off_phase_clock_transport ctx h g₂ hg₂ O₂ i₂ j₂ hij₂ hOff₂).resolve_left hNz₂
  rw [← hSame₁] at hw₁
  have hQ01 : (i₂.1 = 0 ∧ j₂.1 = 1) ∨ (i₂.1 = 1 ∧ j₂.1 = 0) := by
    have hQubit (q : Qubit) : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hQubit i₂.1 with hi | hi <;> rcases hQubit j₂.1 with hj | hj <;> simp_all
  rcases hQ01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
  · rw [hi0, hj1] at hw₂
    exact clock_same_and_cross_Z_contradiction ctx i₁.1 w₁ w₂ hw₁ hw₂
  · rw [hi1, hj0] at hw₂
    have hH := congrArg Matrix.conjTranspose hw₂
    have hPZ : pauliZᴴ = pauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
    have hw₂' : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = star w₂ • pauliZ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, hPZ, Matrix.mul_assoc] using hH
    exact clock_same_and_cross_Z_contradiction ctx i₁.1 w₁ (star w₂) hw₁ hw₂'

/-- **Exhaustive 3-Way Literal-Domain Off-Phase Order Dichotomy (Law A Corollary):**
Every `EquatorialTiltedMatchingContext ctx` satisfies one of three mutually exclusive regimes:
1. **Zero Off-Phase Alice Blocks:** every admitted Alice gate has zero Heisenberg block on every
   off-phase pair `(i, j)` (`i ≠ j, H i j = 0`); OR
2. **Pure Same-Order Off-Phase:** zero cross-order off-phase Alice blocks exist anywhere in `ctx.G`,
   and some physical order `c` satisfies `(ctx.LA c)ᴴ * pauliZ * ctx.LA c = w • pauliZ`; OR
3. **Pure Cross-Order Off-Phase:** zero same-order off-phase Alice blocks exist anywhere in `ctx.G`,
   and `(ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ`. -/
theorem eq_tilted_localA_off_phase_order_dichotomy (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    (∀ (g : SiteGate B), localLiftA g ∈ ctx.G → ∀ (O : QMat) (i j : Bus B),
        i ≠ j → h.H i j = 0 →
        (fun a b : Qubit =>
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0) ∨
    ((∀ (g : SiteGate B), localLiftA g ∈ ctx.G → ∀ (O : QMat) (i j : Bus B),
        i ≠ j → h.H i j = 0 → i.1 ≠ j.1 →
        (fun a b : Qubit =>
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0) ∧
      ∃ (c : Qubit) (w : ℂ), (ctx.LA c)ᴴ * pauliZ * ctx.LA c = w • pauliZ) ∨
    ((∀ (g : SiteGate B), localLiftA g ∈ ctx.G → ∀ (O : QMat) (i j : Bus B),
        i ≠ j → h.H i j = 0 → i.1 = j.1 →
        (fun a b : Qubit =>
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0) ∧
      ∃ (w : ℂ), (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 = w • pauliZ) := by
  by_cases hAll : ∀ (g : SiteGate B), localLiftA g ∈ ctx.G → ∀ (O : QMat) (i j : Bus B),
      i ≠ j → h.H i j = 0 →
      (fun a b : Qubit =>
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j)) = 0
  · exact Or.inl hAll
  · push_neg at hAll
    obtain ⟨g, hg, O, i, j, hij, hOff, hNz⟩ := hAll
    by_cases hOrd : i.1 = j.1
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · intro g₂ hg₂ O₂ i₂ j₂ hij₂ hOff₂ hCross₂
        by_contra hNz₂
        exact eq_tilted_localA_no_mixed_order_off_phase ctx h g g₂ hg hg₂ O O₂
          i j hij hOff hOrd hNz i₂ j₂ hij₂ hOff₂ hCross₂ hNz₂
      · obtain ⟨w, hw⟩ :=
          (eq_tilted_localA_off_phase_clock_transport ctx h g hg O i j hij hOff).resolve_left hNz
        exact ⟨i.1, w, by simpa only [← hOrd] using hw⟩
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · intro g₁ hg₁ O₁ i₁ j₁ hij₁ hOff₁ hSame₁
        by_contra hNz₁
        exact eq_tilted_localA_no_mixed_order_off_phase ctx h g₁ g hg₁ hg O₁ O
          i₁ j₁ hij₁ hOff₁ hSame₁ hNz₁ i j hij hOff hOrd hNz
      · obtain ⟨w, hw⟩ :=
          (eq_tilted_localA_off_phase_clock_transport ctx h g hg O i j hij hOff).resolve_left hNz
        have hQ01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
          have hQubit (q : Qubit) : q = 0 ∨ q = 1 := by fin_cases q <;> simp
          rcases hQubit i.1 with hi | hi <;> rcases hQubit j.1 with hj | hj <;> simp_all
        rcases hQ01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
        · rw [hi0, hj1] at hw; exact ⟨w, hw⟩
        · rw [hi1, hj0] at hw
          have hH := congrArg Matrix.conjTranspose hw
          have hPZ : pauliZᴴ = pauliZ := by
            ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
          exact ⟨star w, by simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_smul, hPZ, Matrix.mul_assoc] using hH⟩

/-- The mediator-space `Z_A`-difference matrix `Z_mat(g, O) := (1/2) • (P_{00} - P_{11})`
of an Alice Heisenberg pullback `P = gᴴ (O ⊗ₖ I) g`. -/
def localAHeisenbergZPart (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  fun i j => ((2 : ℂ)⁻¹) * (P (0, i) (0, j) - P (1, i) (1, j))

omit [Nonempty B] in
private theorem matching_mul_off_phase_zero
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (A Bmat : CMatrix (Bus B) (Bus B))
    (hA : ∀ i j, i ≠ j → H i j = 0 → A i j = 0)
    (hB : ∀ i j, i ≠ j → H i j = 0 → Bmat i j = 0)
    (i j : Bus B) (hij : i ≠ j) (hOff : H i j = 0) :
    (A * Bmat) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i = k
  · subst k; rw [hB i j hij hOff, mul_zero]
  · by_cases hkj : k = j
    · subst k; rw [hA i j hij hOff, zero_mul]
    · by_cases hHik : H i k = 0
      · rw [hA i k hik hHik, zero_mul]
      · by_cases hHkj : H k j = 0
        · rw [hB k j hkj hHkj, mul_zero]
        · exfalso
          let c := compOf H hH i
          have hiM : i ∈ compSet H hH c := by simp [compSet, c]
          have hkM : k ∈ compSet H hH c := by
            have := (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hik, hHik⟩)
            simp [compSet, c, this.symm]
          have hjM : j ∈ compSet H hH c := by
            have h1 := (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hik, hHik⟩)
            have h2 := (compOf_eq_iff H hH k j).mpr (Relation.ReflTransGen.single ⟨hkj, hHkj⟩)
            simp [compSet, c, (h1.trans h2).symm]
          have hSub : ({i, k, j} : Finset (Bus B)) ⊆ compSet H hH c := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hCard3 : ({i, k, j} : Finset (Bus B)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hkj]
            simp [hik, hij]
          have hLe := Finset.card_le_card hSub
          rw [hCard3] at hLe
          have hSm := hSmall c
          omega

/-- **Matching-Component Block-Diagonality of `Z_mat(g, O)²` (Literal-Domain Law B):**
For EVERY admitted Alice gate `g` (`localLiftA g ∈ ctx.G`) and EVERY involution `O` (`O * O = 1`,
e.g. Pauli `X, Y, Z`), the square of the off-phase `Z`-block matrix `localAHeisenbergZPart g O`
vanishes identically on every off-phase pair `(i, j)` (`i ≠ j, H i j = 0`). -/
theorem eq_tilted_localA_Z_part_sq_block_diagonal (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (hO2 : O * O = 1)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    (localAHeisenbergZPart g O * localAHeisenbergZPart g O) i j = 0 := by
  let P : SiteGate B := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  have hP2 : P * P = 1 := by
    have hK : (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hO2, Matrix.mul_one, Matrix.one_kronecker_one]
    calc
      P * P = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          ((g * gᴴ) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * g := by
        simp only [P, Matrix.mul_assoc]
      _ = gᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by rw [hgR, Matrix.one_mul]
      _ = gᴴ * g := by rw [hK, Matrix.mul_one]
      _ = 1 := hgU
  let A : CMatrix (Bus B) (Bus B) := fun r s => ((2 : ℂ)⁻¹) * (P (0, r) (0, s) + P (1, r) (1, s))
  let N01 : CMatrix (Bus B) (Bus B) := fun r s => P (0, r) (1, s)
  let N10 : CMatrix (Bus B) (Bus B) := fun r s => P (1, r) (0, s)
  let Zmat : CMatrix (Bus B) (Bus B) := fun r s => ((2 : ℂ)⁻¹) * (P (0, r) (0, s) - P (1, r) (1, s))
  obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg O
  have hA_off : ∀ r s, r ≠ s → h.H r s = 0 → A r s = 0 := by
    intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h00 := congrFun (congrFun hz 0) 0
    have h11 := congrFun (congrFun hz 1) 1
    simp only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h11
    change ((2 : ℂ)⁻¹) * ((gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (0, r) (0, s) +
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (1, r) (1, s)) = 0
    rw [h00, h11]; ring
  have hN01_off : ∀ r s, r ≠ s → h.H r s = 0 → N01 r s = 0 := by
    intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h01 := congrFun (congrFun hz 0) 1
    simpa only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero] using h01
  have hN10_off : ∀ r s, r ≠ s → h.H r s = 0 → N10 r s = 0 := by
    intro r s hrs hHrs
    obtain ⟨z, hz⟩ := hC r s hrs
    have h10 := congrFun (congrFun hz 1) 0
    simpa only [hHrs, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul, pauliZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero] using h10
  have h00 : (P * P) (0, i) (0, j) = 0 := by
    rw [hP2, Matrix.one_apply_ne (fun eq => hij (congrArg Prod.snd eq))]
  have h11 : (P * P) (1, i) (1, j) = 0 := by
    rw [hP2, Matrix.one_apply_ne (fun eq => hij (congrArg Prod.snd eq))]
  have hId : (P * P) (0, i) (0, j) + (P * P) (1, i) (1, j) =
      2 * (A * A) i j + 2 * (Zmat * Zmat) i j + (N01 * N10) i j + (N10 * N01) i j := by
    have hSumGen (Q : SiteGate B) :
        (Q * Q) (0, i) (0, j) + (Q * Q) (1, i) (1, j) =
          ∑ k : Bus B,
            (Q (0, i) (0, k) * Q (0, k) (0, j) + Q (0, i) (1, k) * Q (1, k) (0, j) +
             Q (1, i) (0, k) * Q (0, k) (1, j) + Q (1, i) (1, k) * Q (1, k) (1, j)) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hSumGen P]
    simp only [Matrix.mul_apply, A, Zmat, N01, N10, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h00, h11, zero_add] at hId
  have hAA : (A * A) i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small A A hA_off hA_off i j hij hOff
  have h0110 : (N01 * N10) i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small N01 N10 hN01_off hN10_off i j hij hOff
  have h1001 : (N10 * N01) i j = 0 :=
    matching_mul_off_phase_zero h.H h.hermitian h.small N10 N01 hN10_off hN01_off i j hij hOff
  rw [hAA, h0110, h1001] at hId
  have h2Z : (2 : ℂ) * (Zmat * Zmat) i j = 0 := by linear_combination -hId
  exact (mul_eq_zero.mp h2Z).resolve_left (by norm_num)

/-! ## Section 4: Scalar Reached-Sign Half-Support Rigidity -/

/-- **Scalar Reached-Sign Half-Support Rigidity:**
Under a scalar reached comparison `K * ω = ε • ω` (`ε ∈ {±1}`), all phase edges of `H` lie inside
a single reached-sign half `{i | f i = s₀}`, AND every terminal population effect `E_k` on the
opposite output order (`ε * sgn(k.1) = -s₀`) is strictly diagonal and supported on `{i | f i = -s₀}`. -/
theorem eq_tilted_single_matter_sign_phase_one_half (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKω : K * ctx.ω.matrix = ε • ctx.ω.matrix) :
    ∃ s₀ : ℂ, (s₀ = 1 ∨ s₀ = -1) ∧
      (∀ i j : Bus B, h.H i j ≠ 0 → f i = s₀ ∧ f j = s₀) ∧
      (∀ (k : Bus B), (ε * (if k.1 = 0 then (1 : ℂ) else -1)) = -s₀ →
        (∀ i j : Bus B, i ≠ j → compressedEffect ctx.ω.matrix ctx.T k i j = 0) ∧
        (∀ i : Bus B, f i = s₀ → compressedEffect ctx.ω.matrix ctx.T k i i = 0)) := by
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hEdgeSign := strict_phase_reached_sign_constant_on_edges ctx h.H h.kernel f hf hConj
  obtain ⟨u₀, v₀, hH0⟩ : ∃ i j : Bus B, h.H i j ≠ 0 := by
    by_contra hc; push_neg at hc; exact h.nonzero (Matrix.ext hc)
  refine ⟨f u₀, hf u₀, ?_, ?_⟩
  · intro i j hij
    have hfi : f i = f u₀ := by
      by_contra hne
      have hOpp : f i = -f u₀ := by
        rcases hf i with h1 | h1 <;> rcases hf u₀ with h2 | h2 <;> simp_all
      have hPlus : ∃ a b, h.H a b ≠ 0 ∧ f a = 1 ∧ f b = 1 := by
        rcases hf u₀ with h2 | h2
        · exact ⟨u₀, v₀, hH0, h2, (hEdgeSign u₀ v₀ hH0).symm.trans h2⟩
        · have hfi1 : f i = 1 := by rw [hOpp, h2]; norm_num
          exact ⟨i, j, hij, hfi1, (hEdgeSign i j hij).symm.trans hfi1⟩
      have hMinus : ∃ a b, h.H a b ≠ 0 ∧ f a = -1 ∧ f b = -1 := by
        rcases hf u₀ with h2 | h2
        · have hfi1 : f i = -1 := by rw [hOpp, h2]
          exact ⟨i, j, hij, hfi1, (hEdgeSign i j hij).symm.trans hfi1⟩
        · exact ⟨u₀, v₀, hH0, h2, (hEdgeSign u₀ v₀ hH0).symm.trans h2⟩
      exact strict_phase_not_single_matter_sign ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel K f hWeighted hPlus hMinus ε hε hKω
    exact ⟨hfi, (hEdgeSign i j hij).symm.trans hfi⟩
  · intro k hkOpp
    have hSign := reached_population_single_matter_sign ctx K f ε hε hKω hWeighted k
    rw [hkOpp] at hSign
    have hS0ne : f u₀ ≠ 0 := by rcases hf u₀ with h1 | h1 <;> norm_num [h1]
    have hTwoS0 : (2 : ℂ) * f u₀ ≠ 0 := mul_ne_zero (by norm_num) hS0ne
    refine ⟨?_, ?_⟩
    · intro i j hij
      obtain ⟨d, c, hE⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
        h.nonzero h.kernel ctx.T ctx.hT_mem k
      have hEntry := congrFun (congrFun hSign u₀) v₀
      have huv : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
      have hv0 : f v₀ = f u₀ := (hEdgeSign u₀ v₀ hH0).symm
      simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hE, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ huv, zero_add, hv0] at hEntry
      have hc0 : (c : ℂ) = 0 := by
        have hEq : ((2 : ℂ) * f u₀) * ((c : ℂ) * h.H u₀ v₀) = 0 := by linear_combination hEntry
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hTwoS0)).resolve_right hH0
      rw [hE, hc0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]
    · intro i hfi
      have hEntry := congrFun (congrFun hSign i) i
      simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hfi] at hEntry
      have hEq : ((2 : ℂ) * f u₀) * compressedEffect ctx.ω.matrix ctx.T k i i = 0 := by
        linear_combination hEntry
      exact (mul_eq_zero.mp hEq).resolve_left hTwoS0

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
