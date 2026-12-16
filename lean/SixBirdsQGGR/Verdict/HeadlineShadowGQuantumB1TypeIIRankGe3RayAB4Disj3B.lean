import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Disj3A
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Disj2
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3Ray2
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayB2Step
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Shared2

/-!
# Diagonal B1 Type II — `ColRayAB4` Disjoint-Pair Partner Elimination Completion (`RayAB4Disj3B`)

Completes Duty 1's external partner elimination on `TypeIICell_RankGe3 ctx` (`dim ker(ω) ≤ 1`):
1. `rank_ge3_half_orth_false`: Universal spectral-trace bound on `dim ker(ω) ≤ 1`:
   no two unit vectors `x, y : Path → ℂ` with `⟨x|ω|x⟩ = 1/2` and `⟨y|ω|y⟩ = 1/2` satisfy `⟨x|ω|y⟩ = 0`.
2. `frob_norm_sq_*` & `col_rank1_not_sole_or_rayA2_stepA`: Frobenius-norm-squared elimination (`1` vs `2` or `4`)
   ruling out `ColSole` and `ColRayA2` via `colSole_stepA` and `colRayA2_stepA`, and upgrading `ColRayB2`
   via `colRayB2_stepA` directly to `RowRayAB4 (localLiftA g * W) k0`.
3. `colHalfMergeB_k0_pairA_with_ab4_false`: Kills `k0_h` of `ColHalfMergeB W q` paired with `r a0 b0` of
   `ColRayAB4 W m` (or with `l0_h`/`l1_h`), using `typeII_M01_quad_re_pos`, `typeII_M01_det_ne_zero`,
   `ab4_row_pairA_split`, and the `det(redB) > 0 ⟹ r_0 < 1/2` vs `1/(2√2)` obstruction.
4. `ab4_disj_pairA_partner_row_or_out`: For EVERY `Disjoint PairA` row `r a0 b0` of `ColRayAB4 W m`
   paired with `r'` into `{k0, k1}`, either `RowRayAB4 W r'` or `RowRayAB4 (localLiftA g * W) k0`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3RayAB4Disj3B

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

private lemma quad_block_contract (A ω B : CMatrix Path Path) (uA uB vA vB : Qubit → ℂ) :
    ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uA c1) * star (uB d1) * (A * ω * Bᴴ) (c1, d1) (c2, d2) * vA c2 * vB d2 =
    ∑ p1 : Path, ∑ p2 : Path, ω p1 p2 *
      (∑ c1 : Qubit, ∑ d1 : Qubit, star (uA c1) * star (uB d1) * A (c1, d1) p1) *
      (∑ c2 : Qubit, ∑ d2 : Qubit, star (B (c2, d2) p2) * vA c2 * vB d2) := by
  let f1 : Path → ℂ := fun p1 => ∑ c1 : Qubit, ∑ d1 : Qubit, star (uA c1) * star (uB d1) * A (c1, d1) p1
  let f2 : Path → ℂ := fun p2 => ∑ c2 : Qubit, ∑ d2 : Qubit, star (B (c2, d2) p2) * vA c2 * vB d2
  have hL : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uA c1) * star (uB d1) * (A * ω * Bᴴ) (c1, d1) (c2, d2) * vA c2 * vB d2 =
      ∑ q1 : Path, ∑ q2 : Path, star (uA q1.1) * star (uB q1.2) * (A * ω * Bᴴ) q1 q2 * vA q2.1 * vB q2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hL]
  change ∑ q1 : Path, ∑ q2 : Path, star (uA q1.1) * star (uB q1.2) * (A * ω * Bᴴ) q1 q2 * vA q2.1 * vB q2.2 =
      ∑ p1 : Path, ∑ p2 : Path, ω p1 p2 * f1 p1 * f2 p2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ q1 : Path, ∑ q2 : Path, ∑ p2 : Path, ∑ p1 : Path,
        star (uA q1.1) * star (uB q1.2) * (A q1 p1 * ω p1 p2 * star (B q2 p2)) * vA q2.1 * vB q2.2
      = ∑ q1 : Path, ∑ q2 : Path, ∑ p1 : Path, ∑ p2 : Path,
        ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) := by
          refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
    _ = ∑ p1 : Path, ∑ q1 : Path, ∑ q2 : Path, ∑ p2 : Path,
        ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) := by
          have h1 : ∀ q1 : Path,
              ∑ q2 : Path, ∑ p1 : Path, ∑ p2 : Path,
                ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) =
              ∑ p1 : Path, ∑ q2 : Path, ∑ p2 : Path,
                ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
    _ = ∑ p1 : Path, ∑ p2 : Path, ∑ q1 : Path, ∑ q2 : Path,
        ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          have h2 : ∀ q1 : Path,
              ∑ q2 : Path, ∑ p2 : Path,
                ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) =
              ∑ p2 : Path, ∑ q2 : Path,
                ω p1 p2 * (star (uA q1.1) * star (uB q1.2) * A q1 p1) * (star (B q2 p2) * vA q2.1 * vB q2.2) :=
            fun _ => Finset.sum_comm
          simp_rw [h2]; exact Finset.sum_comm
    _ = ∑ p1 : Path, ∑ p2 : Path, ω p1 p2 * f1 p1 * f2 p2 := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
          dsimp only [f1, f2]
          rw [← Fintype.sum_prod_type (fun q1 : Path => star (uA q1.1) * star (uB q1.2) * A q1 p1),
              ← Fintype.sum_prod_type (fun q2 : Path => star (B q2 p2) * vA q2.1 * vB q2.2)]
          rw [Finset.mul_sum (a := ω p1 p2), Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.mul_sum]

private lemma quad_block_contract_B (A ω B : CMatrix Path Path) (a1 a2 : Qubit) (w1 w2 : Qubit → ℂ) :
    ∑ d1 : Qubit, ∑ d2 : Qubit,
      star (w1 d1) * (A * ω * Bᴴ) (a1, d1) (a2, d2) * w2 d2 =
    ∑ p1 : Path, ∑ p2 : Path, ω p1 p2 *
      (∑ d1 : Qubit, star (w1 d1) * A (a1, d1) p1) *
      (∑ d2 : Qubit, star (B (a2, d2) p2) * w2 d2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ p2 : Path, ∑ p1 : Path,
        star (w1 d1) * (A (a1, d1) p1 * ω p1 p2 * star (B (a2, d2) p2)) * w2 d2
      = ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ p1 : Path, ∑ p2 : Path,
        ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
    _ = ∑ p1 : Path, ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ p2 : Path,
        ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) := by
          have h1 : ∀ d1 : Qubit,
              ∑ d2 : Qubit, ∑ p1 : Path, ∑ p2 : Path,
                ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) =
              ∑ p1 : Path, ∑ d2 : Qubit, ∑ p2 : Path,
                ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
    _ = ∑ p1 : Path, ∑ p2 : Path, ∑ d1 : Qubit, ∑ d2 : Qubit,
        ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          have h2 : ∀ d1 : Qubit,
              ∑ d2 : Qubit, ∑ p2 : Path,
                ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) =
              ∑ p2 : Path, ∑ d2 : Qubit,
                ω p1 p2 * (star (w1 d1) * A (a1, d1) p1) * (star (B (a2, d2) p2) * w2 d2) :=
            fun _ => Finset.sum_comm
          simp_rw [h2]; exact Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => Finset.sum_comm

private lemma quad_vec_R_pull (R : CMatrix Qubit Path) (ω : CMatrix Path Path) (u v : Qubit → ℂ) :
    ∑ p1 : Path, ∑ p2 : Path, star (Rᴴ.mulVec u p1) * ω p1 p2 * Rᴴ.mulVec v p2 =
    ∑ d1 : Qubit, ∑ d2 : Qubit, star (u d1) * (R * ω * Rᴴ) d1 d2 * v d2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  calc ∑ p1 : Path, ∑ p2 : Path, ∑ d2 : Qubit, ∑ d1 : Qubit,
        R d1 p1 * star (u d1) * ω p1 p2 * (star (R d2 p2) * v d2)
      = ∑ p1 : Path, ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ p2 : Path,
        R d1 p1 * star (u d1) * ω p1 p2 * (star (R d2 p2) * v d2) := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          have h1 : ∀ p2 : Path,
              ∑ d2 : Qubit, ∑ d1 : Qubit, R d1 p1 * star (u d1) * ω p1 p2 * (star (R d2 p2) * v d2) =
              ∑ d1 : Qubit, ∑ d2 : Qubit, R d1 p1 * star (u d1) * ω p1 p2 * (star (R d2 p2) * v d2) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ p2 : Path, ∑ p1 : Path,
        star (u d1) * (R d1 p1 * ω p1 p2 * star (R d2 p2)) * v d2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by ring

private lemma adj_rank1_mulVec_pull (F : Path → ℂ) (ψ : Path → ℂ) (ω B : CMatrix Path Path)
    (v : Path → ℂ) (p1 : Path) :
    ((Matrix.of fun q p => F q * star (ψ p))ᴴ * ω * B).mulVec v p1 =
    (∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (F q1) * ω q1 q2 * B q2 p2 * v p2) * ψ p1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_mul', star_star, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun q1 _ => by ring

private lemma adj_hmb_mulVec_pull_vec (uA : Qubit → ℂ) (α : ℂ) (R0 : CMatrix Qubit Path)
    (γ : ℂ) (v_out wB : Qubit → ℂ) (ω : CMatrix Path Path) (p : Path) :
    ((Matrix.of fun (q p' : Path) => uA q.1 * α * R0 q.2 p')ᴴ).mulVec
      (ω.mulVec (fun q2 => γ * v_out q2.1 * wB q2.2)) p =
    (star α * γ) * R0ᴴ.mulVec (fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uA c1) * ω (c1, d1) (c2, d2) * v_out c2 * wB d2) p := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  calc ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uA c1 * α * R0 d1 p) * (ω (c1, d1) (c2, d2) * (γ * v_out c2 * wB d2))
      = ∑ d1 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uA c1 * α * R0 d1 p) * (ω (c1, d1) (c2, d2) * (γ * v_out c2 * wB d2)) := Finset.sum_comm
    _ = ∑ d1 : Qubit, ∑ c1 : Qubit, ∑ d2 : Qubit, ∑ c2 : Qubit,
        star (uA c1 * α * R0 d1 p) * (ω (c1, d1) (c2, d2) * (γ * v_out c2 * wB d2)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit,
        star (uA c1 * α * R0 d1 p) * (ω (c1, d1) (c2, d2) * (γ * v_out c2 * wB d2)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ =>
          Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by simp only [star_mul']; ring

private lemma adj_hmb_mulVec_pull (uA : Qubit → ℂ) (α : ℂ) (R0 : CMatrix Qubit Path)
    (γ : ℂ) (v_out wB : Qubit → ℂ) (ψ_row : Path → ℂ) (ω : CMatrix Path Path)
    (hψ : ∑ p : Path, star (ψ_row p) * ψ_row p = 1) (p : Path) :
    ((Matrix.of fun (q p' : Path) => uA q.1 * α * R0 q.2 p')ᴴ * ω *
      (Matrix.of fun (q p' : Path) => γ * v_out q.1 * wB q.2 * star (ψ_row p'))).mulVec ψ_row p =
    (star α * γ) * R0ᴴ.mulVec (fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uA c1) * ω (c1, d1) (c2, d2) * v_out c2 * wB d2) p := by
  have hMid : (Matrix.of fun (q p' : Path) => γ * v_out q.1 * wB q.2 * star (ψ_row p')).mulVec ψ_row =
      fun q2 => γ * v_out q2.1 * wB q2.2 := by
    ext ⟨c2, d2⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hStep : ∀ p2 : Path, γ * v_out c2 * wB d2 * star (ψ_row p2) * ψ_row p2 =
        (γ * v_out c2 * wB d2) * (star (ψ_row p2) * ψ_row p2) := fun _ => by ring
    simp_rw [hStep, ← Finset.mul_sum, hψ, mul_one]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMid]
  exact adj_hmb_mulVec_pull_vec uA α R0 γ v_out wB ω p

private lemma adj_hmb_entry_pull (s1 s2 : Qubit) (α γ : ℂ) (R0 : CMatrix Qubit Path)
    (wB : Qubit → ℂ) (ψ2 : Path → ℂ) (ω : CMatrix Path Path) (p1 p2 : Path) :
    ((Matrix.of fun (q p' : Path) => uY s1 q.1 * α * R0 q.2 p')ᴴ * ω *
      (Matrix.of fun (q p' : Path) => γ * uY s2 q.1 * wB q.2 * star (ψ2 p'))) p1 p2 =
    star α * γ * R0ᴴ.mulVec ((omegaBlockB ω s1 s2).mulVec wB) p1 * star (ψ2 p2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    omegaBlockB, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc ∑ c2 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit, ∑ d1 : Qubit,
        star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2))
      = ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit,
        star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) := by
          have h1 : ∀ c2 d2 : Qubit, ∑ c1 : Qubit, ∑ d1 : Qubit,
              star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) =
            ∑ d1 : Qubit, ∑ c1 : Qubit,
              star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) :=
            fun _ _ => Finset.sum_comm
          simp_rw [h1]
          have h2 : ∀ c2 : Qubit, ∑ d2 : Qubit, ∑ d1 : Qubit, ∑ c1 : Qubit,
              star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) =
            ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit,
              star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) :=
            fun _ => Finset.sum_comm
          simp_rw [h2]; exact Finset.sum_comm
    _ = ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit,
        star (uY s1 c1 * α * R0 d1 p1) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * wB d2 * star (ψ2 p2)) := by
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ =>
            Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by simp only [star_mul']; ring

private lemma adj_rank1_entry_pull (s1 s2 : Qubit) (α γ : ℂ) (vB1 vB2 : Qubit → ℂ)
    (ψ1 ψ2 : Path → ℂ) (ω : CMatrix Path Path) (p1 p2 : Path) :
    ((Matrix.of fun (q p' : Path) => α * uY s1 q.1 * vB1 q.2 * star (ψ1 p'))ᴴ * ω *
      (Matrix.of fun (q p' : Path) => γ * uY s2 q.1 * vB2 q.2 * star (ψ2 p'))) p1 p2 =
    (star α * γ * (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB1 d1) * omegaBlockB ω s1 s2 d1 d2 * vB2 d2)) *
      ψ1 p1 * star (ψ2 p2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, omegaBlockB,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  calc ∑ c2 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit, ∑ d1 : Qubit,
        star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2))
      = ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit,
        star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) := by
          have h1 : ∀ c2 d2 : Qubit, ∑ c1 : Qubit, ∑ d1 : Qubit,
              star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) =
            ∑ d1 : Qubit, ∑ c1 : Qubit,
              star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) :=
            fun _ _ => Finset.sum_comm
          simp_rw [h1]
          have h2 : ∀ c2 : Qubit, ∑ d2 : Qubit, ∑ d1 : Qubit, ∑ c1 : Qubit,
              star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) =
            ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit,
              star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) :=
            fun _ => Finset.sum_comm
          simp_rw [h2]; exact Finset.sum_comm
    _ = ∑ d1 : Qubit, ∑ d2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit,
        star (α * uY s1 c1 * vB1 d1 * star (ψ1 p1)) * ω (c1, d1) (c2, d2) * (γ * uY s2 c2 * vB2 d2 * star (ψ2 p2)) := by
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ =>
            Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by simp only [star_mul', star_star]; ring

private lemma omega_cauchy_schwarz_quarter {ctx : QuantumContext B} {u v : Path → ℂ}
    (hu : ∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * u p2 = (4 : ℂ)⁻¹)
    (hv : ∑ p1 : Path, ∑ p2 : Path, star (v p1) * ctx.ω.matrix p1 p2 * v p2 = (4 : ℂ)⁻¹) :
    ‖∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * v p2‖ ≤ (4 : ℝ)⁻¹ := by
  set z : ℂ := ∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * v p2
  by_cases hz : z = 0
  · rw [hz, norm_zero]; norm_num
  · let θ : ℂ := star z / (‖z‖ : ℂ)
    have hθ : ‖θ‖ = 1 := by
      simp only [θ, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
    let w : Path → ℂ := fun p => u p - θ * v p
    have hNN : 0 ≤ (star w ⬝ᵥ ctx.ω.matrix.mulVec w).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 w)).1
    have hHerm : ∀ p1 p2, star (ctx.ω.matrix p2 p1) = ctx.ω.matrix p1 p2 := fun p1 p2 => by
      have h := congrFun (congrFun ctx.ω.positive.1.eq p1) p2; simpa [Matrix.conjTranspose_apply] using h
    have hSym : ∑ p1 : Path, ∑ p2 : Path, star (v p1) * ctx.ω.matrix p1 p2 * u p2 = star z := by
      have h1 := congrArg star (show ∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * v p2 = z from rfl)
      simp only [star_sum, star_mul', star_star] at h1
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by rw [hHerm p1 p2]; ring
    have hExp : star w ⬝ᵥ ctx.ω.matrix.mulVec w = (4 : ℂ)⁻¹ + (4 : ℂ)⁻¹ - θ * z - star θ * star z := by
      have hQuad : star w ⬝ᵥ ctx.ω.matrix.mulVec w =
          (∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * u p2) +
          (star θ * θ) * (∑ p1 : Path, ∑ p2 : Path, star (v p1) * ctx.ω.matrix p1 p2 * v p2) -
          θ * (∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * v p2) -
          star θ * (∑ p1 : Path, ∑ p2 : Path, star (v p1) * ctx.ω.matrix p1 p2 * u p2) := by
        simp only [w, dotProduct, Matrix.mulVec, Pi.star_apply, star_sub, star_mul', sub_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have h1 : ∑ p1 : Path, ∑ p2 : Path, star (u p1) * (ctx.ω.matrix p1 p2 * u p2) =
            ∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * u p2 :=
          Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
        have h2 : ∑ p1 : Path, ∑ p2 : Path, star (u p1) * (ctx.ω.matrix p1 p2 * (θ * v p2)) =
            ∑ p1 : Path, ∑ p2 : Path, θ * (star (u p1) * ctx.ω.matrix p1 p2 * v p2) :=
          Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
        have h3 : ∑ p1 : Path, ∑ p2 : Path, star θ * star (v p1) * (ctx.ω.matrix p1 p2 * u p2) =
            ∑ p1 : Path, ∑ p2 : Path, star θ * (star (v p1) * ctx.ω.matrix p1 p2 * u p2) :=
          Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
        have h4 : ∑ p1 : Path, ∑ p2 : Path, star θ * star (v p1) * (ctx.ω.matrix p1 p2 * (θ * v p2)) =
            ∑ p1 : Path, ∑ p2 : Path, star θ * θ * (star (v p1) * ctx.ω.matrix p1 p2 * v p2) :=
          Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
        rw [h1, h2, h3, h4]; ring
      rw [hQuad, hu, hv, hSym, show star θ * θ = 1 by rw [mul_comm]; exact norm_one_mul_star hθ, one_mul]
    have hθz : θ * z = (‖z‖ : ℂ) := by
      simp only [θ]; rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq, pow_two, Complex.ofReal_mul]
      exact mul_div_cancel_right₀ (‖z‖ : ℂ) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    rw [hExp, hθz, show star θ * star z = star (θ * z) by simp [star_mul', mul_comm], hθz] at hNN
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hNN
    have h4 : ((4 : ℂ)⁻¹).re = (4 : ℝ)⁻¹ := by norm_num
    rw [h4] at hNN; linarith

/-! ### Section 1: Universal Spectral-Trace Bound `rank_ge3_half_orth_false` -/

/-- **Rank-`≥ 3` Half-Trace Orthogonality Obstruction (`rank_ge3_half_orth_false`):**
On `TypeIICell_RankGe3 ctx` (`dim ker(ω) ≤ 1`, `ω ≥ 0`, `Tr(ω) = 1`), no two unit vectors
`x, y : Path → ℂ` with `⟨x | ω | x⟩ = 1/2` and `⟨y | ω | y⟩ = 1/2` can satisfy `⟨x | ω | y⟩ = 0`. -/
theorem rank_ge3_half_orth_false
    {ctx : QuantumContext B} (hKer : TypeIICell_RankGe3 ctx)
    {x y : Path → ℂ}
    (hx : ∑ p : Path, star (x p) * x p = 1)
    (hy : ∑ p : Path, star (y p) * y p = 1)
    (hxω : star x ⬝ᵥ ctx.ω.matrix.mulVec x = (2 : ℂ)⁻¹)
    (hyω : star y ⬝ᵥ ctx.ω.matrix.mulVec y = (2 : ℂ)⁻¹)
    (hxyω : star x ⬝ᵥ ctx.ω.matrix.mulVec y = 0) :
    False := by
  have hPSD := ctx.ω.positive
  have hHerm : ctx.ω.matrix.IsHermitian := hPSD.isHermitian
  let U : CMatrix Path Path := (hHerm.eigenvectorUnitary : CMatrix Path Path)
  have hUL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hUR : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  let ev : Path → ℝ := hHerm.eigenvalues
  have hev_nn : ∀ i : Path, 0 ≤ ev i := fun i => hPSD.eigenvalues_nonneg i
  have hSpec : ctx.ω.matrix = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply] using
      hHerm.spectral_theorem
  have hTr1 : ∑ i : Path, ev i = 1 := by
    have hT : Matrix.trace ctx.ω.matrix = 1 := ctx.ω.trace_one
    rw [hSpec, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, Matrix.trace_diagonal] at hT
    have hRe := congrArg Complex.re hT
    simpa using hRe
  -- Bound the number of zero eigenvalues by `dim ker(ω) ≤ 1`:
  let S : Finset Path := Finset.univ.filter (fun i => 0 < ev i)
  have hScard : 3 ≤ S.card := by
    let Z : Finset Path := Finset.univ.filter (fun i => ev i = 0)
    have hDisj : Disjoint S Z := Finset.disjoint_filter.mpr fun i _ h1 h2 => (ne_of_gt h1) h2
    have hUnion : S ∪ Z = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, Z]
      exact (lt_or_eq_of_le (hev_nn i)).imp id Eq.symm
    have hCardSum : S.card + Z.card = 4 := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ]
      change Fintype.card (Qubit × Qubit) = 4; simp [Qubit]
    have hZle : Z.card ≤ 1 := by
      -- Columns `U · i` for `i ∈ Z` are linearly independent in `ker(ω)`!
      let cols : Z → Path → ℂ := fun i p => U p i.1
      have hColKer : ∀ i : Z, cols i ∈ LinearMap.ker (Matrix.toLin' ctx.ω.matrix) := by
        intro i
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, hSpec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
        have hUcol : Uᴴ.mulVec (cols i) = Pi.single i.1 1 := by
          ext j
          have h := congrFun (congrFun hUL j) i.1
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, cols,
            Pi.single_apply, eq_comm] using h
        rw [hUcol]
        have hD : (Matrix.diagonal (fun k => (ev k : ℂ))).mulVec (Pi.single i.1 (1 : ℂ)) = 0 := by
          ext j
          have hi0 : ev i.1 = 0 := (Finset.mem_filter.mp i.2).2
          by_cases hji : j = i.1
          · subst hji; simp [Matrix.mulVec_diagonal, hi0]
          · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hji]
        rw [hD, Matrix.mulVec_zero]
      let f : Z → LinearMap.ker (Matrix.toLin' ctx.ω.matrix) := fun i => ⟨cols i, hColKer i⟩
      have hfLI : LinearIndependent ℂ f := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hVal : (∑ j : Z, g j • cols j) = 0 := by
          have := congrArg Subtype.val hg
          simpa [f] using this
        have hMul := congrArg Uᴴ.mulVec hVal
        rw [Matrix.mulVec_zero] at hMul
        have hAt := congrFun hMul i.1
        have hExpand : (Uᴴ.mulVec (∑ j : Z, g j • cols j)) i.1 = g i := by
          rw [Matrix.mulVec_sum, Finset.sum_apply]
          calc ∑ j : Z, (Uᴴ.mulVec (g j • cols j)) i.1
              = ∑ j : Z, g j * (if i.1 = j.1 then 1 else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
                  have h := congrFun (congrFun hUL i.1) j.1
                  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, cols] using
                    congrArg (g j * ·) h
            _ = g i := by
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro j _ hji
                    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
                    simp [hne]
                  · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hExpand] at hAt; exact hAt
      have hFin := hfLI.fintype_card_le_finrank
      simp only [Fintype.card_coe] at hFin
      exact hFin.trans hKer
    omega
  -- Transform `x, y` into the eigenbasis: `x' = Uᴴ *ᵥ x`, `y' = Uᴴ *ᵥ y`.
  let x' : Path → ℂ := Uᴴ.mulVec x
  let y' : Path → ℂ := Uᴴ.mulVec y
  have hDotU : ∀ v w : Path → ℂ, ∑ i : Path, star (Uᴴ.mulVec v i) * (Uᴴ.mulVec w i) =
      ∑ p : Path, star (v p) * w p := by
    intro v w
    calc ∑ i : Path, star (Uᴴ.mulVec v i) * (Uᴴ.mulVec w i)
        = star (Uᴴ.mulVec v) ⬝ᵥ Uᴴ.mulVec w := by rfl
      _ = star v ⬝ᵥ (U * Uᴴ).mulVec w := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      _ = ∑ p : Path, star (v p) * w p := by rw [hUR, Matrix.one_mulVec]; rfl
  have hx' : ∑ i : Path, ‖x' i‖ ^ 2 = 1 := by
    have h1 : ∑ i : Path, star (x' i) * x' i = 1 := (hDotU x x).trans hx
    have hRe := congrArg Complex.re h1
    have hEq : ∀ i : Path, (star (x' i) * x' i).re = ‖x' i‖ ^ 2 := fun i => by
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.re_sum, hEq, Complex.one_re] at hRe; exact hRe
  have hy' : ∑ i : Path, ‖y' i‖ ^ 2 = 1 := by
    have h1 : ∑ i : Path, star (y' i) * y' i = 1 := (hDotU y y).trans hy
    have hRe := congrArg Complex.re h1
    have hEq : ∀ i : Path, (star (y' i) * y' i).re = ‖y' i‖ ^ 2 := fun i => by
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.re_sum, hEq, Complex.one_re] at hRe; exact hRe
  have hQuadSpec : ∀ v w : Path → ℂ, star v ⬝ᵥ ctx.ω.matrix.mulVec w =
      ∑ i : Path, (ev i : ℂ) * star (Uᴴ.mulVec v i) * (Uᴴ.mulVec w i) := by
    intro v w
    rw [hSpec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hD : ∀ z : Path → ℂ, (Matrix.diagonal (fun i => (ev i : ℂ))).mulVec z = fun i => (ev i : ℂ) * z i := fun z => by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [hD]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hx'ω : ∑ i : Path, ev i * ‖x' i‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have h1 := hQuadSpec x x; rw [hxω] at h1
    have hRe := congrArg Complex.re h1.symm
    have hEq : ∀ i : Path, ((ev i : ℂ) * star (x' i) * x' i).re = ev i * ‖x' i‖ ^ 2 := fun i => by
      rw [mul_assoc, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ := by norm_num
    simp only [Complex.re_sum, x', hEq, h2] at hRe; exact hRe
  have hy'ω : ∑ i : Path, ev i * ‖y' i‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have h1 := hQuadSpec y y; rw [hyω] at h1
    have hRe := congrArg Complex.re h1.symm
    have hEq : ∀ i : Path, ((ev i : ℂ) * star (y' i) * y' i).re = ev i * ‖y' i‖ ^ 2 := fun i => by
      rw [mul_assoc, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ := by norm_num
    simp only [Complex.re_sum, y', hEq, h2] at hRe; exact hRe
  have hxy'ω : ∑ i : Path, (ev i : ℂ) * star (x' i) * y' i = 0 := by
    have h1 := hQuadSpec x y; rw [hxyω] at h1; exact h1.symm
  -- Orthonormal vectors `e1 i = √2 * √(ev i) * x' i`, `e2 i = √2 * √(ev i) * y' i`:
  let e1 : Path → ℂ := fun i => ((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ) * x' i
  let e2 : Path → ℂ := fun i => ((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ) * y' i
  have he1_norm_sq : ∀ i : Path, ‖e1 i‖ ^ 2 = 2 * ev i * ‖x' i‖ ^ 2 := fun i => by
    simp only [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (hev_nn i)]
  have he2_norm_sq : ∀ i : Path, ‖e2 i‖ ^ 2 = 2 * ev i * ‖y' i‖ ^ 2 := fun i => by
    simp only [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (hev_nn i)]
  have he1_unit : ∑ i : Path, ‖e1 i‖ ^ 2 = 1 := by
    simp_rw [he1_norm_sq, mul_assoc, ← Finset.mul_sum]; rw [hx'ω]; norm_num
  have he2_unit : ∑ i : Path, ‖e2 i‖ ^ 2 = 1 := by
    simp_rw [he2_norm_sq, mul_assoc, ← Finset.mul_sum]; rw [hy'ω]; norm_num
  have he12_orth : ∑ i : Path, star (e1 i) * e2 i = 0 := by
    have hEq : ∑ i : Path, star (e1 i) * e2 i = 2 * ∑ i : Path, (ev i : ℂ) * star (x' i) * y' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e1, e2, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hSq : ((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ) * ((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ) =
          2 * (ev i : ℂ) := by
        rw [← Complex.ofReal_mul]
        have hr : (Real.sqrt 2 * Real.sqrt (ev i)) * (Real.sqrt 2 * Real.sqrt (ev i)) = 2 * ev i := by
          calc _ = (Real.sqrt 2) ^ 2 * (Real.sqrt (ev i)) ^ 2 := by ring
            _ = 2 * ev i := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (hev_nn i)]
        rw [hr]; push_cast; rfl
      calc _ = (((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ) * ((Real.sqrt 2 * Real.sqrt (ev i) : ℝ) : ℂ)) *
              (starRingEnd ℂ (x' i) * y' i) := by ring
        _ = 2 * ((ev i : ℂ) * star (x' i) * y' i) := by rw [hSq, Complex.star_def]; ring
    rw [hEq, hxy'ω, mul_zero]
  -- Bessel's inequality at every `j : Path`: `‖e1 j‖² + ‖e2 j‖² ≤ 1`!
  have hBessel : ∀ j : Path, ‖e1 j‖ ^ 2 + ‖e2 j‖ ^ 2 ≤ 1 := by
    intro j
    let d : Path → ℂ := fun i => (if i = j then 1 else 0) - star (e1 j) * e1 i - star (e2 j) * e2 i
    have hNonneg : 0 ≤ ∑ i : Path, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hCeq : ∑ i : Path, star (d i) * d i = (1 : ℂ) - ((‖e1 j‖ ^ 2 + ‖e2 j‖ ^ 2 : ℝ) : ℂ) := by
      have hE1s : ∑ i : Path, star (e1 i) * e1 i = 1 := by
        have h0 : ∀ i : Path, star (e1 i) * e1 i = ((‖e1 i‖ ^ 2 : ℝ) : ℂ) := fun i => star_mul_self_eq_norm_sq (e1 i)
        simp_rw [h0, ← Complex.ofReal_sum, he1_unit]; norm_num
      have hE2s : ∑ i : Path, star (e2 i) * e2 i = 1 := by
        have h0 : ∀ i : Path, star (e2 i) * e2 i = ((‖e2 i‖ ^ 2 : ℝ) : ℂ) := fun i => star_mul_self_eq_norm_sq (e2 i)
        simp_rw [h0, ← Complex.ofReal_sum, he2_unit]; norm_num
      have hE21 : ∑ i : Path, star (e2 i) * e1 i = 0 := by
        have hs := congrArg star he12_orth
        simpa [star_sum, star_mul', mul_comm] using hs
      have hExp : ∑ i : Path, star (d i) * d i =
          (1 : ℂ) - e1 j * star (e1 j) - e2 j * star (e2 j) -
          star (e1 j) * e1 j - star (e2 j) * e2 j +
          (e1 j * star (e1 j)) * (∑ i, star (e1 i) * e1 i) +
          (e2 j * star (e2 j)) * (∑ i, star (e2 i) * e2 i) +
          (e1 j * star (e2 j)) * (∑ i, star (e1 i) * e2 i) +
          (e2 j * star (e1 j)) * (∑ i, star (e2 i) * e1 i) := by
        simp only [d, star_sub, star_mul', star_star, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hδ1 : ∑ i : Path, star (if i = j then (1 : ℂ) else 0) * (if i = j then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single j] <;> simp
        have hδ2 : ∀ v : Path → ℂ, ∑ i : Path, star (if i = j then (1 : ℂ) else 0) * (star (v j) * v i) = star (v j) * v j := fun v => by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro h; exact (h (Finset.mem_univ j)).elim
        have hδ3 : ∀ v : Path → ℂ, ∑ i : Path, (v j * star (v i)) * (if i = j then (1 : ℂ) else 0) = v j * star (v j) := fun v => by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hδ1, hδ2 e1, hδ2 e2, hδ3 e1, hδ3 e2]
        have hM : ∀ (c : ℂ) (f : Path → ℂ), ∑ i : Path, c * f i = c * ∑ i, f i := fun c f => (Finset.mul_sum ..).symm
        simp only [show ∀ i : Path, e1 j * star (e1 i) * (star (e1 j) * e1 i) = (e1 j * star (e1 j)) * (star (e1 i) * e1 i) by intro i; ring,
          show ∀ i : Path, e2 j * star (e2 i) * (star (e2 j) * e2 i) = (e2 j * star (e2 j)) * (star (e2 i) * e2 i) by intro i; ring,
          show ∀ i : Path, e1 j * star (e1 i) * (star (e2 j) * e2 i) = (e1 j * star (e2 j)) * (star (e1 i) * e2 i) by intro i; ring,
          show ∀ i : Path, e2 j * star (e2 i) * (star (e1 j) * e1 i) = (e2 j * star (e1 j)) * (star (e2 i) * e1 i) by intro i; ring,
          hM]
        ring
      rw [hExp, hE1s, hE2s, he12_orth, hE21]
      have hN1 : star (e1 j) * e1 j = ((‖e1 j‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq (e1 j)
      have hN2 : star (e2 j) * e2 j = ((‖e2 j‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq (e2 j)
      rw [Complex.ofReal_add, ← hN1, ← hN2]; ring
    have hRe := congrArg Complex.re hCeq
    have hEqD : ∀ i : Path, (star (d i) * d i).re = ‖d i‖ ^ 2 := fun i => by
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.re_sum, hEqD, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hRe
    linarith
  -- Cauchy-Schwarz: `∑ i, ev i * ‖e1 i‖² ≥ 1/2` and `∑ i, ev i * ‖e2 i‖² ≥ 1/2`!
  have hCS : ∀ (v : Path → ℂ), (∑ i : Path, ‖v i‖ ^ 2 = 1) → (∑ i : Path, ev i * ‖v i‖ ^ 2 = (2 : ℝ)⁻¹) →
      (2 : ℝ)⁻¹ ≤ ∑ i : Path, ev i * (2 * ev i * ‖v i‖ ^ 2) := by
    intro v hv1 hv2
    have hSq : (∑ i : Path, (ev i * ‖v i‖) * ‖v i‖) ^ 2 ≤
        (∑ i : Path, (ev i * ‖v i‖) ^ 2) * (∑ i : Path, ‖v i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ev i * ‖v i‖) (fun i => ‖v i‖)
    have hL : ∑ i : Path, (ev i * ‖v i‖) * ‖v i‖ = (2 : ℝ)⁻¹ := by
      calc ∑ i : Path, (ev i * ‖v i‖) * ‖v i‖ = ∑ i : Path, ev i * ‖v i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (2 : ℝ)⁻¹ := hv2
    have hR : ∑ i : Path, ev i * (2 * ev i * ‖v i‖ ^ 2) = 2 * ∑ i : Path, (ev i * ‖v i‖) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hv1, mul_one] at hSq
    rw [hR]; linarith
  have hGe1 : (2 : ℝ)⁻¹ ≤ ∑ i : Path, ev i * ‖e1 i‖ ^ 2 := by
    simp_rw [he1_norm_sq]; exact hCS x' hx' hx'ω
  have hGe2 : (2 : ℝ)⁻¹ ≤ ∑ i : Path, ev i * ‖e2 i‖ ^ 2 := by
    simp_rw [he2_norm_sq]; exact hCS y' hy' hy'ω
  -- Sum over `Path`: `∑ i, ev i * (1 - ‖e1 i‖² - ‖e2 i‖²) ≤ 0` with every term `≥ 0`!
  have hSumZero : ∑ i : Path, ev i * (1 - (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2)) = 0 := by
    have hLe0 : ∑ i : Path, ev i * (1 - (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2)) ≤ 0 := by
      have hExp : ∑ i : Path, ev i * (1 - (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2)) =
          (∑ i : Path, ev i) - (∑ i : Path, ev i * ‖e1 i‖ ^ 2) - (∑ i : Path, ev i * ‖e2 i‖ ^ 2) := by
        simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hExp, hTr1]; linarith
    have hGe0 : 0 ≤ ∑ i : Path, ev i * (1 - (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hev_nn i) (sub_nonneg.mpr (hBessel i))
    linarith
  -- Every `i ∈ S` (`ev i > 0`) must saturate `‖e1 i‖² + ‖e2 i‖² = 1`!
  have hSat : ∀ i ∈ S, ‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2 = 1 := by
    intro i hi
    have hiPos : 0 < ev i := (Finset.mem_filter.mp hi).2
    have hTerm0 : ev i * (1 - (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hev_nn j) (sub_nonneg.mpr (hBessel j)))).mp
        hSumZero i (Finset.mem_univ i)
    have hSub0 := (mul_eq_zero.mp hTerm0).resolve_left (ne_of_gt hiPos)
    linarith
  have hSumS : (S.card : ℝ) ≤ 2 := by
    calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2) := Finset.sum_congr rfl fun i hi => (hSat i hi).symm
      _ ≤ ∑ i : Path, (‖e1 i‖ ^ 2 + ‖e2 i‖ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (∑ i : Path, ‖e1 i‖ ^ 2) + (∑ i : Path, ‖e2 i‖ ^ 2) := Finset.sum_add_distrib
      _ = 2 := by rw [he1_unit, he2_unit]; norm_num
  have h3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard
  linarith

/-! ### Section 2: Frobenius-Norm Elimination of `ColSole`, `ColRayA2`, and `ColRayB2` Upgrade -/

/-- Squared Frobenius norm of a `4×4` mediator block `M : CMatrix Path Path`. -/
def frobSq (M : CMatrix Path Path) : ℝ :=
  ∑ p : Path, ∑ q : Path, ‖M p q‖ ^ 2

lemma frobSq_eq_trace_mul_conjTranspose (M : CMatrix Path Path) :
    (frobSq M : ℂ) = Matrix.trace (M * Mᴴ) := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact (mul_star_self_eq_norm_sq (M p q)).symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma frobSq_swapWholeMatrix {W : JointMat} (r c : Bus) :
    frobSq (mediatorBlock (swapWholeMatrix W) r c) = frobSq (mediatorBlock W r c) := by
  unfold frobSq
  have h1 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
    (fun p : Path => ∑ q : Path, ‖mediatorBlock W r c p q‖ ^ 2)
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
    (fun q : Path => ‖mediatorBlock W r c p.swap q‖ ^ 2)
  exact h2

lemma frobSq_rank1 {M : CMatrix Path Path} {η : ℂ} {vA vB : Qubit → ℂ} {ψ : Path → ℂ}
    (hη : ‖η‖ = 1) (hvA : ∑ c : Qubit, star (vA c) * vA c = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hψ : ∑ p : Path, star (ψ p) * ψ p = 1)
    (hM : ∀ x y c d, M (c, d) (x, y) = η * vA c * vB d * star (ψ (x, y))) :
    frobSq M = 1 := by
  have hC : (frobSq M : ℂ) = 1 := by
    rw [frobSq_eq_trace_mul_conjTranspose]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    have hTerm : ∀ c d x y, M (c, d) (x, y) * star (M (c, d) (x, y)) =
        (η * star η) * (star (vA c) * vA c) * (star (vB d) * vB d) * (star (ψ (x, y)) * ψ (x, y)) := by
      intro c d x y; rw [hM]; simp only [star_mul', star_star]; ring
    simp_rw [hTerm, norm_one_mul_star hη, one_mul]
    have hExp : ∑ c : Qubit, ∑ d : Qubit, ∑ x : Qubit, ∑ y : Qubit,
          star (vA c) * vA c * (star (vB d) * vB d) * (star (ψ (x, y)) * ψ (x, y)) =
        (∑ c : Qubit, star (vA c) * vA c) * (∑ d : Qubit, star (vB d) * vB d) *
          (∑ p : Path, star (ψ p) * ψ p) := by
      rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring
    rw [hExp, hvA, hvB, hψ]; ring
  exact_mod_cast hC

omit [Nonempty B] in
lemma frobSq_colSole_nonzero {W : JointMat} (hWL : Wᴴ * W = 1) (hWR : W * Wᴴ = 1)
    {q r : Bus} (hS : ColSole W q) (hNZ : mediatorBlock W r q ≠ 0) :
    frobSq (mediatorBlock W r q) = 4 := by
  obtain ⟨r0, hCol, hRow⟩ := hS
  have hr : r = r0 := by by_contra hne; exact hNZ (hCol r hne)
  subst hr
  have hU := colSole_unitary hWL hWR hCol hRow
  have hC : (frobSq (mediatorBlock W r q) : ℂ) = 4 := by
    rw [frobSq_eq_trace_mul_conjTranspose, hU.2, Matrix.trace_one]
    change (Fintype.card (Qubit × Qubit) : ℂ) = 4; simp [Qubit]
  exact_mod_cast hC

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma frobSq_colRayA2_nonzero {W : JointMat} {q r : Bus}
    (hA2 : ColRayA2 W q) (hNZ : mediatorBlock W r q ≠ 0) :
    frobSq (mediatorBlock W r q) = 2 := by
  obtain ⟨m1, r0, r1, UA, V0, V1, R00, R10, _, _, hUAL, _, _, _, _, _, hR00, hR10, _, hSuppCol, _,
    hW00, _, hW10, _⟩ := hA2
  have hr : r = r0 ∨ r = r1 := by by_contra h; push_neg at h; exact hNZ (hSuppCol r h.1 h.2).1
  have hUA0 : ∑ c : Qubit, star (UA c 0) * UA c 0 = 1 := by
    have h := congrFun (congrFun hUAL 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hAux : ∀ (R : CMatrix Qubit Path), R * Rᴴ = 1 →
      (∀ a b c d, W ((c, d), r) ((a, b), q) = UA c 0 * R d (a, b)) →
      frobSq (mediatorBlock W r q) = 2 := by
    intro R hRR hWr
    have hC : (frobSq (mediatorBlock W r q) : ℂ) = 2 := by
      rw [frobSq_eq_trace_mul_conjTranspose]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        mediatorBlock, Fintype.sum_prod_type]
      have hTerm : ∀ c d x y, W ((c, d), r) ((x, y), q) * star (W ((c, d), r) ((x, y), q)) =
          (star (UA c 0) * UA c 0) * (R d (x, y) * star (R d (x, y))) := fun c d x y => by
        rw [hWr]; simp only [star_mul']; ring
      simp_rw [hTerm]
      have hRtr : ∑ d : Qubit, ∑ x : Qubit, ∑ y : Qubit, R d (x, y) * star (R d (x, y)) = 2 := by
        have hT := congrArg Matrix.trace hRR
        simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type] using hT
      calc ∑ c : Qubit, ∑ d : Qubit, ∑ x : Qubit, ∑ y : Qubit,
            (star (UA c 0) * UA c 0) * (R d (x, y) * star (R d (x, y)))
          = (∑ c : Qubit, star (UA c 0) * UA c 0) *
            (∑ d : Qubit, ∑ x : Qubit, ∑ y : Qubit, R d (x, y) * star (R d (x, y))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
        _ = 2 := by rw [hUA0, hRtr, one_mul]
    exact_mod_cast hC
  rcases hr with rfl | rfl
  · exact hAux R00 hR00 hW00
  · exact hAux R10 hR10 hW10

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma frobSq_colRayB2_nonzero {W : JointMat} {q r : Bus}
    (hB2 : ColRayB2 W q) (hNZ : mediatorBlock W r q ≠ 0) :
    frobSq (mediatorBlock W r q) = 2 := by
  rw [← frobSq_swapWholeMatrix]
  exact frobSq_colRayA2_nonzero hB2 fun h => hNZ (by
    simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero h)

/-- Any row `k0` carrying a rank-1 block `frobSq = 1` on column `m` CANNOT be a nonzero row of a
`ColSole W' q` or `ColRayA2 W' q` column (`W' = localLiftA g * W`)! -/
lemma not_colSole_or_colRayA2_of_row_rank1
    {ctx : QuantumContext B} {W' : JointMat} (hW' : W' ∈ ctx.G)
    {k0 m q : Bus} (hFrobM : frobSq (mediatorBlock W' k0 m) = 1)
    (hNZq : mediatorBlock W' k0 q ≠ 0) :
    ¬ (ColSole W' q ∨ ColRayA2 W' q) := by
  have hUnit := ctx.hG_unit W' hW'
  have hNZm : mediatorBlock W' k0 m ≠ 0 := by
    intro hZ; simp [hZ, frobSq] at hFrobM
  rintro (hSole | hA2)
  · obtain ⟨r0, hCol, hRow⟩ := hSole
    have hk : k0 = r0 := by by_contra hne; exact hNZq (hCol k0 hne)
    subst hk
    have hmq : m = q := by by_contra hne; exact hNZm (hRow m hne)
    subst hmq
    have h4 := frobSq_colSole_nonzero hUnit.1 hUnit.2 ⟨k0, hCol, hRow⟩ hNZq
    linarith
  · obtain ⟨m1, r0, r1, UA, V0, V1, R00, R10, hm1, hr01, hUAL, hUAR, hV0L, hV0R, hV1L, hV1R,
      hR00, hR10, hRorth, hSuppCol, hSuppRow, hW00, hW01, hW10, hW11⟩ := hA2
    have hk : k0 = r0 ∨ k0 = r1 := by by_contra h; push_neg at h; exact hNZq (hSuppCol k0 h.1 h.2).1
    have hmIn : m = q ∨ m = m1 := by
      by_contra h; push_neg at h
      rcases hk with rfl | rfl
      · exact hNZm (hSuppRow m h.1 h.2).1
      · exact hNZm (hSuppRow m h.1 h.2).2
    rcases hmIn with rfl | rfl
    · have h2 := frobSq_colRayA2_nonzero ⟨m1, r0, r1, UA, V0, V1, R00, R10, hm1, hr01, hUAL, hUAR,
        hV0L, hV0R, hV1L, hV1R, hR00, hR10, hRorth, hSuppCol, hSuppRow, hW00, hW01, hW10, hW11⟩ hNZm
      linarith
    · have hA2_m1 := colRayA2_symm_partner hm1 hr01 hUAL hUAR hV0L hV0R hV1L hV1R
        hR00 hR10 hRorth hSuppCol hSuppRow hW00 hW01 hW10 hW11
      have h2 := frobSq_colRayA2_nonzero hA2_m1 hNZm
      linarith

/-- If `g` pairs `{r0, r'} → {k0, k1}` (`W_{r', m} = 0`), `W'_{k0, m}` has `frobSq = 1`, and
`q` has `mediatorBlock W r' q ≠ 0`, then:
- `¬ ColSole W q`
- `¬ ColRayA2 W q`
- `ColRayB2 W q → RowRayAB4 (localLiftA g * W) k0`. -/
lemma ab4_disj_elim_sole_rayA2_upgrade_rayB2
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m q r0 r' k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hz01 : ‖z01‖ = 1) (_hz11 : ‖z11‖ = 1)
    (hColG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hFrobM : frobSq (mediatorBlock (localLiftA g * W) k0 m) = 1)
    (hNZq : mediatorBlock W r' q ≠ 0) :
    ¬ ColSole W q ∧ ¬ ColRayA2 W q ∧ (ColRayB2 W q → RowRayAB4 (localLiftA g * W) k0) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hUnitW := ctx.hG_unit W hW
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk01 hr' hColG0 hColG0' hRowG0 hRowG1
  have huYne : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
  have hs_ne : 1 - s ≠ s := by rcases qubit_cases s with rfl | rfl <;> decide
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_s : ∑ c : Qubit, star (uY (1 - s) c) * uY s c = 0 := by simpa [hs_ne] using uY_orth (1 - s) s
  -- Helper: extract the `uY(1-s)` slice of `W'_{k0, c'}` = `z01 * ∑ a', star(uY t0 a') * W_{r', c'}`!
  have hSliceK0 : ∀ c' d x y,
      ∑ c : Qubit, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), c') =
      z01 * ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r') ((x, y), c') := by
    intro c' d x y
    change ∑ c : Qubit, star (uY (1 - s) c) * (localLiftA g * W) ((c, d), k0) ((x, y), c') = _
    simp_rw [hK0]
    calc ∑ c : Qubit, star (uY (1 - s) c) *
          (uY s c * z00 * (∑ a', star (uY t0 a') * W ((a', d), r0) ((x, y), c')) +
           uY (1 - s) c * z01 * (∑ a', star (uY t0 a') * W ((a', d), r') ((x, y), c')))
        = (∑ c, star (uY (1 - s) c) * uY s c) * (z00 * ∑ a', star (uY t0 a') * W ((a', d), r0) ((x, y), c')) +
          (∑ c, star (uY (1 - s) c) * uY (1 - s) c) * (z01 * ∑ a', star (uY t0 a') * W ((a', d), r') ((x, y), c')) := by
            simp only [Fin.sum_univ_two]; ring
      _ = z01 * ∑ a', star (uY t0 a') * W ((a', d), r') ((x, y), c') := by rw [huY_orth_s, huY_self, zero_mul, one_mul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `¬ ColSole W q`
    intro hS
    obtain ⟨rS, hColS, hRowS⟩ := hS
    have hrEq : r' = rS := by by_contra hne; exact hNZq (hColS r' hne)
    subst hrEq
    have hU := colSole_unitary hUnitW.1 hUnitW.2 hColS hRowS
    have hNZk0 : mediatorBlock W' k0 q ≠ 0 := by
      intro hZ
      have h0 : ∀ d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r') ((x, y), q) = 0 := by
        intro d x y
        have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), q) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
        rw [hSliceK0] at hs0
        exact (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
      -- Apply `W_{r', q} * W_{r', q}ᴴ = 1` at `((a1, 0), (a2, 0))` contracted with `uY t0`:
      have hNorm1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) *
          (mediatorBlock W r' q * (mediatorBlock W r' q)ᴴ) (a1, 0) (a2, 0) * uY t0 a2 = 1 := by
        rw [hU.2]; simpa [Matrix.one_apply, Fin.sum_univ_two] using huY_self t0
      have hNorm0 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) *
          (mediatorBlock W r' q * (mediatorBlock W r' q)ᴴ) (a1, 0) (a2, 0) * uY t0 a2 = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type]
        calc _ = ∑ x : Qubit, ∑ y : Qubit,
              (∑ a1 : Qubit, star (uY t0 a1) * W ((a1, 0), r') ((x, y), q)) *
              star (∑ a2 : Qubit, star (uY t0 a2) * W ((a2, 0), r') ((x, y), q)) := by
                simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = 0 := by simp only [h0 0, zero_mul, Finset.sum_const_zero]
      rw [hNorm0] at hNorm1; exact zero_ne_one hNorm1
    exact not_colSole_or_colRayA2_of_row_rank1 hW'mem hFrobM hNZk0 (colSole_stepA data hW hAuto hg ⟨r', hColS, hRowS⟩)
  · -- 2. `¬ ColRayA2 W q`
    intro hA2
    obtain ⟨m1, rA0, rA1, UA, V0, V1, R00, R10, hm1, hrA01, hUAL, hUAR, hV0L, hV0R, hV1L, hV1R,
      hR00, hR10, hRorth, hSuppCol, hSuppRow, hW00, hW01, hW10, hW11⟩ := hA2
    have hrIn : r' = rA0 ∨ r' = rA1 := by by_contra h; push_neg at h; exact hNZq (hSuppCol r' h.1 h.2).1
    -- At least one of `⟨uY t0 | UA · 0⟩` or `⟨uY t0 | UA · 1⟩` is nonzero (since `UA` is unitary)!
    have hNZ_one : (∑ a', star (uY t0 a') * UA a' 0) ≠ 0 ∨ (∑ a', star (uY t0 a') * UA a' 1) ≠ 0 := by
      by_contra h; push_neg at h
      have hSum : ∑ j : Qubit, (∑ a1, star (uY t0 a1) * UA a1 j) * star (∑ a2, star (uY t0 a2) * UA a2 j) = 1 := by
        calc _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (UA * UAᴴ) a1 a2 * uY t0 a2 := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = 1 := by rw [hUAR]; simpa [Matrix.one_apply, Fin.sum_univ_two] using huY_self t0
      rw [Fin.sum_univ_two, h.1, h.2] at hSum; simp at hSum
    have hRne : ∀ (R : CMatrix Qubit Path), R * Rᴴ = 1 → ∃ d x y, R d (x, y) ≠ 0 := by
      intro R hRR; by_contra h; push_neg at h
      have h1 := congrFun (congrFun hRR 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fintype.sum_prod_type] at h1
      simp only [h 0, zero_mul, Finset.sum_const_zero] at h1
      exact zero_ne_one h1
    rcases hNZ_one with hU0ne | hU1ne
    · have hNZk0 : mediatorBlock W' k0 q ≠ 0 := by
        intro hZ
        have hEq0 : ∀ d x y, (∑ a', star (uY t0 a') * UA a' 0) * (if r' = rA0 then R00 d (x, y) else R10 d (x, y)) = 0 := by
          intro d x y
          have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), q) = 0 :=
            Finset.sum_eq_zero fun c _ => by
              have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
          rw [hSliceK0] at hs0
          have h0 := (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
          rcases hrIn with rfl | rfl
          · rw [if_pos rfl]; simp_rw [hW00] at h0; simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
          · rw [if_neg hrA01.symm]; simp_rw [hW10] at h0; simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
        rcases hrIn with rfl | rfl
        · obtain ⟨d, x, y, hne⟩ := hRne R00 hR00; exact hne ((mul_eq_zero.mp (by simpa using hEq0 d x y)).resolve_left hU0ne)
        · obtain ⟨d, x, y, hne⟩ := hRne R10 hR10; exact hne ((mul_eq_zero.mp (by simpa [hrA01.symm] using hEq0 d x y)).resolve_left hU0ne)
      exact not_colSole_or_colRayA2_of_row_rank1 hW'mem hFrobM hNZk0
        (colRayA2_stepA data hKer hW hAuto hg ⟨m1, rA0, rA1, UA, V0, V1, R00, R10, hm1, hrA01, hUAL, hUAR,
          hV0L, hV0R, hV1L, hV1R, hR00, hR10, hRorth, hSuppCol, hSuppRow, hW00, hW01, hW10, hW11⟩)
    · have hA2_m1 := colRayA2_symm_partner hm1 hrA01 hUAL hUAR hV0L hV0R hV1L hV1R
        hR00 hR10 hRorth hSuppCol hSuppRow hW00 hW01 hW10 hW11
      have hNZk0 : mediatorBlock W' k0 m1 ≠ 0 := by
        intro hZ
        have hV0R00 : (V0 * R00) * (V0 * R00)ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V0, hR00, Matrix.mul_one, hV0R]
        have hV1R10 : (V1 * R10) * (V1 * R10)ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V1, hR10, Matrix.mul_one, hV1R]
        rcases hrIn with rfl | rfl
        · obtain ⟨d, x, y, hne⟩ := hRne (V0 * R00) hV0R00
          have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), m1) = 0 :=
            Finset.sum_eq_zero fun c _ => by
              have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), m1) = 0 at hz; rw [hz, mul_zero]
          rw [hSliceK0] at hs0
          have h0 := (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
          simp_rw [hW01] at h0
          have h1 : (∑ a', star (uY t0 a') * UA a' 1) * (V0 * R00) d (x, y) = 0 := by
            simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
          exact hne ((mul_eq_zero.mp h1).resolve_left hU1ne)
        · obtain ⟨d, x, y, hne⟩ := hRne (V1 * R10) hV1R10
          have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), m1) = 0 :=
            Finset.sum_eq_zero fun c _ => by
              have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), m1) = 0 at hz; rw [hz, mul_zero]
          rw [hSliceK0] at hs0
          have h0 := (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
          simp_rw [hW11] at h0
          have h1 : -((∑ a', star (uY t0 a') * UA a' 1) * (V1 * R10) d (x, y)) = 0 := by
            simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
          exact hne ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hU1ne)
      exact not_colSole_or_colRayA2_of_row_rank1 hW'mem hFrobM hNZk0 (colRayA2_stepA data hKer hW hAuto hg hA2_m1)
  · -- 3. `ColRayB2 W q → RowRayAB4 W' k0`
    intro hB2
    have hStep := colRayB2_stepA data hKer hW hAuto hg hB2
    obtain ⟨m1, rB0, rB1, UB, U0, L00, L10, _, hrB01, hUBL, _, _, _, hL00, hL10, _, _, _, _,
      hSuppCol, _, hW00, _, hW10, _⟩ := colRayB2_unpack data hKer hW hB2
    have hrIn : r' = rB0 ∨ r' = rB1 := by by_contra h; push_neg at h; exact hNZq (hSuppCol r' h.1 h.2).1
    have hUB0 : ∃ d, UB d 0 ≠ 0 := by
      have h := congrFun (congrFun hUBL 0) 0
      exact unit_vec_ne_zero (by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h)
    have hLproj_ne : ∀ (L : CMatrix Qubit Path), L * Lᴴ = 1 →
        ∃ x y, ∑ a' : Qubit, star (uY t0 a') * L a' (x, y) ≠ 0 := by
      intro L hLL; by_contra h; push_neg at h
      have h1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (L * Lᴴ) a1 a2 * uY t0 a2 = 1 := by
        rw [hLL]; simpa [Matrix.one_apply, Fin.sum_univ_two] using huY_self t0
      have h0 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (L * Lᴴ) a1 a2 * uY t0 a2 = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        calc _ = ∑ x : Qubit, ∑ y : Qubit,
              (∑ a1 : Qubit, star (uY t0 a1) * L a1 (x, y)) *
              star (∑ a2 : Qubit, star (uY t0 a2) * L a2 (x, y)) := by
                simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = 0 := by simp only [h, zero_mul, Finset.sum_const_zero]
      rw [h0] at h1; exact zero_ne_one h1
    have hNZk0 : mediatorBlock W' k0 q ≠ 0 := by
      intro hZ
      obtain ⟨d, hd⟩ := hUB0
      rcases hrIn with rfl | rfl
      · obtain ⟨x, y, hne⟩ := hLproj_ne L00 hL00
        have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), q) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
        rw [hSliceK0] at hs0
        have h0 := (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
        simp_rw [hW00] at h0
        have h1 : UB d 0 * ∑ a', star (uY t0 a') * L00 a' (x, y) = 0 := by
          simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
        exact hne ((mul_eq_zero.mp h1).resolve_left hd)
      · obtain ⟨x, y, hne⟩ := hLproj_ne L10 hL10
        have hs0 : ∑ c, star (uY (1 - s) c) * W' ((c, d), k0) ((x, y), q) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            have hz := congrFun (congrFun hZ (c, d)) (x, y); change W' ((c, d), k0) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
        rw [hSliceK0] at hs0
        have h0 := (mul_eq_zero.mp hs0).resolve_left (norm_one_ne_zero hz01)
        simp_rw [hW10] at h0
        have h1 : UB d 0 * ∑ a', star (uY t0 a') * L10 a' (x, y) = 0 := by
          simp only [Fin.sum_univ_two] at h0 ⊢; linear_combination h0
        exact hne ((mul_eq_zero.mp h1).resolve_left hd)
    rcases hStep with hB2' | hAB4'
    · -- Rule out `ColRayB2 W' q`: `W'_{k0, q}` cannot have `frobSq = 2` since `k0` only receives `r0` (`uY s`) and `r'` (`uY(1-s)`),
      -- wait: `ColRayB2 W' q` ALSO says `k0` has ONLY 2 nonzero cols `{q, q1'}` BOTH with `frobSq = 2`, contradicting `frobSq W'_{k0, m} = 1`!
      exfalso
      have hNZm : mediatorBlock W' k0 m ≠ 0 := fun hZ => by simp [hZ, frobSq] at hFrobM
      have hNZq_s : mediatorBlock (swapWholeMatrix W') k0 q ≠ 0 := fun hZ =>
        hNZk0 (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hZ)
      have hFrobM_s : frobSq (mediatorBlock (swapWholeMatrix W') k0 m) = 1 := by
        rw [frobSq_swapWholeMatrix]; exact hFrobM
      obtain ⟨m1', r0', r1', UA', V0', V1', R00', R10', hm1', hr01', hUAL', hUAR', hV0L', hV0R',
        hV1L', hV1R', hR00', hR10', hRorth', hSuppCol', hSuppRow', hW00', hW01', hW10', hW11'⟩ := hB2'
      have hk : k0 = r0' ∨ k0 = r1' := by by_contra h; push_neg at h; exact hNZq_s (hSuppCol' k0 h.1 h.2).1
      have hNZm_s : mediatorBlock (swapWholeMatrix W') k0 m ≠ 0 := fun hZ =>
        hNZm (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hZ)
      have hmIn : m = q ∨ m = m1' := by
        by_contra h; push_neg at h
        rcases hk with rfl | rfl
        · exact hNZm_s (hSuppRow' m h.1 h.2).1
        · exact hNZm_s (hSuppRow' m h.1 h.2).2
      rcases hmIn with rfl | rfl
      · have h2 := frobSq_colRayA2_nonzero ⟨m1', r0', r1', UA', V0', V1', R00', R10', hm1', hr01',
          hUAL', hUAR', hV0L', hV0R', hV1L', hV1R', hR00', hR10', hRorth', hSuppCol', hSuppRow',
          hW00', hW01', hW10', hW11'⟩ hNZm_s
        linarith
      · have hA2_m1 := colRayA2_symm_partner hm1' hr01' hUAL' hUAR' hV0L' hV0R' hV1L' hV1R'
          hR00' hR10' hRorth' hSuppCol' hSuppRow' hW00' hW01' hW10' hW11'
        have h2 := frobSq_colRayA2_nonzero hA2_m1 hNZm_s
        linarith
    · -- `ColRayAB4 W' q` immediately gives `RowRayAB4 W' k0`!
      obtain ⟨r4, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp4, _, _, _, _, _, hRows4, _⟩ := hAB4'
      have hIn : ∃ a b, k0 = r4 a b := by by_contra h; push_neg at h; exact hNZk0 (hSupp4 k0 h)
      obtain ⟨a, b, rfl⟩ := hIn
      exact hRows4 a b

/-! ### Section 3: Killing `ColHalfMergeB k0_h` Paired with a `RowRayAB4` Row `r a0 b0` of `ColRayAB4 W m` -/

/-- Exact complex arithmetic contradiction:
Given `a_q, b_q > 0` (`a_q + b_q = 1/2`), `0 < r_0 < 1/2`, `‖x0‖ = 1`, `‖x1‖ ≤ 1`,
and `1/(2√2) + (1/4) x0 + (1/4) x1 = 0`:
- If `a_q * x0 = -(r_0 / √2)`, impossible (since `x0 = -1` forces `‖x1‖ = √2 - 1 ∉ {0, 1}`).
- If `‖σ0‖ = ‖σ1‖ = 1`, `1/(2√2) + (1/4)(σ0 * x0) + (1/4)(σ1 * x1) = 0`, and
  `(a_q + σ0 * b_q) * x0 = -(r_0 / √2)`, impossible (since `Re(x0) = Re(σ0 * x0) = -1/√2`
  forces `r_0 = 1/2`, contradicting `r_0 < 1/2`). -/
lemma halfMergeB_sqrt2_quarter_contradiction
    {aq bq r0 : ℝ} {x0 x1 : ℂ}
    (haq : 0 < aq) (hbq : 0 < bq) (hab : aq + bq = (2 : ℝ)⁻¹)
    (hr0_pos : 0 < r0) (hr0_lt : r0 < (2 : ℝ)⁻¹)
    (hx0 : ‖x0‖ = 1) (hx1 : ‖x1‖ = 0 ∨ ‖x1‖ = 1)
    (hSumM : ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) + (4 : ℂ)⁻¹ * x0 + (4 : ℂ)⁻¹ * x1 = 0)
    (hAdj : ((aq : ℂ) * x0 = -((r0 / Real.sqrt 2 : ℝ) : ℂ)) ∨
      ∃ (σ0 σ1 : ℂ), ‖σ0‖ = 1 ∧ ‖σ1‖ = 1 ∧
        ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) + (4 : ℂ)⁻¹ * (σ0 * x0) + (4 : ℂ)⁻¹ * (σ1 * x1) = 0 ∧
        ((aq : ℂ) + σ0 * (bq : ℂ)) * x0 = -((r0 / Real.sqrt 2 : ℝ) : ℂ)) :
    False := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hXsum : x0 + x1 = -((Real.sqrt 2 : ℝ) : ℂ) := by
    have hMul := congrArg (fun z : ℂ => 4 * z) hSumM
    have h4 : (4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hR : (4 : ℝ) * (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
        have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2pos
        field_simp [hsne]; nlinarith [hs2sq]
      exact_mod_cast hR
    linear_combination hMul - h4
  rcases hAdj with hReal | ⟨σ0, σ1, hσ0, hσ1, hSumB, hAdjB⟩
  · -- `x0` is negative real with `‖x0‖ = 1`, so `x0 = -1`!
    have hx0_im : x0.im = 0 := by
      have hIm := congrArg Complex.im hReal
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.neg_im, neg_zero] at hIm
      exact (mul_eq_zero.mp hIm).resolve_left (ne_of_gt haq)
    have hx0_re_neg : x0.re < 0 := by
      have hRe := congrArg Complex.re hReal
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.neg_re] at hRe
      have hNeg : -(r0 / Real.sqrt 2) < 0 := neg_lt_zero.mpr (div_pos hr0_pos hs2pos)
      nlinarith
    have hx0_re : x0.re = -1 := by
      have hN : x0.re ^ 2 + x0.im ^ 2 = 1 := by
        have h1 : Complex.normSq x0 = 1 := by rw [Complex.normSq_eq_norm_sq, hx0]; norm_num
        rw [Complex.normSq_apply] at h1; simpa [pow_two] using h1
      rw [hx0_im] at hN; nlinarith
    have hx0_eq : x0 = -1 := Complex.ext (by simpa using hx0_re) (by simpa using hx0_im)
    have hx1_eq : x1 = ((1 - Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast; linear_combination hXsum - hx0_eq
    have hx1_norm : ‖x1‖ = Real.sqrt 2 - 1 := by
      rw [hx1_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith [hs2sq, hs2pos])]
      ring
    rcases hx1 with h0 | h1
    · rw [hx1_norm] at h0; nlinarith [hs2sq, hs2pos]
    · rw [hx1_norm] at h1; nlinarith [hs2sq, hs2pos]
  · -- Both `x0 + x1 = -√2` and `σ0 x0 + σ1 x1 = -√2` on the unit circle force `Re(x0) = Re(σ0 x0) = -1/√2`!
    have hYsum : σ0 * x0 + σ1 * x1 = -((Real.sqrt 2 : ℝ) : ℂ) := by
      have hMul := congrArg (fun z : ℂ => 4 * z) hSumB
      have h4 : (4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
        have hR : (4 : ℝ) * (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
          have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2pos
          field_simp [hsne]; nlinarith [hs2sq]
        exact_mod_cast hR
      linear_combination hMul - h4
    have hx1_one : ‖x1‖ = 1 := by
      rcases hx1 with h0 | h1
      · have hx1z : x1 = 0 := norm_eq_zero.mp h0
        rw [hx1z, add_zero] at hXsum
        have hN := congrArg norm hXsum
        rw [hx0, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs2pos)] at hN
        nlinarith [hs2sq, hs2pos]
      · exact h1
    have hUnitRe : ∀ (u v : ℂ), ‖u‖ = 1 → ‖v‖ = 1 → u + v = -((Real.sqrt 2 : ℝ) : ℂ) →
        u.re = -(Real.sqrt 2)⁻¹ := by
      intro u v hu hv huv
      have hvEq : v = -((Real.sqrt 2 : ℝ) : ℂ) - u := by linear_combination huv
      have hNu : u.re ^ 2 + u.im ^ 2 = 1 := by
        have h1 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
        rw [Complex.normSq_apply] at h1; simpa [pow_two] using h1
      have hNv : v.re ^ 2 + v.im ^ 2 = 1 := by
        have h1 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
        rw [Complex.normSq_apply] at h1; simpa [pow_two] using h1
      have hv_re : v.re = -Real.sqrt 2 - u.re := by rw [hvEq]; simp
      have hv_im : v.im = -u.im := by rw [hvEq]; simp
      rw [hv_re, hv_im] at hNv
      have hLin : 2 * Real.sqrt 2 * u.re = -2 := by nlinarith [hs2sq, hNu, hNv]
      field_simp; linarith
    have hx0_re : x0.re = -(Real.sqrt 2)⁻¹ := hUnitRe x0 x1 hx0 hx1_one hXsum
    have hσx0_re : (σ0 * x0).re = -(Real.sqrt 2)⁻¹ :=
      hUnitRe (σ0 * x0) (σ1 * x1) (by rw [norm_mul, hσ0, hx0, mul_one])
        (by rw [norm_mul, hσ1, hx1_one, mul_one]) hYsum
    have hAdjRe := congrArg Complex.re hAdjB
    have hLhs : (((aq : ℂ) + σ0 * (bq : ℂ)) * x0).re = -(2 * Real.sqrt 2)⁻¹ := by
      have hExp : ((aq : ℂ) + σ0 * (bq : ℂ)) * x0 = (aq : ℂ) * x0 + (bq : ℂ) * (σ0 * x0) := by ring
      rw [hExp, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hx0_re, hσx0_re]
      calc aq * -(Real.sqrt 2)⁻¹ + bq * -(Real.sqrt 2)⁻¹ = -(aq + bq) * (Real.sqrt 2)⁻¹ := by ring
        _ = -(2 * Real.sqrt 2)⁻¹ := by rw [hab]; field_simp
    rw [hLhs, Complex.neg_re, Complex.ofReal_re] at hAdjRe
    have hr0_eq : r0 = (2 : ℝ)⁻¹ := by
      have h1 : r0 / Real.sqrt 2 = (2 * Real.sqrt 2)⁻¹ := by linarith
      have h2 := congrArg (fun t => t * Real.sqrt 2) h1
      field_simp at h2; linarith
    linarith

/-- Helper: `det(reducedB ω) > 0` + `Tr(reducedB ω) = 1` + `r0^2 / ‖redB *ᵥ wB‖^2 = 1/2` forces `r0 < 1/2`! -/
lemma redB_quad_lt_half_of_half_ratio
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {wB wBp : Qubit → ℂ}
    (hwB : ∑ d : Qubit, star (wB d) * wB d = 1)
    (hwBp : ∑ d : Qubit, star (wBp d) * wBp d = 1)
    (hwBorth : ∑ d : Qubit, star (wB d) * wBp d = 0)
    (hRatio : 2 * (star wB ⬝ᵥ (reducedB ctx.ω.matrix).mulVec wB).re ^ 2 =
      ∑ d : Qubit, ‖(reducedB ctx.ω.matrix).mulVec wB d‖ ^ 2) :
    0 < (star wB ⬝ᵥ (reducedB ctx.ω.matrix).mulVec wB).re ∧
    (star wB ⬝ᵥ (reducedB ctx.ω.matrix).mulVec wB).re < (2 : ℝ)⁻¹ := by
  let M : CMatrix Qubit Qubit := reducedB ctx.ω.matrix
  let U : CMatrix Qubit Qubit := fun d j => if j = 0 then wB d else wBp d
  have hUL : Uᴴ * U = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hwB
    · simpa using hwBorth
    · have hs := congrArg star hwBorth
      simpa [star_sum, star_mul', mul_comm, Fin.sum_univ_two] using hs
    · simpa using hwBp
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hRedPos := reducedB_posDef data
  have hHerm : M.IsHermitian := hRedPos.isHermitian
  -- In the `{wB, wBp}` ONB, `M' := Uᴴ * M * U` is `2×2` Hermitian PosDef with trace `1`!
  let M' : CMatrix Qubit Qubit := Uᴴ * M * U
  have hM'tr : M' 0 0 + M' 1 1 = 1 := by
    have hT : Matrix.trace M' = Matrix.trace M := by
      rw [show M' = Uᴴ * (M * U) by simp [M', Matrix.mul_assoc], Matrix.trace_mul_comm,
        Matrix.mul_assoc, hUR, Matrix.mul_one]
    have hTrM : Matrix.trace M = 1 := by
      have h1 : M = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
        calc M = (VB * VBᴴ) * M * (VB * VBᴴ) := by rw [data.hVB2]; simp
          _ = VB * (VBᴴ * M * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
          _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
      have hTr1 : Matrix.trace M = Matrix.trace (Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)]) := by
        rw [h1, Matrix.trace_mul_cycle, data.hVB1, Matrix.one_mul]
      have hTrOm : Matrix.trace M = Matrix.trace ctx.ω.matrix := by
        simp only [M, reducedB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      rw [hTrOm, ctx.ω.trace_one]
    have hEq := hT.trans hTrM
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hEq
  have hM'det : 0 < (M'.det).re := by
    have hDetEq : M'.det = M.det := by
      rw [show M' = Uᴴ * (M * U) by simp [M', Matrix.mul_assoc], Matrix.det_mul, Matrix.det_mul,
        mul_left_comm, ← Matrix.det_mul, hUL, Matrix.det_one, mul_one]
    rw [hDetEq]
    have h1 : M = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
      calc M = (VB * VBᴴ) * M * (VB * VBᴴ) := by rw [data.hVB2]; simp
        _ = VB * (VBᴴ * M * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
        _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
    rw [h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, data.hVB2, Matrix.det_one,
      one_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos data.hdB0 data.hdB1
  have hM'00 : M' 0 0 = star wB ⬝ᵥ M.mulVec wB := by
    simp only [M', U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Fin.sum_univ_two, ite_true]; ring
  have hM'00_real : (M' 0 0).im = 0 := by
    have hH : M'.IsHermitian := by
      rw [Matrix.IsHermitian, show M'ᴴ = Uᴴ * Mᴴ * U by simp [M', Matrix.mul_assoc], hHerm.eq]
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hM'11_real : (M' 1 1).im = 0 := by
    have hH : M'.IsHermitian := by
      rw [Matrix.IsHermitian, show M'ᴴ = Uᴴ * Mᴴ * U by simp [M', Matrix.mul_assoc], hHerm.eq]
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hM'10 : M' 0 1 = star (M' 1 0) := by
    have hH : M'.IsHermitian := by
      rw [Matrix.IsHermitian, show M'ᴴ = Uᴴ * Mᴴ * U by simp [M', Matrix.mul_assoc], hHerm.eq]
    exact (congrFun (congrFun hH.eq 0) 1).symm
  have hNormSq : ∑ d : Qubit, ‖M.mulVec wB d‖ ^ 2 = (M' 0 0).re ^ 2 + ‖M' 1 0‖ ^ 2 := by
    have hC : ((∑ d : Qubit, ‖M.mulVec wB d‖ ^ 2 : ℝ) : ℂ) =
        M' 0 0 * star (M' 0 0) + M' 1 0 * star (M' 1 0) := by
      have hL : ((∑ d : Qubit, ‖M.mulVec wB d‖ ^ 2 : ℝ) : ℂ) =
          star (M.mulVec wB) ⬝ᵥ M.mulVec wB := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun d _ => (star_mul_self_eq_norm_sq _).symm
      rw [hL]
      have hMU : star (M.mulVec wB) ⬝ᵥ M.mulVec wB = star (Uᴴ.mulVec (M.mulVec wB)) ⬝ᵥ Uᴴ.mulVec (M.mulVec wB) := by
        calc _ = star (M.mulVec wB) ⬝ᵥ (U * Uᴴ).mulVec (M.mulVec wB) := by rw [hUR, Matrix.one_mulVec]
          _ = _ := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hMU]
      have hAt0 : Uᴴ.mulVec (M.mulVec wB) 0 = M' 0 0 := by
        simp only [M', U, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, ite_true]; ring
      have hAt1 : Uᴴ.mulVec (M.mulVec wB) 1 = M' 1 0 := by
        simp only [M', U, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, hAt0, hAt1]; ring
    have hRe := congrArg Complex.re hC
    have h0 : (M' 0 0 * star (M' 0 0)).re = (M' 0 0).re ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply, hM'00_real]
      ring
    have h1 : (M' 1 0 * star (M' 1 0)).re = ‖M' 1 0‖ ^ 2 := by
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.ofReal_re, Complex.add_re, h0, h1] at hRe; exact hRe
  have hr0_pos : 0 < (M' 0 0).re := by
    rw [hM'00]
    have hwBne : wB ≠ 0 := fun h0 => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h0 d)
    have h2 := typeII_M01_quad_re_pos data 0 0 hwBne
    have hEq : omegaBlockB ctx.ω.matrix 0 0 = ((2 : ℂ)⁻¹) • M := by
      ext d1 d2; simpa [omegaBlockB, M, smul_eq_mul] using data.hDiagA 0 d1 d2
    rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have hRe : ((2 : ℂ)⁻¹ * (star wB ⬝ᵥ M.mulVec wB)).re = (2 : ℝ)⁻¹ * (star wB ⬝ᵥ M.mulVec wB).re := by
      have h2c : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h2c, Complex.re_ofReal_mul]
    rw [hRe] at h2; linarith
  have hDetRe : (M'.det).re = (M' 0 0).re * (1 - (M' 0 0).re) - ‖M' 1 0‖ ^ 2 := by
    rw [Matrix.det_fin_two, hM'10]
    have h11 : (M' 1 1).re = 1 - (M' 0 0).re := by
      have := congrArg Complex.re hM'tr; simp at this; linarith
    have hP1 : (M' 0 0 * M' 1 1).re = (M' 0 0).re * (1 - (M' 0 0).re) := by
      rw [Complex.mul_re, hM'00_real, hM'11_real, h11]; ring
    have hP2 : (star (M' 1 0) * M' 1 0).re = ‖M' 1 0‖ ^ 2 := by
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.sub_re, hP1, hP2]
  rw [hM'00] at hr0_pos hNormSq hDetRe
  rw [hNormSq] at hRatio
  have hM10sq : ‖M' 1 0‖ ^ 2 = (star wB ⬝ᵥ M.mulVec wB).re ^ 2 := by linarith
  rw [hM10sq] at hDetRe
  refine ⟨hr0_pos, ?_⟩
  nlinarith

omit [Nonempty B] in
private lemma autoColRankGe3_supp_card_le_four {W : JointMat} {m : Bus}
    (hAuto : AutoColRankGe3 W m) :
    (Finset.univ.filter (fun row : Bus => mediatorBlock W row m ≠ 0)).card ≤ 4 := by
  rcases hAuto with hSole | hA2 | hB2 | hAB4 | hHMA | hHMB
  · obtain ⟨r0, hSupp, _⟩ := hSole
    calc _ ≤ ({r0} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_singleton]; by_contra hne; exact hr (hSupp row hne))
      _ ≤ 4 := by simp
  · obtain ⟨_, r0, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp, _⟩ := hA2
    calc _ ≤ ({r0, r1} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne; push_neg at hne
            exact hr (hSupp row hne.1 hne.2).1)
      _ ≤ 4 := le_trans (Finset.card_le_two) (by norm_num)
  · obtain ⟨_, r0, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp, _⟩ := hB2
    calc _ ≤ ({r0, r1} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne; push_neg at hne
            have h0 := (hSupp row hne.1 hne.2).1
            exact hr (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero h0))
      _ ≤ 4 := le_trans (Finset.card_le_two) (by norm_num)
  · obtain ⟨r, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp, _⟩ := hAB4
    calc _ ≤ ({r 0 0, r 0 1, r 1 0, r 1 1} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne; push_neg at hne
            exact hr (hSupp row (fun a b => by
              rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
              · exact hne.1
              · exact hne.2.1
              · exact hne.2.2.1
              · exact hne.2.2.2)))
      _ ≤ 4 := by
            calc ({r 0 0, r 0 1, r 1 0, r 1 1} : Finset Bus).card
                ≤ ({r 0 1, r 1 0, r 1 1} : Finset Bus).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({r 1 0, r 1 1} : Finset Bus).card + 1 + 1 := by linarith [Finset.card_insert_le (r 0 1) {r 1 0, r 1 1}]
              _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := r 1 0) (b := r 1 1)]
              _ = 4 := by norm_num
  · obtain ⟨_, _, k0, l0, l1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp, _⟩ := hHMA
    calc _ ≤ ({k0, l0, l1} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne; push_neg at hne
            exact hr (hSupp row hne.1 hne.2.1 hne.2.2).1)
      _ ≤ 4 := by
            calc ({k0, l0, l1} : Finset Bus).card ≤ ({l0, l1} : Finset Bus).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := l0) (b := l1)]
              _ ≤ 4 := by norm_num
  · obtain ⟨_, _, k0, l0, l1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSupp, _⟩ := hHMB
    calc _ ≤ ({k0, l0, l1} : Finset Bus).card := Finset.card_le_card (fun row hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne; push_neg at hne
            have h0 := (hSupp row hne.1 hne.2.1 hne.2.2).1
            exact hr (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero h0))
      _ ≤ 4 := by
            calc ({k0, l0, l1} : Finset Bus).card ≤ ({l0, l1} : Finset Bus).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := l0) (b := l1)]
              _ ≤ 4 := by norm_num

private lemma colHalfMergeB_case2d_both
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W W' : JointMat} (hW'mem : W' ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat}
    {m q qA cB k0 k1 k0_h l0_h l1_h r0' r1' kl0 kl0' kl1 kl1' : Bus}
    {r : Qubit → Qubit → Bus} {a0 b0 a1 b1 a2 b2 s t0 : Qubit}
    {vB vBperp wB wBp : Qubit → ℂ} {η : Qubit → Qubit → ℂ}
    {ψ : Qubit → Qubit → Path → ℂ} {R0 : CMatrix Qubit Path}
    {z00 z10 z01 z11 w00 w10 w01 w11 u00 u10 u01 u11 ηq0 ηq1 ηcB φm φq C_l0 : ℂ}
    {ψq0 ψq1 : Path → ℂ}
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hφm : ‖φm‖ = 1) (hφq : ‖φq‖ = 1) (hηcB : ‖ηcB‖ = 1)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * (φm * uY t0 c) * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hRowL0 : RowRayAB4 W l0_h) (hRowL1 : RowRayAB4 W l1_h)
    (hmq : m ≠ q) (hcBm : cB ≠ m) (hcBq : cB ≠ q) (hcBqA : cB ≠ qA)
    (hl01 : l0_h ≠ l1_h) (hr0_l0 : r a0 b0 ≠ l0_h) (hr0_l1 : r a0 b0 ≠ l1_h)
    (hShared : r0' ≠ l1_h) (hr0'_ne : r0' ≠ l0_h) (hr1'_ne : r1' ≠ l1_h) (hr1'_l0 : r1' ≠ l0_h)
    (hkl0_neq : kl0 ≠ k0 ∧ kl0 ≠ k1 ∧ kl0' ≠ k0 ∧ kl0' ≠ k1)
    (hkl1_neq : kl1 ≠ k0 ∧ kl1 ≠ k1 ∧ kl1' ≠ k0 ∧ kl1' ≠ k1 ∧ kl1 ≠ kl0 ∧ kl1 ≠ kl0' ∧ kl1' ≠ kl0 ∧ kl1' ≠ kl0')
    (hwB : ∑ d, star (wB d) * wB d = 1) (hwBp : ∑ d, star (wBp d) * wBp d = 1)
    (hwBorth : ∑ d, star (wB d) * wBp d = 0)
    (hR0 : R0 * R0ᴴ = 1)
    (hηq0 : ‖ηq0‖ = 1) (hηq1 : ‖ηq1‖ = 1)
    (hψq0 : ∑ p, star (ψq0 p) * ψq0 p = 1) (hψq1 : ∑ p, star (ψq1 p) * ψq1 p = 1)
    (hPq0 : ∑ x1 : Path, ∑ x2 : Path, star (ψq0 x1) * ctx.ω.matrix x1 x2 * ψq0 x2 = (4 : ℂ)⁻¹)
    (hPq1 : ∑ x1 : Path, ∑ x2 : Path, star (ψq1 x1) * ctx.ω.matrix x1 x2 * ψq1 x2 = (4 : ℂ)⁻¹)
    (hR0_om : R0 * ctx.ω.matrix * R0ᴴ = ((2 : ℂ)⁻¹) • Matrix.vecMulVec wB (star wB))
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qA → mediatorBlock W k0_h c = 0)
    (hWl0q : ∀ x y c d, W ((c, d), l0_h) ((x, y), q) = ηq0 * (φq * uY t0 c) * wB d * star (ψq0 (x, y)))
    (hWl1q : ∀ x y c d, W ((c, d), l1_h) ((x, y), q) = ηq1 * (φq * uY t0 c) * wB d * star (ψq1 (x, y)))
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k c1 c2 x1 x2, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1)
    (hw00 : ‖w00‖ = 1) (hw01 : ‖w01‖ = 1) (hu00 : ‖u00‖ = 1) (hu01 : ‖u01‖ = 1)
    (hG0 : ∀ a c m', g (c, m') (a, r a0 b0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hGl0 : ∀ a c m', g (c, m') (a, l0_h) =
      uY (1 - s) c * (if m' = kl0 then w00 * star (uY t0 a) else if m' = kl0' then w10 * star (uY (1 - t0) a) else 0))
    (hGl0' : ∀ a c m', g (c, m') (a, r0') =
      uY (1 - (1 - s)) c * (if m' = kl0 then w01 * star (uY t0 a) else if m' = kl0' then w11 * star (uY (1 - t0) a) else 0))
    (hGl1 : ∀ a c m', g (c, m') (a, l1_h) =
      uY (1 - s) c * (if m' = kl1 then u00 * star (uY t0 a) else if m' = kl1' then u10 * star (uY (1 - t0) a) else 0))
    (hGl1' : ∀ a c m', g (c, m') (a, r1') =
      uY (1 - (1 - s)) c * (if m' = kl1 then u01 * star (uY t0 a) else if m' = kl1' then u11 * star (uY (1 - t0) a) else 0))
    (hK0 : ∀ c d x y c', W' ((c, d), k0) ((x, y), c') =
      uY s c * z00 * (∑ a', star (uY t0 a') * W ((a', d), r a0 b0) ((x, y), c')) +
      uY (1 - s) c * z01 * (∑ a', star (uY t0 a') * W ((a', d), k0_h) ((x, y), c')))
    (hK1 : ∀ c d x y c', W' ((c, d), k1) ((x, y), c') =
      uY s c * z10 * (∑ a', star (uY (1 - t0) a') * W ((a', d), r a0 b0) ((x, y), c')) +
      uY (1 - s) c * z11 * (∑ a', star (uY (1 - t0) a') * W ((a', d), k0_h) ((x, y), c')))
    (hKl0 : ∀ c d x y c', W' ((c, d), kl0) ((x, y), c') =
      uY (1 - s) c * w00 * (∑ a', star (uY t0 a') * W ((a', d), l0_h) ((x, y), c')) +
      uY (1 - (1 - s)) c * w01 * (∑ a', star (uY t0 a') * W ((a', d), r0') ((x, y), c')))
    (hKl1 : ∀ c d x y c', W' ((c, d), kl1) ((x, y), c') =
      uY (1 - s) c * u00 * (∑ a', star (uY t0 a') * W ((a', d), l1_h) ((x, y), c')) +
      uY (1 - (1 - s)) c * u01 * (∑ a', star (uY t0 a') * W ((a', d), r1') ((x, y), c')))
    (hK0_three : ∀ c', c' ≠ q → c' ≠ m → c' ≠ cB → mediatorBlock W' k0 c' = 0)
    (hK1_cB : mediatorBlock W' k1 cB = 0)
    (hWk0_q : ∀ c d x y, W' ((c, d), k0) ((x, y), q) = uY (1 - s) c * z01 * φq * R0 d (x, y))
    (hWk0_m : ∀ c d x y, W' ((c, d), k0) ((x, y), m) = z00 * η a0 b0 * φm * uY s c * vB d * star (ψ a0 b0 (x, y)))
    (hWk0_cB : ∀ c d x y, W' ((c, d), k0) ((x, y), cB) = z00 * ηcB * φm * uY s c * vBperp d * star (ψ a0 b0 (x, y)))
    (hWkl0_q : ∀ c d x y, W' ((c, d), kl0) ((x, y), q) = (w00 * ηq0 * φq) * uY (1 - s) c * wB d * star (ψq0 (x, y)))
    (hWkl1_q : ∀ c d x y, W' ((c, d), kl1) ((x, y), q) = (u00 * ηq1 * φq) * uY (1 - s) c * wB d * star (ψq1 (x, y)))
    (hr0'_eq : r0' = r a1 b1) (hr1'_eq : r1' = r a2 b2)
    (hPsi_rs : ∀ p, ψ a0 b0 p = R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) *
      (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec wB d) p)
    (hFwd_3rows : ∀ (x : Bus), x ≠ q →
      mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 x)ᴴ +
      mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 x)ᴴ +
      mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 x)ᴴ = 0)
    (hFwd_k0_q_x : ∀ (x : Bus) (ηx : ℂ) (vx : Qubit → ℂ), (∑ d, star (vx d) * vx d = 1) →
      (∀ c d a b, W' ((c, d), k0) ((a, b), x) = z00 * ηx * φm * uY s c * vx d * star (ψ a0 b0 (a, b))) →
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 x)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vx d2 =
      z01 * φq * star (z00 * ηx * φm) * ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2)
    (hConQM :
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) +
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) +
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) = 0)
    (hT0_eq : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
      (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 =
      (w00 * ηq0 * φq) * star (w01 * η a1 b1 * φm) * ∑ p1 : Path, ∑ p2 : Path, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψ a1 b1 p2)
    (hT1_eq : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
      (mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 =
      (u00 * ηq1 * φq) * star (u01 * η a2 b2 * φm) * ∑ p1 : Path, ∑ p2 : Path, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψ a2 b2 p2) :
    False := by
  have hKl0' : ∀ c d x y c', W' ((c, d), kl0) ((x, y), c') =
      uY (1 - s) c * w00 * (∑ a', star (uY t0 a') * W ((a', d), l0_h) ((x, y), c')) +
      uY s c * w01 * (∑ a', star (uY t0 a') * W ((a', d), r0') ((x, y), c')) := by
    simpa [sub_sub_cancel] using hKl0
  have hKl1' : ∀ c d x y c', W' ((c, d), kl1) ((x, y), c') =
      uY (1 - s) c * u00 * (∑ a', star (uY t0 a') * W ((a', d), l1_h) ((x, y), c')) +
      uY s c * u01 * (∑ a', star (uY t0 a') * W ((a', d), r1') ((x, y), c')) := by
    simpa [sub_sub_cancel] using hKl1
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
  have huY_orth_t1 : ∑ a' : Qubit, star (uY (1 - t0) a') * uY t0 a' = 0 := by
    have hne : 1 - t0 ≠ t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - t0) t0
  have huY_orth_s0 : ∑ c : Qubit, star (uY s c) * uY (1 - s) c = 0 := by
    have hne : s ≠ 1 - s := by rcases qubit_cases s with rfl | rfl <;> decide
    simpa [hne] using uY_orth s (1 - s)
  have huY_orth_s1 : ∑ c : Qubit, star (uY (1 - s) c) * uY s c = 0 := by
    have hne : 1 - s ≠ s := by rcases qubit_cases s with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - s) s
  have hCS_q : ∀ (u v : Path → ℂ),
      (∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * u p2 = (4 : ℂ)⁻¹) →
      (∑ p1 : Path, ∑ p2 : Path, star (v p1) * ctx.ω.matrix p1 p2 * v p2 = (4 : ℂ)⁻¹) →
      ‖∑ p1 : Path, ∑ p2 : Path, star (u p1) * ctx.ω.matrix p1 p2 * v p2‖ ≤ (4 : ℝ)⁻¹ :=
    fun _ _ hu hv => omega_cauchy_schwarz_quarter hu hv
  -- Now `omegaBlockB ω (1-s) (1-s) = (1/2) • reducedB ω`!
  have hOmRed : omegaBlockB ctx.ω.matrix (1 - s) (1 - s) = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
    ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA (1 - s) d1 d2
  -- Let `rvec := (reducedB ω).mulVec wB` and `rnorm := √(∑ d, ‖rvec d‖²) > 0`!
  let rvec : Qubit → ℂ := (reducedB ctx.ω.matrix).mulVec wB
  let r0_val : ℝ := (star wB ⬝ᵥ rvec).re
  have hrvec_ne : rvec ≠ 0 := by
    intro h0
    have hOm0 : (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec wB = 0 := by
      rw [hOmRed, Matrix.smul_mulVec]; change ((2 : ℂ)⁻¹) • rvec = 0; rw [h0, smul_zero]
    have hwBne : wB ≠ 0 := fun h' => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h' d)
    exact typeII_M01_det_ne_zero data (1 - s) (1 - s) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wB, hwBne, hOm0⟩)
  have hrnorm_sq_pos : 0 < ∑ d : Qubit, ‖rvec d‖ ^ 2 := by
    have hEx : ∃ d, rvec d ≠ 0 := by by_contra h; push_neg at h; exact hrvec_ne (funext h)
    obtain ⟨d0, hd0⟩ := hEx
    have h1 : 0 < ‖rvec d0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    have h2 : ‖rvec d0‖ ^ 2 ≤ ∑ d : Qubit, ‖rvec d‖ ^ 2 :=
      Finset.single_le_sum (f := fun d : Qubit => ‖rvec d‖ ^ 2) (fun d _ => sq_nonneg _) (Finset.mem_univ d0)
    linarith
  let rnorm : ℝ := Real.sqrt (∑ d : Qubit, ‖rvec d‖ ^ 2)
  have hrnorm_pos : 0 < rnorm := Real.sqrt_pos.mpr hrnorm_sq_pos
  -- From `hPsi_rs`, `ψ a0 b0 = ξ • (rnorm⁻¹ • R0ᴴ *ᵥ rvec)` with `‖ξ‖ = 1`!
  let ξ : ℂ := (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) * (2 : ℂ)⁻¹ * (rnorm : ℂ)
  have hPsi_rvec : ∀ p, ψ a0 b0 p = (ξ / (rnorm : ℂ)) * R0ᴴ.mulVec rvec p := fun p => by
    rw [hPsi_rs p, hOmRed, Matrix.smul_mulVec]
    have hrne : (rnorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrnorm_pos)
    change (R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) * ((2 : ℂ)⁻¹ * rvec d))) p = _
    simp only [ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hrne]; ring
  have hξ_norm : ‖ξ‖ = 1 := by
    have hRvec_norm : ∑ p : Path, star (R0ᴴ.mulVec rvec p) * R0ᴴ.mulVec rvec p = ((rnorm ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ p : Path, star (R0ᴴ.mulVec rvec p) * R0ᴴ.mulVec rvec p = ∑ d : Qubit, star (rvec d) * rvec d := by
        have hQ := quad_vec_R_pull R0 (1 : CMatrix Path Path) rvec rvec
        rw [Matrix.mul_one, hR0] at hQ
        have hL : ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec rvec p1) * (1 : CMatrix Path Path) p1 p2 * R0ᴴ.mulVec rvec p2 =
            ∑ p : Path, star (R0ᴴ.mulVec rvec p) * R0ᴴ.mulVec rvec p := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.sum_eq_single p1]
          · simp [Matrix.one_apply_eq]
          · intro p2 _ hp2; simp [Matrix.one_apply_ne (Ne.symm hp2)]
          · intro h; exact (h (Finset.mem_univ p1)).elim
        rw [hL] at hQ
        rw [hQ]; simp [Matrix.one_apply, Fin.sum_univ_two]
      rw [h1, show rnorm ^ 2 = ∑ d : Qubit, ‖rvec d‖ ^ 2 from Real.sq_sqrt (le_of_lt hrnorm_sq_pos), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => star_mul_self_eq_norm_sq _
    have h1 : ∑ p : Path, star (ψ a0 b0 p) * ψ a0 b0 p =
        (star (ξ / (rnorm : ℂ)) * (ξ / (rnorm : ℂ))) * ∑ p : Path, star (R0ᴴ.mulVec rvec p) * R0ᴴ.mulVec rvec p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hPsi_rvec p, star_mul']; ring
    have hψ1 : ∑ p : Path, star (ψ a0 b0 p) * ψ a0 b0 p = 1 := by simpa using hψ a0 b0 a0 b0
    rw [hψ1, hRvec_norm] at h1
    have hRe := congrArg Complex.re h1
    have hrne : (rnorm : ℝ) ≠ 0 := ne_of_gt hrnorm_pos
    have hR : ((star (ξ / (rnorm : ℂ)) * (ξ / (rnorm : ℂ))) * ((rnorm ^ 2 : ℝ) : ℂ)).re = ‖ξ‖ ^ 2 := by
      rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hrnorm_pos), div_pow]
      field_simp [hrne]
    rw [hR, Complex.one_re] at hRe; nlinarith [norm_nonneg ξ]
  -- Compute `⟨ψ a0 b0 | ω | ψ a0 b0⟩ = 1/4` to get `2 * r0_val² = rnorm²`, hence `0 < r0_val < 1/2`!
  have hr0_real : (star wB ⬝ᵥ rvec).im = 0 := by
    have hH := (reducedB_posDef data).isHermitian
    have h1 : star (star wB ⬝ᵥ rvec) = star wB ⬝ᵥ rvec := by
      have h2 : ∀ d1 d2, star (reducedB ctx.ω.matrix d2 d1) = reducedB ctx.ω.matrix d1 d2 := fun d1 d2 => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq d1) d2
      simp only [rvec, dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
      rw [h2 0 0, h2 0 1, h2 1 0, h2 1 1]; ring
    have hIm := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at hIm; linarith
  have hr0_eq_c : star wB ⬝ᵥ rvec = (r0_val : ℂ) := Complex.ext rfl hr0_real
  have hRatio : 2 * r0_val ^ 2 = ∑ d : Qubit, ‖rvec d‖ ^ 2 := by
    have hEval : ∑ p1 : Path, ∑ p2 : Path, star (ψ a0 b0 p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2 =
        (2 : ℂ)⁻¹ * ((r0_val ^ 2 / rnorm ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec rvec p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec rvec p2 =
          (2 : ℂ)⁻¹ * (r0_val : ℂ) ^ 2 := by
        calc _ = ∑ d1 : Qubit, ∑ d2 : Qubit, star (rvec d1) * (R0 * ctx.ω.matrix * R0ᴴ) d1 d2 * rvec d2 :=
              quad_vec_R_pull R0 ctx.ω.matrix rvec rvec
          _ = (2 : ℂ)⁻¹ * (star (star wB ⬝ᵥ rvec)) * (star wB ⬝ᵥ rvec) := by
              rw [hR0_om]; simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
                dotProduct, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = (2 : ℂ)⁻¹ * (r0_val : ℂ) ^ 2 := by rw [hr0_eq_c, Complex.star_def, Complex.conj_ofReal]; ring
      calc _ = (star (ξ / (rnorm : ℂ)) * (ξ / (rnorm : ℂ))) *
            ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec rvec p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec rvec p2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi_rvec p1, hPsi_rvec p2, star_mul']; ring
        _ = (2 : ℂ)⁻¹ * ((r0_val ^ 2 / rnorm ^ 2 : ℝ) : ℂ) := by
            rw [h1]
            have hN : star (ξ / (rnorm : ℂ)) * (ξ / (rnorm : ℂ)) = ((rnorm ^ 2 : ℝ)⁻¹ : ℂ) := by
              rw [star_mul_self_eq_norm_sq, norm_div, hξ_norm, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hrnorm_pos), one_div, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow]
            rw [hN]; push_cast; ring
    rw [hP a0 b0] at hEval
    have hRe := congrArg Complex.re hEval
    have h2c : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    have h4c : ((4 : ℂ)⁻¹).re = (4 : ℝ)⁻¹ := by norm_num
    rw [h4c, h2c, ← Complex.ofReal_mul, Complex.ofReal_re] at hRe
    have hrne : rnorm ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hrnorm_pos)
    have hSq : rnorm ^ 2 = ∑ d : Qubit, ‖rvec d‖ ^ 2 := Real.sq_sqrt (le_of_lt hrnorm_sq_pos)
    rw [hSq] at hRe hrne; field_simp [hrne] at hRe; linarith
  obtain ⟨hr0_pos, hr0_lt⟩ := redB_quad_lt_half_of_half_ratio data hwB hwBp hwBorth hRatio
  have hr0_pos' : 0 < r0_val := hr0_pos
  have hrnorm_eq : rnorm = Real.sqrt 2 * r0_val := by
    have h1 : rnorm ^ 2 = (Real.sqrt 2 * r0_val) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hrnorm_sq_pos), mul_pow, Real.sq_sqrt (by norm_num), hRatio]
    nlinarith [hrnorm_pos, mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hr0_pos']
  -- Compute exact `⟨R0ᴴ wB | ω | ψ a0 b0⟩ = ξ * (2√2)⁻¹`!
  have hR0_psi_exact : ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2 =
      ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    calc _ = (ξ / (rnorm : ℂ)) * ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec rvec p2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi_rvec p2]; ring
      _ = (ξ / (rnorm : ℂ)) * ((2 : ℂ)⁻¹ * (r0_val : ℂ)) := by
          congr 1
          calc _ = ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (R0 * ctx.ω.matrix * R0ᴴ) d1 d2 * rvec d2 :=
                quad_vec_R_pull R0 ctx.ω.matrix wB rvec
            _ = (2 : ℂ)⁻¹ * (∑ d, star (wB d) * wB d) * (star wB ⬝ᵥ rvec) := by
                rw [hR0_om]; simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
                  dotProduct, Fin.sum_univ_two]; ring
            _ = (2 : ℂ)⁻¹ * (r0_val : ℂ) := by rw [hwB, hr0_eq_c, mul_one]
      _ = ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
          rw [hrnorm_eq]
          have hrne : (r0_val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0_pos)
          have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          push_cast; field_simp [hrne, hsne]
  -- Now inspect `cB` across the 5 distinct rows `{r a0 b0, r a1 b1, r a2 b2, l0_h, l1_h}`!
  -- First: `cB` touches `RowRayAB4 W (r a0 b0)`, so by `ab4_row_col_const_ray`, on EVERY `RowRayAB4` row
  -- where `cB` is nonzero, `cB` has constant ray `(φm uY t0) ⊗ vBperp`!
  have hCB_const_any : ∀ (row : Bus) (ψrow : Path → ℂ) (vA_row vB_row : Qubit → ℂ) (col0 : Bus) (η0 : ℂ),
      RowRayAB4 W row →
      (∑ p, star (ψrow p) * ψrow p = 1) →
      (∑ c, star (vA_row c) * vA_row c = 1) → (∑ d, star (vB_row d) * vB_row d = 1) →
      ‖η0‖ = 1 →
      (∀ x y c d, W ((c, d), row) ((x, y), col0) = η0 * vA_row c * vB_row d * star (ψrow (x, y))) →
      mediatorBlock W row cB = 0 ∨
      ∃ ηcb : ℂ, ‖ηcb‖ = 1 ∧ ∀ x y c d, W ((c, d), row) ((x, y), cB) =
        ηcb * (φm * uY t0 c) * vBperp d * star (ψrow (x, y)) := by
    have hNZ0 : mediatorBlock W (r a0 b0) cB ≠ 0 := by
      intro hZ
      have hK0z : mediatorBlock W' k0 cB = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k0) ((x, y), cB) = 0; rw [hK0]
        have hz0 : ∀ a', W ((a', d), r a0 b0) ((x, y), cB) = 0 := fun a' => congrFun (congrFun hZ (a', d)) (x, y)
        have hz1 : ∀ a', W ((a', d), k0_h) ((x, y), cB) = 0 := fun a' => congrFun (congrFun (hSuppK0 cB hcBq hcBqA) (a', d)) (x, y)
        simp [hz0, hz1]
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hK0z (0, d0)) (x0, y0); change W' ((0, d0), k0) ((x0, y0), cB) = 0 at hAt
      rw [hWk0_cB] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
        (norm_one_ne_zero hηcB)) (norm_one_ne_zero hφm)) (huYne0 s)) hd0) (star_ne_zero.mpr hxy0) hAt
    obtain ⟨vA4, vB4, hvA4, hvB4, hConst⟩ := ab4_row_col_const_ray hAuto (hRow a0 b0) hNZ0
    obtain ⟨η40, ψ40, hη40, hψ40, hW40⟩ := hConst (r a0 b0) (hRow a0 b0) hNZ0
    have hK0_40 : ∀ c d x y, W' ((c, d), k0) ((x, y), cB) =
        (z00 * η40 * ∑ a', star (uY t0 a') * vA4 a') * uY s c * vB4 d * star (ψ40 (x, y)) := fun c d x y => by
      rw [hK0]
      have hz1 : ∀ a', W ((a', d), k0_h) ((x, y), cB) = 0 := fun a' => congrFun (congrFun (hSuppK0 cB hcBq hcBqA) (a', d)) (x, y)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW40]; simp only [Fin.sum_univ_two]; ring
    have hvA4_orth : ∑ a', star (uY (1 - t0) a') * vA4 a' = 0 := by
      have hK1z : mediatorBlock W' k1 cB = 0 := hK1_cB
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB4
      have hψne : ∃ p, ψ40 p ≠ 0 := by by_contra h0; push_neg at h0; simp [h0] at hψ40
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hK1z (0, d0)) (x0, y0); change W' ((0, d0), k1) ((x0, y0), cB) = 0 at hAt
      rw [hK1] at hAt
      have hz1 : ∀ a', W ((a', d0), k0_h) ((x0, y0), cB) = 0 := fun a' => congrFun (congrFun (hSuppK0 cB hcBq hcBqA) (a', d0)) (x0, y0)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero] at hAt; simp_rw [hW40] at hAt
      have h1 : (uY s 0 * z10 * η40 * vB4 d0 * star (ψ40 (x0, y0))) * (∑ a', star (uY (1 - t0) a') * vA4 a') = 0 := by
        simp only [Fin.sum_univ_two] at hAt ⊢; linear_combination hAt
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s)
        (norm_one_ne_zero hz10)) (norm_one_ne_zero hη40)) hd0) (star_ne_zero.mpr hxy0))
    obtain ⟨γA4, hγA4, hvA4_eq⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) hvA4 huY_orth_t1 hvA4_orth
    have hvB4_eq_ex : ∃ γB4 : ℂ, ‖γB4‖ = 1 ∧ ∀ d, vB4 d = γB4 * vBperp d := by
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hEq : ∀ d, (z00 * η40 * γA4 * star (ψ40 (x0, y0))) * vB4 d = (z00 * ηcB * φm * star (ψ a0 b0 (x0, y0))) * vBperp d := by
        intro d
        have h1 := (hK0_40 0 d x0 y0).symm.trans (hWk0_cB 0 d x0 y0)
        have hDot : ∑ a', star (uY t0 a') * vA4 a' = γA4 := by
          simp_rw [hvA4_eq]; calc _ = γA4 * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
            _ = γA4 := by rw [huY_self t0, mul_one]
        rw [hDot] at h1
        have h2 : uY s 0 * ((z00 * η40 * γA4 * star (ψ40 (x0, y0))) * vB4 d) =
            uY s 0 * ((z00 * ηcB * φm * star (ψ a0 b0 (x0, y0))) * vBperp d) := by linear_combination h1
        exact mul_left_cancel₀ (huYne0 s) h2
      have hDen : z00 * η40 * γA4 * star (ψ40 (x0, y0)) ≠ 0 := by
        intro h0; have h1 := hEq d0; rw [h0, zero_mul] at h1
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00) (norm_one_ne_zero hηcB))
          (norm_one_ne_zero hφm)) (mul_ne_zero (star_ne_zero.mpr hxy0) hd0) (by linear_combination -h1)
      let γB4 : ℂ := (z00 * ηcB * φm * star (ψ a0 b0 (x0, y0))) / (z00 * η40 * γA4 * star (ψ40 (x0, y0)))
      have hvB4_p : ∀ d, vB4 d = γB4 * vBperp d := fun d => by
        have h1 := hEq d; simp only [γB4]; rw [div_mul_eq_mul_div, eq_div_iff hDen]; linear_combination h1
      have hγB4 : ‖γB4‖ = 1 := by
        have hN : star γB4 * γB4 = 1 := by
          have h1 : ∑ d, star (vB4 d) * vB4 d = (star γB4 * γB4) * ∑ d, star (vBperp d) * vBperp d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvB4_p d, star_mul']; ring
          rw [hvB4, hvBp, mul_one] at h1; exact h1.symm
        have hRe := congrArg Complex.re hN
        rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
        nlinarith [norm_nonneg γB4]
      exact ⟨γB4, hγB4, hvB4_p⟩
    obtain ⟨γB4, hγB4, hvB4_eq⟩ := hvB4_eq_ex
    intro row ψrow vA_row vB_row col0 η0 hRowR hψrow hvAr hvBr hη0 hW0
    by_cases hZ : mediatorBlock W row cB = 0
    · exact Or.inl hZ
    · right
      obtain ⟨η4, ψ4, hη4, hψ4, hW4⟩ := hConst row hRowR hZ
      obtain ⟨Fr, hWr⟩ := rowRayAB4_ket_eq_of_col hRowR hvAr hvBr hη0 hψrow hW0
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA4
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB4
      have hLne : η4 * vA4 c0 * vB4 d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη4) hc0) hd0
      let α4 : ℂ := Fr cB (c0, d0) / (η4 * vA4 c0 * vB4 d0)
      have hψ4_eq : ∀ p : Path, star (ψ4 p) = α4 * star (ψrow p) := fun ⟨x, y⟩ => by
        have h1 := (hW4 x y c0 d0).symm.trans (hWr cB c0 d0 x y)
        simp only [α4]; rw [div_mul_eq_mul_div, eq_div_iff hLne]; linear_combination h1
      have hα4_norm : ‖α4‖ = 1 := by
        have hN : α4 * star α4 = 1 := by
          have h1 : ∑ p : Path, star (ψ4 p) * ψ4 p = (α4 * star α4) * ∑ p : Path, star (ψrow p) * ψrow p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
              have h2 := hψ4_eq p; have h3 := congrArg star h2; simp only [star_mul', star_star] at h3
              rw [h2, h3]; ring
          rw [hψ4, hψrow, mul_one] at h1; exact h1.symm
        have hRe := congrArg Complex.re hN
        rw [mul_star_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
        nlinarith [norm_nonneg α4]
      let ηcb : ℂ := η4 * γA4 * γB4 * star φm * α4
      refine ⟨ηcb, by simp [ηcb, hη4, hγA4, hγB4, hφm, hα4_norm], fun x y c d => ?_⟩
      rw [hW4 x y c d, hvA4_eq c, hvB4_eq d, hψ4_eq (x, y)]
      have hFm := norm_one_mul_star hφm
      simp only [ηcb]
      calc η4 * (γA4 * uY t0 c) * (γB4 * vBperp d) * (α4 * star (ψrow (x, y)))
          = (φm * star φm) * (η4 * γA4 * γB4 * α4 * uY t0 c * vBperp d * star (ψrow (x, y))) := by
              rw [hFm]; ring
        _ = _ := by ring
  have hφm_uY_unit : ∑ c : Qubit, star (φm * uY t0 c) * (φm * uY t0 c) = 1 := by
    calc _ = (φm * star φm) * ∑ c, star (uY t0 c) * uY t0 c := by simp only [Fin.sum_univ_two, star_mul']; ring
      _ = 1 := by rw [norm_one_mul_star hφm, huY_self t0, mul_one]
  have hφq_uY_unit : ∑ c : Qubit, star (φq * uY t0 c) * (φq * uY t0 c) = 1 := by
    calc _ = (φq * star φq) * ∑ c, star (uY t0 c) * uY t0 c := by simp only [Fin.sum_univ_two, star_mul']; ring
      _ = 1 := by rw [norm_one_mul_star hφq, huY_self t0, mul_one]
  have hCB_const : ∀ (a b : Qubit), mediatorBlock W (r a b) cB = 0 ∨
      ∃ ηcb : ℂ, ‖ηcb‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), cB) =
        ηcb * (φm * uY t0 c) * vBperp d * star (ψ a b (x, y)) :=
    fun a b => hCB_const_any (r a b) (ψ a b) (fun c => φm * uY t0 c) vB m (η a b) (hRow a b)
      (by simpa using hψ a b a b) hφm_uY_unit hvB (hη a b) (hWm a b)
  have hCB_l0_or := hCB_const_any l0_h ψq0 (fun c => φq * uY t0 c) wB q ηq0 hRowL0 hψq0 hφq_uY_unit hwB hηq0 hWl0q
  have hCB_l1_or := hCB_const_any l1_h ψq1 (fun c => φq * uY t0 c) wB q ηq1 hRowL1 hψq1 hφq_uY_unit hwB hηq1 hWl1q
  -- Step 2d.2: `fwd_{W'}(q, cB) = 0` on `(uY(1-s), wB; uY s, vBperp)` forces BOTH `W_{r a1 b1, cB} ≠ 0` AND `W_{r a2 b2, cB} ≠ 0`!
  have hFwdQCB_3 := hFwd_3rows cB hcBq
  have hConQCB :
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2) +
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2) +
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2) = 0 := by
    have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ +
         mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 cB)ᴴ +
         mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2 = 0 := by
      rw [hFwdQCB_3]; simp
    simp only [Matrix.add_apply, Fin.sum_univ_two] at h0 ⊢; linear_combination h0
  have hK0_qcb_val : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2 =
      z01 * φq * star (z00 * ηcB * φm) * (ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    rw [hFwd_k0_q_x cB ηcB vBperp hvBp hWk0_cB, hR0_psi_exact]
  have hTermKL_cB : ∀ (li ri' kli : Bus) (z_li z_ri' ηqi : ℂ) (ψqi : Path → ℂ) (ai bi : Qubit),
      ri' = r ai bi →
      (∀ c d x y, W' ((c, d), kli) ((x, y), q) = (z_li * ηqi * φq) * uY (1 - s) c * wB d * star (ψqi (x, y))) →
      (∀ c d x y c', W' ((c, d), kli) ((x, y), c') =
        uY (1 - s) c * z_li * (∑ a', star (uY t0 a') * W ((a', d), li) ((x, y), c')) +
        uY s c * z_ri' * (∑ a', star (uY t0 a') * W ((a', d), ri') ((x, y), c'))) →
      (mediatorBlock W (r ai bi) cB = 0 →
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2 = 0) ∧
      (∀ ηcb : ℂ, (∀ x y c d, W ((c, d), r ai bi) ((x, y), cB) = ηcb * (φm * uY t0 c) * vBperp d * star (ψ ai bi (x, y))) →
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2 =
        (z_li * ηqi * φq) * star (z_ri' * ηcb * φm) *
          (∑ p1, ∑ p2, star (ψqi p1) * ctx.ω.matrix p1 p2 * ψ ai bi p2)) := by
    intro li ri' kli z_li z_ri' ηqi ψqi ai bi hri_eq hWqk hKli
    have hQ1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), kli) (p1, q) =
        z_li * ηqi * φq * star (ψqi p1) := fun ⟨x1, y1⟩ => by
      simp_rw [hWqk]
      calc _ = (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (wB d1) * wB d1) *
            (z_li * ηqi * φq * star (ψqi (x1, y1))) := by simp only [Fin.sum_univ_two]; ring
        _ = _ := by rw [huY_self (1 - s), hwB]; ring
    have hDrop : ∀ d2 x2 y2, ∑ c2, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), cB))) * uY s c2 = 0 := fun d2 x2 y2 => by
      calc _ = (∑ c2, star (uY (1 - s) c2) * uY s c2) * star (z_li * ∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), cB)) := by
            simp only [Fin.sum_univ_two, star_mul']; ring
        _ = 0 := by rw [huY_orth_s1, zero_mul]
    refine ⟨fun hZ => ?_, fun ηcb hWcb => ?_⟩
    · have hM2z : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli cB (c2, d2) p2) * uY s c2 * vBperp d2 = 0 := fun ⟨x2, y2⟩ => by
        change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) ((x2, y2), cB)) * uY s c2 * vBperp d2 = 0
        simp_rw [hKli, hri_eq, show ∀ a' d2, W ((a', d2), r ai bi) ((x2, y2), cB) = 0 from
          fun a' d2 => congrFun (congrFun hZ (a', d2)) (x2, y2)]
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro d2 _
        rw [← Finset.sum_mul, hDrop d2 x2 y2, zero_mul]
      rw [quad_block_contract]; simp_rw [hM2z]; simp
    · have hM2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli cB (c2, d2) p2) * uY s c2 * vBperp d2 =
          star (z_ri' * ηcb * φm) * ψ ai bi p2 := fun ⟨x2, y2⟩ => by
        change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) ((x2, y2), cB)) * uY s c2 * vBperp d2 = _
        simp_rw [hKli, hri_eq]
        calc ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), cB)) +
              uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), r ai bi) ((x2, y2), cB))) * uY s c2 * vBperp d2
            = ∑ d2 : Qubit, (∑ c2 : Qubit, star (uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), r ai bi) ((x2, y2), cB))) * uY s c2) * vBperp d2 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ => ?_
              simp only [star_add, add_mul, Finset.sum_add_distrib]
              rw [← Finset.sum_mul, hDrop d2 x2 y2, zero_mul, zero_add, ← Finset.sum_mul]
          _ = star (z_ri' * ηcb * φm) * ψ ai bi (x2, y2) := by
              simp_rw [hWcb]
              have hInner : ∀ d2, ∑ a', star (uY t0 a') * (ηcb * (φm * uY t0 a') * vBperp d2 * star (ψ ai bi (x2, y2))) =
                  ηcb * φm * vBperp d2 * star (ψ ai bi (x2, y2)) := fun d2 => by
                calc _ = (∑ a', star (uY t0 a') * uY t0 a') * (ηcb * φm * vBperp d2 * star (ψ ai bi (x2, y2))) := by
                      simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [huY_self t0, one_mul]
              simp_rw [hInner]
              calc _ = star (z_ri' * ηcb * φm) * (∑ c2, star (uY s c2) * uY s c2) * (∑ d2, star (vBperp d2) * vBperp d2) * ψ ai bi (x2, y2) := by
                    simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                _ = _ := by rw [huY_self s, hvBp]; ring
      rw [quad_block_contract]
      simp_rw [show ∀ p1, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' kli q (c1, d1) p1 =
          z_li * ηqi * φq * star (ψqi p1) from hQ1, hM2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by ring
  have hKillOneCB : ∀ t : ℂ, ‖t‖ ≤ (4 : ℝ)⁻¹ →
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2) + t = 0 →
      False := by
    intro t ht hSum
    have hNorm : ‖∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2‖ =
        (2 * Real.sqrt 2)⁻¹ := by
      rw [hK0_qcb_val]
      have hs2 : 0 < 2 * Real.sqrt 2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      simp only [norm_mul, norm_star, norm_inv, Complex.norm_real, hz01, hφq, hz00, hηcB, hφm, hξ_norm,
        Real.norm_of_nonneg (le_of_lt hs2)]; ring
    have hEq : (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vBperp d2) = -t := by
      linear_combination hSum
    rw [hEq, norm_neg] at hNorm
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : (4 : ℝ) ≤ 2 * Real.sqrt 2 := (inv_le_inv₀ (mul_pos (by norm_num) hs2pos) (by norm_num)).mp (hNorm ▸ ht)
    nlinarith
  have hCB_r1_ex : ∃ ηcb1 : ℂ, ‖ηcb1‖ = 1 ∧ ∀ x y c d, W ((c, d), r a1 b1) ((x, y), cB) =
      ηcb1 * (φm * uY t0 c) * vBperp d * star (ψ a1 b1 (x, y)) := by
    rcases hCB_const a1 b1 with hZ1 | h1
    · exfalso
      have hT0z := (hTermKL_cB l0_h r0' kl0 w00 w01 ηq0 ψq0 a1 b1 hr0'_eq hWkl0_q hKl0').1 hZ1
      rcases hCB_const a2 b2 with hZ2 | ⟨ηcb2, hηcb2, hWcb2⟩
      · have hT1z := (hTermKL_cB l1_h r1' kl1 u00 u01 ηq1 ψq1 a2 b2 hr1'_eq hWkl1_q hKl1').1 hZ2
        rw [hT0z, hT1z, add_zero] at hConQCB; exact hKillOneCB 0 (by norm_num) hConQCB
      · have hT1 := (hTermKL_cB l1_h r1' kl1 u00 u01 ηq1 ψq1 a2 b2 hr1'_eq hWkl1_q hKl1').2 ηcb2 hWcb2
        rw [hT0z, add_zero] at hConQCB; refine hKillOneCB _ ?_ hConQCB
        rw [hT1]; simp only [norm_mul, norm_star, hu00, hηq1, hφq, hu01, hηcb2, hφm, one_mul]
        exact hCS_q ψq1 (ψ a2 b2) hPq1 (hP a2 b2)
    · exact h1
  have hCB_r2_ex : ∃ ηcb2 : ℂ, ‖ηcb2‖ = 1 ∧ ∀ x y c d, W ((c, d), r a2 b2) ((x, y), cB) =
      ηcb2 * (φm * uY t0 c) * vBperp d * star (ψ a2 b2 (x, y)) := by
    rcases hCB_const a2 b2 with hZ2 | h2
    · exfalso
      have hT1z := (hTermKL_cB l1_h r1' kl1 u00 u01 ηq1 ψq1 a2 b2 hr1'_eq hWkl1_q hKl1').1 hZ2
      obtain ⟨ηcb1, hηcb1, hWcb1⟩ := hCB_r1_ex
      have hT0 := (hTermKL_cB l0_h r0' kl0 w00 w01 ηq0 ψq0 a1 b1 hr0'_eq hWkl0_q hKl0').2 ηcb1 hWcb1
      rw [hT1z, add_zero] at hConQCB; refine hKillOneCB _ ?_ hConQCB
      rw [hT0]; simp only [norm_mul, norm_star, hw00, hηq0, hφq, hw01, hηcb1, hφm, one_mul]
      exact hCS_q ψq0 (ψ a1 b1) hPq0 (hP a1 b1)
    · exact h2
  obtain ⟨ηcb1, hηcb1, hWcb1⟩ := hCB_r1_ex
  obtain ⟨ηcb2, hηcb2, hWcb2⟩ := hCB_r2_ex
  -- Step 2d.3: `ab4_col_supp_card_le_four (hAuto cB)` + `fwd_{W'}(q, cB)` on `(uY(1-s), wB; uY(1-s), vBperp)`
  -- forces BOTH `W_{l0_h, cB} = 0` AND `W_{l1_h, cB} = 0`!
  have h5_distinct : r a0 b0 ≠ r a1 b1 ∧ r a0 b0 ≠ r a2 b2 ∧ r a1 b1 ≠ r a2 b2 ∧
      r a1 b1 ≠ l0_h ∧ r a1 b1 ≠ l1_h ∧ r a2 b2 ≠ l0_h ∧ r a2 b2 ≠ l1_h := by
    have h01 : r a0 b0 ≠ r a1 b1 := fun h => by
      have h1 : g (0, kl0) (0, r a0 b0) ≠ 0 := by
        rw [h, ← hr0'_eq, hGl0' 0 0 kl0, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - (1 - s))) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (huYne0 t0)))
      have h2 : kl0 = k0 ∨ kl0 = k1 := by
        by_contra h'; push_neg at h'; exact h1 (by rw [hG0 0 0 kl0, if_neg h'.1, if_neg h'.2, mul_zero])
      rcases h2 with h2 | h2
      · exact hkl0_neq.1 h2
      · exact hkl0_neq.2.1 h2
    have h02 : r a0 b0 ≠ r a2 b2 := fun h => by
      have h1 : g (0, kl1) (0, r a0 b0) ≠ 0 := by
        rw [h, ← hr1'_eq, hGl1' 0 0 kl1, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - (1 - s))) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (huYne0 t0)))
      have h2 : kl1 = k0 ∨ kl1 = k1 := by
        by_contra h'; push_neg at h'; exact h1 (by rw [hG0 0 0 kl1, if_neg h'.1, if_neg h'.2, mul_zero])
      rcases h2 with h2 | h2
      · exact hkl1_neq.1 h2
      · exact hkl1_neq.2.1 h2
    have h12 : r a1 b1 ≠ r a2 b2 := fun h => by
      have h1 : g (0, kl1) (0, r0') ≠ 0 := by
        rw [hr0'_eq, h, ← hr1'_eq, hGl1' 0 0 kl1, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - (1 - s))) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (huYne0 t0)))
      have h2 : kl1 = kl0 ∨ kl1 = kl0' := by
        by_contra h'; push_neg at h'; exact h1 (by rw [hGl0' 0 0 kl1, if_neg h'.1, if_neg h'.2, mul_zero])
      rcases h2 with h2 | h2
      · exact hkl1_neq.2.2.2.2.1 h2
      · exact hkl1_neq.2.2.2.2.2.1 h2
    exact ⟨h01, h02, h12, hr0'_eq ▸ hr0'_ne, hr0'_eq ▸ hShared, hr1'_eq ▸ hr1'_l0, hr1'_eq ▸ hr1'_ne⟩
  have hCB_l_one_zero : mediatorBlock W l0_h cB = 0 ∨ mediatorBlock W l1_h cB = 0 := by
    by_contra hBoth; push_neg at hBoth
    have hCard := autoColRankGe3_supp_card_le_four (hAuto cB)
    have hNZ_r0 : mediatorBlock W (r a0 b0) cB ≠ 0 := by
      intro hZ
      have hK0z : mediatorBlock W' k0 cB = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k0) ((x, y), cB) = 0; rw [hK0]
        have hz0 : ∀ a', W ((a', d), r a0 b0) ((x, y), cB) = 0 := fun a' => congrFun (congrFun hZ (a', d)) (x, y)
        have hz1 : ∀ a', W ((a', d), k0_h) ((x, y), cB) = 0 := fun a' => congrFun (congrFun (hSuppK0 cB hcBq hcBqA) (a', d)) (x, y)
        simp [hz0, hz1]
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hK0z (0, d0)) (x0, y0); change W' ((0, d0), k0) ((x0, y0), cB) = 0 at hAt
      rw [hWk0_cB] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
        (norm_one_ne_zero hηcB)) (norm_one_ne_zero hφm)) (huYne0 s)) hd0) (star_ne_zero.mpr hxy0) hAt
    have hNZ_r1 : mediatorBlock W (r a1 b1) cB ≠ 0 := by
      intro hZ; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a1 b1 a1 b1; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hZ (0, d0)) (x0, y0); change W ((0, d0), r a1 b1) ((x0, y0), cB) = 0 at hAt
      rw [hWcb1] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηcb1)
        (mul_ne_zero (norm_one_ne_zero hφm) (huYne0 t0))) hd0) (star_ne_zero.mpr hxy0) hAt
    have hNZ_r2 : mediatorBlock W (r a2 b2) cB ≠ 0 := by
      intro hZ; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a2 b2 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a2 b2 a2 b2; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hZ (0, d0)) (x0, y0); change W ((0, d0), r a2 b2) ((x0, y0), cB) = 0 at hAt
      rw [hWcb2] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηcb2)
        (mul_ne_zero (norm_one_ne_zero hφm) (huYne0 t0))) hd0) (star_ne_zero.mpr hxy0) hAt
    let S5 : Finset Bus := {r a0 b0, r a1 b1, r a2 b2, l0_h, l1_h}
    have hSub : S5 ⊆ Finset.univ.filter (fun row : Bus => mediatorBlock W row cB ≠ 0) := by
      intro row hrow
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hrow with rfl | rfl | rfl | rfl | rfl
      · exact hNZ_r0
      · exact hNZ_r1
      · exact hNZ_r2
      · exact hBoth.1
      · exact hBoth.2
    have hS5_card : S5.card = 5 := by
      simp only [S5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hl01]
      · simp [h5_distinct.2.2.2.2.2.1, h5_distinct.2.2.2.2.2.2]
      · simp [h5_distinct.2.2.1, h5_distinct.2.2.2.1, h5_distinct.2.2.2.2.1]
      · simp [h5_distinct.1, h5_distinct.2.1, hr0_l0, hr0_l1]
    have hLe := Finset.card_le_card hSub
    omega
  -- Evaluate `fwd_{W'}(q, cB) = 0` on `(uY(1-s), wB; uY(1-s), vBperp)` to force BOTH `W_{l0_h, cB} = 0` AND `W_{l1_h, cB} = 0`!
  have hCB_l_both_zero : mediatorBlock W l0_h cB = 0 ∧ mediatorBlock W l1_h cB = 0 := by
    have hCon_1s :
        (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2) +
        (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2) +
        (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2) = 0 := by
      have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ +
           mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 cB)ᴴ +
           mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2 = 0 := by
        rw [hFwdQCB_3]; simp
      simp only [Matrix.add_apply, Fin.sum_univ_two] at h0 ⊢; linear_combination h0
    have hK0_z : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2 = 0 := by
      have hM2z : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' k0 cB (c2, d2) p2) * uY (1 - s) c2 * vBperp d2 = 0 := fun ⟨x2, y2⟩ => by
        change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k0) ((x2, y2), cB)) * uY (1 - s) c2 * vBperp d2 = 0
        simp_rw [hWk0_cB]
        calc _ = (∑ c2, star (uY s c2) * uY (1 - s) c2) * (∑ d2, star (vBperp d2) * vBperp d2) *
              (star (z00 * ηcB * φm) * ψ a0 b0 (x2, y2)) := by simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          _ = 0 := by rw [huY_orth_s0, zero_mul, zero_mul]
      rw [quad_block_contract]; simp_rw [hM2z]; simp
    have hEvalKL_1s : ∀ (li ri' kli : Bus) (z_li z_ri' ηqi : ℂ) (ψqi : Path → ℂ),
        ‖z_li‖ = 1 → ‖ηqi‖ = 1 →
        (∑ p1, ∑ p2, star (ψqi p1) * ctx.ω.matrix p1 p2 * ψqi p2 = (4 : ℂ)⁻¹) →
        (∀ c d x y, W' ((c, d), kli) ((x, y), q) = (z_li * ηqi * φq) * uY (1 - s) c * wB d * star (ψqi (x, y))) →
        (∀ c d x y c', W' ((c, d), kli) ((x, y), c') =
          uY (1 - s) c * z_li * (∑ a', star (uY t0 a') * W ((a', d), li) ((x, y), c')) +
          uY s c * z_ri' * (∑ a', star (uY t0 a') * W ((a', d), ri') ((x, y), c'))) →
        (mediatorBlock W li cB = 0 →
          ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2 = 0) ∧
        (∀ ηcb : ℂ, ‖ηcb‖ = 1 →
          (∀ x y c d, W ((c, d), li) ((x, y), cB) = ηcb * (φm * uY t0 c) * vBperp d * star (ψqi (x, y))) →
          ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2 ≠ 0) := by
      intro li ri' kli z_li z_ri' ηqi ψqi hzli hηqi hPqi hWqk hKli
      have hQ1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), kli) (p1, q) =
          z_li * ηqi * φq * star (ψqi p1) := fun ⟨x1, y1⟩ => by
        simp_rw [hWqk]
        calc _ = (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (wB d1) * wB d1) *
              (z_li * ηqi * φq * star (ψqi (x1, y1))) := by simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [huY_self (1 - s), hwB]; ring
      have hDropR : ∀ d2 x2 y2, ∑ c2, star (uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), cB))) * uY (1 - s) c2 = 0 := fun d2 x2 y2 => by
        calc _ = (∑ c2, star (uY s c2) * uY (1 - s) c2) * star (z_ri' * ∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), cB)) := by
              simp only [Fin.sum_univ_two, star_mul']; ring
          _ = 0 := by rw [huY_orth_s0, zero_mul]
      refine ⟨fun hZ => ?_, fun ηcb hηcb hWcb => ?_⟩
      · have hM2z : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli cB (c2, d2) p2) * uY (1 - s) c2 * vBperp d2 = 0 := fun ⟨x2, y2⟩ => by
          change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) ((x2, y2), cB)) * uY (1 - s) c2 * vBperp d2 = 0
          simp_rw [hKli, show ∀ a' d2, W ((a', d2), li) ((x2, y2), cB) = 0 from
            fun a' d2 => congrFun (congrFun hZ (a', d2)) (x2, y2)]
          simp only [mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro d2 _
          rw [← Finset.sum_mul, hDropR d2 x2 y2, zero_mul]
        rw [quad_block_contract]; simp_rw [hM2z]; simp
      · have hM2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli cB (c2, d2) p2) * uY (1 - s) c2 * vBperp d2 =
            star (z_li * ηcb * φm) * ψqi p2 := fun ⟨x2, y2⟩ => by
          change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) ((x2, y2), cB)) * uY (1 - s) c2 * vBperp d2 = _
          simp_rw [hKli]
          calc ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), cB)) +
                uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), cB))) * uY (1 - s) c2 * vBperp d2
              = ∑ d2 : Qubit, (∑ c2 : Qubit, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), cB))) * uY (1 - s) c2) * vBperp d2 := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ => ?_
                simp only [star_add, add_mul, Finset.sum_add_distrib]
                rw [← Finset.sum_mul, ← Finset.sum_mul, hDropR d2 x2 y2, zero_mul, add_zero]
            _ = star (z_li * ηcb * φm) * ψqi (x2, y2) := by
                simp_rw [hWcb]
                have hInner : ∀ d2, ∑ a', star (uY t0 a') * (ηcb * (φm * uY t0 a') * vBperp d2 * star (ψqi (x2, y2))) =
                    ηcb * φm * vBperp d2 * star (ψqi (x2, y2)) := fun d2 => by
                  calc _ = (∑ a', star (uY t0 a') * uY t0 a') * (ηcb * φm * vBperp d2 * star (ψqi (x2, y2))) := by
                        simp only [Fin.sum_univ_two]; ring
                    _ = _ := by rw [huY_self t0, one_mul]
                simp_rw [hInner]
                calc _ = star (z_li * ηcb * φm) * (∑ c2, star (uY (1 - s) c2) * uY (1 - s) c2) * (∑ d2, star (vBperp d2) * vBperp d2) * ψqi (x2, y2) := by
                      simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                  _ = _ := by rw [huY_self (1 - s), hvBp]; ring
        have hVal : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
              (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli cB)ᴴ) (c1, d1) (c2, d2) * uY (1 - s) c2 * vBperp d2 =
            (z_li * ηqi * φq) * star (z_li * ηcb * φm) * (4 : ℂ)⁻¹ := by
          rw [quad_block_contract]
          simp_rw [show ∀ p1, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' kli q (c1, d1) p1 =
              z_li * ηqi * φq * star (ψqi p1) from hQ1, hM2]
          rw [← hPqi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p1 _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by ring
        rw [hVal]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hzli) (norm_one_ne_zero hηqi)) (norm_one_ne_zero hφq))
          (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hzli) (norm_one_ne_zero hηcb)) (norm_one_ne_zero hφm)))) (by norm_num)
    rw [hK0_z, zero_add] at hCon_1s
    rcases hCB_l_one_zero with hZ0 | hZ1
    · refine ⟨hZ0, ?_⟩
      rcases hCB_l1_or with hZ1 | ⟨ηcb, hηcb, hWcb⟩
      · exact hZ1
      · exfalso
        rw [(hEvalKL_1s l0_h r0' kl0 w00 w01 ηq0 ψq0 hw00 hηq0 hPq0 hWkl0_q hKl0').1 hZ0, zero_add] at hCon_1s
        exact (hEvalKL_1s l1_h r1' kl1 u00 u01 ηq1 ψq1 hu00 hηq1 hPq1 hWkl1_q hKl1').2 ηcb hηcb hWcb hCon_1s
    · refine ⟨?_, hZ1⟩
      rcases hCB_l0_or with hZ0 | ⟨ηcb, hηcb, hWcb⟩
      · exact hZ0
      · exfalso
        rw [(hEvalKL_1s l1_h r1' kl1 u00 u01 ηq1 ψq1 hu00 hηq1 hPq1 hWkl1_q hKl1').1 hZ1, add_zero] at hCon_1s
        exact (hEvalKL_1s l0_h r0' kl0 w00 w01 ηq0 ψq0 hw00 hηq0 hPq0 hWkl0_q hKl0').2 ηcb hηcb hWcb hCon_1s
  -- Step 2d.4: `W_{l0_h, m} = 0` and `W_{l1_h, m} = 0` (by `hNoShared`)!
  have hWl0_m : mediatorBlock W l0_h m = 0 := by
    apply hSupp l0_h; intro a' b' hEq
    have hne_ab : (a', b') ≠ (a1, b1) := fun h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact h5_distinct.2.2.2.1 hEq.symm
    have h1 : g (0, kl0) (0, r a' b') ≠ 0 := by
      rw [← hEq, hGl0 0 0 kl0, if_pos rfl]
      exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
    have h2 : g (0, kl0) (0, r a1 b1) ≠ 0 := by
      rw [← hr0'_eq, hGl0' 0 0 kl0, if_pos rfl]
      exact mul_ne_zero (huYne0 (1 - (1 - s))) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (huYne0 t0)))
    exact hNoShared a' b' a1 b1 hne_ab kl0 0 0 0 0 h1 h2
  have hWl1_m : mediatorBlock W l1_h m = 0 := by
    apply hSupp l1_h; intro a' b' hEq
    have hne_ab : (a', b') ≠ (a2, b2) := fun h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact h5_distinct.2.2.2.2.2.2 hEq.symm
    have h1 : g (0, kl1) (0, r a' b') ≠ 0 := by
      rw [← hEq, hGl1 0 0 kl1, if_pos rfl]
      exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (huYne0 t0)))
    have h2 : g (0, kl1) (0, r a2 b2) ≠ 0 := by
      rw [← hr1'_eq, hGl1' 0 0 kl1, if_pos rfl]
      exact mul_ne_zero (huYne0 (1 - (1 - s))) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (huYne0 t0)))
    exact hNoShared a' b' a2 b2 hne_ab kl1 0 0 0 0 h1 h2
  -- Step 2d.5: Compute `aq, bq` with `aq + bq = 1/2`, then extract `(θi, xi, σi)` from `adj_mat(k0, kli) = 0`!
  let aq : ℝ := (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2).re
  let bq : ℝ := (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2).re
  have haq_c : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2 = (aq : ℂ) := by
    have hIm : (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2).im = 0 := by
      have hEq : omegaBlockB ctx.ω.matrix s s = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
        ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d1 d2
      have hH := (reducedB_posDef data).isHermitian
      have hS : star (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2) =
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2 := by
        rw [hEq]; simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_add, star_mul', star_star]
        have h2 : ∀ d1 d2, star (reducedB ctx.ω.matrix d2 d1) = reducedB ctx.ω.matrix d1 d2 := fun d1 d2 => by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq d1) d2
        rw [show star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by norm_num, h2 0 0, h2 0 1, h2 1 0, h2 1 1]; ring
      have hI := congrArg Complex.im hS
      have hNeg : (star (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2)).im =
          -(∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vB d2).im := Complex.conj_im _
      linarith
    exact Complex.ext rfl hIm
  have hbq_c : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2 = (bq : ℂ) := by
    have hIm : (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2).im = 0 := by
      have hEq : omegaBlockB ctx.ω.matrix s s = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
        ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d1 d2
      have hH := (reducedB_posDef data).isHermitian
      have hS : star (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2) =
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2 := by
        rw [hEq]; simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, star_add, star_mul', star_star]
        have h2 : ∀ d1 d2, star (reducedB ctx.ω.matrix d2 d1) = reducedB ctx.ω.matrix d1 d2 := fun d1 d2 => by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq d1) d2
        rw [show star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by norm_num, h2 0 0, h2 0 1, h2 1 0, h2 1 1]; ring
      have hI := congrArg Complex.im hS
      have hNeg : (star (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2)).im =
          -(∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * vBperp d2).im := Complex.conj_im _
      linarith
    exact Complex.ext rfl hIm
  have hab_sum : aq + bq = (2 : ℝ)⁻¹ := by
    let U : CMatrix Qubit Qubit := fun d j => if j = 0 then vB d else vBperp d
    have hUL : Uᴴ * U = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa using hvB
      · simpa using hvBorth
      · have hs := congrArg star hvBorth; simpa [star_sum, star_mul', mul_comm, Fin.sum_univ_two] using hs
      · simpa using hvBp
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    have hTr : Matrix.trace (Uᴴ * omegaBlockB ctx.ω.matrix s s * U) = (2 : ℂ)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUR, Matrix.mul_one]
      have hEqD : ∀ d, omegaBlockB ctx.ω.matrix s s d d = (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix d d :=
        fun d => by simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d d
      simp only [Matrix.trace, Matrix.diag, hEqD, ← Finset.mul_sum]
      have hTrM : ∑ d : Qubit, reducedB ctx.ω.matrix d d = 1 := by
        have hTrOm : ∑ d : Qubit, reducedB ctx.ω.matrix d d = Matrix.trace ctx.ω.matrix := by
          simp only [reducedB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
        rw [hTrOm, ctx.ω.trace_one]
      rw [hTrM, mul_one]
    have hRe := congrArg Complex.re hTr
    have hSumC : Matrix.trace (Uᴴ * omegaBlockB ctx.ω.matrix s s * U) = (aq : ℂ) + (bq : ℂ) := by
      rw [← haq_c, ← hbq_c]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, U, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false]; ring
    rw [hSumC] at hRe; simp only [Complex.add_re, Complex.ofReal_re] at hRe; norm_num at hRe ⊢; linarith
  have hAdj_kl_clean : ∀ (li ri' kli : Bus) (z_li z_ri' ηqi ηcbi : ℂ) (ψqi : Path → ℂ) (ai bi : Qubit),
      kli ≠ k0 → ri' = r ai bi → ‖z_li‖ = 1 → ‖z_ri'‖ = 1 → ‖ηqi‖ = 1 → ‖ηcbi‖ = 1 →
      (∑ p, star (ψqi p) * ψqi p = 1) →
      mediatorBlock W li m = 0 → mediatorBlock W li cB = 0 →
      (∀ x y c d, W ((c, d), r ai bi) ((x, y), cB) = ηcbi * (φm * uY t0 c) * vBperp d * star (ψ ai bi (x, y))) →
      (∀ c d x y, W' ((c, d), kli) ((x, y), q) = (z_li * ηqi * φq) * uY (1 - s) c * wB d * star (ψqi (x, y))) →
      (∀ c d x y c', W' ((c, d), kli) ((x, y), c') =
        uY (1 - s) c * z_li * (∑ a', star (uY t0 a') * W ((a', d), li) ((x, y), c')) +
        uY s c * z_ri' * (∑ a', star (uY t0 a') * W ((a', d), ri') ((x, y), c'))) →
      ∃ θi : ℂ, ‖θi‖ = 1 ∧ (∀ p, ψ ai bi p = θi * ψqi p) ∧
        ((aq : ℂ) + (star (η a0 b0) * η ai bi * ηcB * star ηcbi) * (bq : ℂ)) *
          (((z_li * ηqi * φq) * star (z_ri' * η ai bi * φm) * θi) / (z01 * φq * star (z00 * η a0 b0 * φm) * ξ)) =
        -((r0_val / Real.sqrt 2 : ℝ) : ℂ) := by
    intro li ri' kli z_li z_ri' ηqi ηcbi ψqi ai bi hne hri_eq hzli hzri hηqi hηcbi hψqi hWlim hWlicB hWrcB hWqk hKli
    have hAdj := adj_mat_ann_eq data hW'mem hne.symm
    have hSum3 : (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kli q +
        (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' kli m +
        (mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' kli cB = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun c' => (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kli c') (Finset.mem_univ q)
      have h2 := Finset.add_sum_erase (Finset.univ.erase q)
        (fun c' => (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kli c')
        (Finset.mem_erase.mpr ⟨hmq, Finset.mem_univ m⟩)
      have h3 := Finset.add_sum_erase ((Finset.univ.erase q).erase m)
        (fun c' => (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kli c')
        (Finset.mem_erase.mpr ⟨hcBm, Finset.mem_erase.mpr ⟨hcBq, Finset.mem_univ cB⟩⟩)
      have hRest : ∑ c' ∈ (((Finset.univ.erase q).erase m).erase cB),
          (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kli c' = 0 := by
        apply Finset.sum_eq_zero; intro c' hc'
        have h3' := Finset.mem_erase.mp hc'; have h2' := Finset.mem_erase.mp h3'.2; have h1' := Finset.mem_erase.mp h2'.2
        rw [hK0_three c' h1'.1 h2'.1 h3'.1]; simp
      rw [← h1, ← h2, ← h3, hRest, add_zero, ← add_assoc] at hAdj; exact hAdj
    have hQ_ent : ∀ p1 p2 : Path, ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kli q) p1 p2 =
        (star (z01 * φq) * (z_li * ηqi * φq) * (2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ)) * ψ a0 b0 p1 * star (ψqi p2) := by
      have hA : mediatorBlock W' k0 q = Matrix.of fun (q1 p' : Path) => uY (1 - s) q1.1 * (z01 * φq) * R0 q1.2 p' := by
        ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k0) ((x, y), q) = _; rw [hWk0_q]; simp only [Matrix.of_apply]; ring
      have hB : mediatorBlock W' kli q = Matrix.of fun (q1 p' : Path) => (z_li * ηqi * φq) * uY (1 - s) q1.1 * wB q1.2 * star (ψqi p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWqk c d x y
      intro p1 p2
      have hR : R0ᴴ.mulVec rvec p1 = ((rnorm : ℂ) / ξ) * ψ a0 b0 p1 := by
        rw [hPsi_rvec p1]
        have hrne : (rnorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrnorm_pos)
        have hξne : ξ ≠ 0 := norm_one_ne_zero hξ_norm
        field_simp [hrne, hξne]
      rw [hA, hB, adj_hmb_entry_pull, hOmRed, Matrix.smul_mulVec, Matrix.mulVec_smul]
      change star (z01 * φq) * (z_li * ηqi * φq) * ((2 : ℂ)⁻¹ * R0ᴴ.mulVec rvec p1) * star (ψqi p2) = _
      rw [hR]; ring
    have hWkli_m : ∀ c d x y, W' ((c, d), kli) ((x, y), m) = z_ri' * η ai bi * φm * uY s c * vB d * star (ψ ai bi (x, y)) := by
      intro c d x y; rw [hKli, hri_eq]
      have hz : ∀ a', W ((a', d), li) ((x, y), m) = 0 := fun a' => congrFun (congrFun hWlim (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWm ai bi]
      calc _ = (∑ a', star (uY t0 a') * uY t0 a') * (z_ri' * η ai bi * φm * uY s c * vB d * star (ψ ai bi (x, y))) := by
            simp only [Fin.sum_univ_two]; ring
        _ = _ := by rw [huY_self t0, one_mul]
    have hWkli_cB : ∀ c d x y, W' ((c, d), kli) ((x, y), cB) = z_ri' * ηcbi * φm * uY s c * vBperp d * star (ψ ai bi (x, y)) := by
      intro c d x y; rw [hKli, hri_eq]
      have hz : ∀ a', W ((a', d), li) ((x, y), cB) = 0 := fun a' => congrFun (congrFun hWlicB (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWrcB]
      calc _ = (∑ a', star (uY t0 a') * uY t0 a') * (z_ri' * ηcbi * φm * uY s c * vBperp d * star (ψ ai bi (x, y))) := by
            simp only [Fin.sum_univ_two]; ring
        _ = _ := by rw [huY_self t0, one_mul]
    have hM_ent : ∀ p1 p2 : Path, ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' kli m) p1 p2 =
        (star (z00 * η a0 b0 * φm) * (z_ri' * η ai bi * φm) * (aq : ℂ)) * ψ a0 b0 p1 * star (ψ ai bi p2) := by
      have hA : mediatorBlock W' k0 m = Matrix.of fun (q1 p' : Path) => (z00 * η a0 b0 * φm) * uY s q1.1 * vB q1.2 * star (ψ a0 b0 p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_m c d x y
      have hB : mediatorBlock W' kli m = Matrix.of fun (q1 p' : Path) => (z_ri' * η ai bi * φm) * uY s q1.1 * vB q1.2 * star (ψ ai bi p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWkli_m c d x y
      intro p1 p2; rw [hA, hB, adj_rank1_entry_pull, haq_c]
    have hCB_ent : ∀ p1 p2 : Path, ((mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' kli cB) p1 p2 =
        (star (z00 * ηcB * φm) * (z_ri' * ηcbi * φm) * (bq : ℂ)) * ψ a0 b0 p1 * star (ψ ai bi p2) := by
      have hA : mediatorBlock W' k0 cB = Matrix.of fun (q1 p' : Path) => (z00 * ηcB * φm) * uY s q1.1 * vBperp q1.2 * star (ψ a0 b0 p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_cB c d x y
      have hB : mediatorBlock W' kli cB = Matrix.of fun (q1 p' : Path) => (z_ri' * ηcbi * φm) * uY s q1.1 * vBperp q1.2 * star (ψ ai bi p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWkli_cB c d x y
      intro p1 p2; rw [hA, hB, adj_rank1_entry_pull, hbq_c]
    let Ai : ℂ := star (z01 * φq) * (z_li * ηqi * φq) * (2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ)
    let Bi : ℂ := star (z00 * η a0 b0 * φm) * (z_ri' * η ai bi * φm) * (aq : ℂ) +
      star (z00 * ηcB * φm) * (z_ri' * ηcbi * φm) * (bq : ℂ)
    have hLin : ∀ p2 : Path, Ai * star (ψqi p2) + Bi * star (ψ ai bi p2) = 0 := by
      have hψne : ∃ p1, ψ a0 b0 p1 ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
      obtain ⟨p1, hp1⟩ := hψne
      intro p2
      have hAt := congrFun (congrFun hSum3 p1) p2
      simp only [Matrix.add_apply, Matrix.zero_apply, hQ_ent, hM_ent, hCB_ent] at hAt
      have hFac : ψ a0 b0 p1 * (Ai * star (ψqi p2) + Bi * star (ψ ai bi p2)) = 0 := by
        simp only [Ai, Bi]; linear_combination hAt
      exact (mul_eq_zero.mp hFac).resolve_left hp1
    have hAi_ne : Ai ≠ 0 := by
      simp only [Ai]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq)))
        (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hzli) (norm_one_ne_zero hηqi)) (norm_one_ne_zero hφq))) (by norm_num))
        (div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hrnorm_pos)) (norm_one_ne_zero hξ_norm))
    have hBi_ne : Bi ≠ 0 := by
      intro h0
      have hψqne : ∃ p2, ψqi p2 ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψqi
      obtain ⟨p2, hp2⟩ := hψqne
      have h1 := hLin p2; rw [h0, zero_mul, add_zero] at h1
      exact mul_ne_zero hAi_ne (star_ne_zero.mpr hp2) h1
    let θi : ℂ := star (-(Ai / Bi))
    have hPsi_eq : ∀ p2 : Path, ψ ai bi p2 = θi * ψqi p2 := fun p2 => by
      have h1 : star (ψ ai bi p2) = -(Ai / Bi) * star (ψqi p2) := by
        have := hLin p2
        rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hBi_ne]; linear_combination this
      have h2 := congrArg star h1
      simpa [θi, star_mul', star_star] using h2
    have hθi_norm : ‖θi‖ = 1 := by
      have hN : star θi * θi = 1 := by
        have h1 : ∑ p, star (ψ ai bi p) * ψ ai bi p = (star θi * θi) * ∑ p, star (ψqi p) * ψqi p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hPsi_eq p, star_mul']; ring
        have hψ1 : ∑ p : Path, star (ψ ai bi p) * ψ ai bi p = 1 := by simpa using hψ ai bi ai bi
        rw [hψ1, hψqi, mul_one] at h1; exact h1.symm
      have hRe := congrArg Complex.re hN
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg θi]
    refine ⟨θi, hθi_norm, hPsi_eq, ?_⟩
    have hAB : Ai + Bi * star θi = 0 := by
      simp only [θi, star_star]; field_simp [hBi_ne]; ring
    have hABs := congrArg star hAB
    simp only [star_zero, star_add, star_mul', star_star] at hABs
    -- Algebraic identity: `star Ai = (r0_val / √2) * (z01 φq * star(z_li ηqi φq) * ξ)` and `star Bi * θi`!
    have hRhalf : (2 : ℂ)⁻¹ * (rnorm : ℂ) = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hrnorm_eq]
      have hs2ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hReal : (2 : ℝ)⁻¹ * (Real.sqrt 2 * r0_val) = r0_val / Real.sqrt 2 := by
        field_simp [hs2ne]; rw [Real.sq_sqrt (by norm_num)]
      calc (2 : ℂ)⁻¹ * ((Real.sqrt 2 * r0_val : ℝ) : ℂ) = (((2 : ℝ)⁻¹ * (Real.sqrt 2 * r0_val) : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) := by rw [hReal]
    have hDen : z01 * φq * star (z00 * η a0 b0 * φm) * ξ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq))
        (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00) (norm_one_ne_zero (hη a0 b0))) (norm_one_ne_zero hφm))))
        (norm_one_ne_zero hξ_norm)
    have hStarAi : star Ai = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * star (z_li * ηqi * φq) * ξ) := by
      have hStarHalf : star ((2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ)) = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * ξ := by
        have h1 : (2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ) = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * star ξ := by
          rw [← hRhalf]
          have hξ1 := norm_one_mul_star hξ_norm
          have hξne : ξ ≠ 0 := norm_one_ne_zero hξ_norm
          rw [mul_div_assoc', div_eq_iff hξne]
          calc (2 : ℂ)⁻¹ * (rnorm : ℂ) = (2 : ℂ)⁻¹ * (rnorm : ℂ) * (ξ * star ξ) := by rw [hξ1, mul_one]
            _ = _ := by ring
        rw [h1, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
      simp only [Ai]
      calc star (star (z01 * φq) * (z_li * ηqi * φq) * (2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ))
          = star (star (z01 * φq) * (z_li * ηqi * φq)) * star ((2 : ℂ)⁻¹ * ((rnorm : ℂ) / ξ)) := by
              rw [← star_mul', mul_comm (star (z01 * φq) * _)]; congr 1; ring
        _ = _ := by rw [hStarHalf]; simp only [star_mul', star_star]; ring
    have hStarBi : star Bi = (z00 * η a0 b0 * φm) * star (z_ri' * η ai bi * φm) * (aq : ℂ) +
        (z00 * ηcB * φm) * star (z_ri' * ηcbi * φm) * (bq : ℂ) := by
      simp only [Bi, star_add, star_mul', star_star]
      rw [show star (aq : ℂ) = (aq : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
        show star (bq : ℂ) = (bq : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]]
    rw [hStarAi, hStarBi] at hABs
    rw [mul_div_assoc', div_eq_iff hDen]
    have hz01_1 := norm_one_mul_star hz01
    have hφq_1 := norm_one_mul_star hφq
    have hzli_1 := norm_one_mul_star hzli
    have hηqi_1 := norm_one_mul_star hηqi
    have hz00_1 := norm_one_mul_star hz00
    have hη0_1 := norm_one_mul_star (hη a0 b0)
    have hφm_1 := norm_one_mul_star hφm
    have hηi_1 := norm_one_mul_star (hη ai bi)
    have hξ_1 := norm_one_mul_star hξ_norm
    have hEqM := congrArg (fun t => t * (z_li * ηqi * φq * star (z00 * η a0 b0 * φm))) hABs
    simp only [zero_mul, star_mul'] at hEqM ⊢
    -- Cancel unit-norm pairs in `hEqM`:
    have hT1 : ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * (star z_li * star ηqi * star φq) * ξ) *
        (z_li * ηqi * φq * (star z00 * star (η a0 b0) * star φm)) =
        ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * (star z00 * star (η a0 b0) * star φm) * ξ) := by
      calc _ = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * (z_li * star z_li) * (ηqi * star ηqi) * (φq * star φq) *
            (z01 * φq * (star z00 * star (η a0 b0) * star φm) * ξ) := by ring
        _ = _ := by rw [hzli_1, hηqi_1, hφq_1]; ring
    have hT2 : ((z00 * η a0 b0 * φm) * (star z_ri' * star (η ai bi) * star φm) * (aq : ℂ) +
        (z00 * ηcB * φm) * (star z_ri' * star ηcbi * star φm) * (bq : ℂ)) * θi *
        (z_li * ηqi * φq * (star z00 * star (η a0 b0) * star φm)) =
        ((aq : ℂ) + star (η a0 b0) * η ai bi * ηcB * star ηcbi * (bq : ℂ)) *
          (z_li * ηqi * φq * (star z_ri' * star (η ai bi) * star φm) * θi) := by
      have hL1 : ((z00 * η a0 b0 * φm) * (star z_ri' * star (η ai bi) * star φm) * (aq : ℂ) +
          (z00 * ηcB * φm) * (star z_ri' * star ηcbi * star φm) * (bq : ℂ)) * θi *
          (z_li * ηqi * φq * (star z00 * star (η a0 b0) * star φm)) =
          (z00 * star z00) * (φm * star φm) *
            ((η a0 b0 * star (η a0 b0)) * (aq : ℂ) * (z_li * ηqi * φq * (star z_ri' * star (η ai bi) * star φm) * θi) +
              (star (η a0 b0) * ηcB * star ηcbi * (bq : ℂ)) * (z_li * ηqi * φq * (star z_ri' * star φm) * θi)) := by ring
      rw [hL1, hz00_1, hφm_1, hη0_1]
      have hR1 : ((aq : ℂ) + star (η a0 b0) * η ai bi * ηcB * star ηcbi * (bq : ℂ)) *
          (z_li * ηqi * φq * (star z_ri' * star (η ai bi) * star φm) * θi) =
          (aq : ℂ) * (z_li * ηqi * φq * (star z_ri' * star (η ai bi) * star φm) * θi) +
          (η ai bi * star (η ai bi)) * ((star (η a0 b0) * ηcB * star ηcbi * (bq : ℂ)) *
            (z_li * ηqi * φq * (star z_ri' * star φm) * θi)) := by ring
      rw [hR1, hηi_1]; ring
    have hSum0 : ((r0_val / Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * (star z00 * star (η a0 b0) * star φm) * ξ) +
        ((aq : ℂ) + star (η a0 b0) * η ai bi * ηcB * star ηcbi * (bq : ℂ)) *
          (z_li * ηqi * φq * (star z_ri' * star (η ai bi) * star φm) * θi) = 0 := by
      rw [← hT1, ← hT2]; linear_combination hEqM
    linear_combination hSum0
  -- Apply `hAdj_kl_clean` to BOTH `kl0` and `kl1`!
  obtain ⟨θ0, hθ0, hPsi1_eq, hEq0⟩ := hAdj_kl_clean l0_h r0' kl0 w00 w01 ηq0 ηcb1 ψq0 a1 b1
    hkl0_neq.1 hr0'_eq hw00 hw01 hηq0 hηcb1 hψq0 hWl0_m hCB_l_both_zero.1 hWcb1 hWkl0_q hKl0'
  obtain ⟨θ1, hθ1, hPsi2_eq, hEq1⟩ := hAdj_kl_clean l1_h r1' kl1 u00 u01 ηq1 ηcb2 ψq1 a2 b2
    hkl1_neq.1 hr1'_eq hu00 hu01 hηq1 hηcb2 hψq1 hWl1_m hCB_l_both_zero.2 hWcb2 hWkl1_q hKl1'
  -- Now `x0 + x1 = -√2` (from `hConQM`) AND `σ0 * x0 + σ1 * x1 = -√2` (from `hConQCB`)!
  let x0 : ℂ := ((w00 * ηq0 * φq) * star (w01 * η a1 b1 * φm) * θ0) / (z01 * φq * star (z00 * η a0 b0 * φm) * ξ)
  let x1 : ℂ := ((u00 * ηq1 * φq) * star (u01 * η a2 b2 * φm) * θ1) / (z01 * φq * star (z00 * η a0 b0 * φm) * ξ)
  let σ0 : ℂ := star (η a0 b0) * η a1 b1 * ηcB * star ηcb1
  let σ1 : ℂ := star (η a0 b0) * η a2 b2 * ηcB * star ηcb2
  have hDenM : z01 * φq * star (z00 * η a0 b0 * φm) * ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq))
      (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00) (norm_one_ne_zero (hη a0 b0))) (norm_one_ne_zero hφm))))
      (norm_one_ne_zero hξ_norm)
  have hSumX : x0 + x1 = -((Real.sqrt 2 : ℝ) : ℂ) := by
    have hK0m : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 =
        z01 * φq * star (z00 * η a0 b0 * φm) * ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [hFwd_k0_q_x m (η a0 b0) vB hvB hWk0_m, hR0_psi_exact]; ring
    have hOv0 : ∑ p1, ∑ p2, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψ a1 b1 p2 = θ0 * (4 : ℂ)⁻¹ := by
      calc _ = θ0 * ∑ p1, ∑ p2, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψq0 p2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi1_eq p2]; ring
        _ = θ0 * (4 : ℂ)⁻¹ := by rw [hPq0]
    have hOv1 : ∑ p1, ∑ p2, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψ a2 b2 p2 = θ1 * (4 : ℂ)⁻¹ := by
      calc _ = θ1 * ∑ p1, ∑ p2, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψq1 p2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi2_eq p2]; ring
        _ = θ1 * (4 : ℂ)⁻¹ := by rw [hPq1]
    rw [hK0m, hT0_eq, hT1_eq, hOv0, hOv1] at hConQM
    have h4s2 : (4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hs2ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hR : (4 : ℝ) * (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
        field_simp [hs2ne]; rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact_mod_cast hR
    simp only [x0, x1]; rw [← add_div, div_eq_iff hDenM]
    have hM4 := congrArg (· * (4 : ℂ)) hConQM
    have hS : z01 * φq * star (z00 * η a0 b0 * φm) * ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (4 : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * star (z00 * η a0 b0 * φm) * ξ) := by
      calc _ = ((4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (z01 * φq * star (z00 * η a0 b0 * φm) * ξ) := by ring
        _ = _ := by rw [h4s2]
    linear_combination hM4 - hS
  have hSumSX : σ0 * x0 + σ1 * x1 = -((Real.sqrt 2 : ℝ) : ℂ) := by
    have hT0c := (hTermKL_cB l0_h r0' kl0 w00 w01 ηq0 ψq0 a1 b1 hr0'_eq hWkl0_q hKl0').2 ηcb1 hWcb1
    have hT1c := (hTermKL_cB l1_h r1' kl1 u00 u01 ηq1 ψq1 a2 b2 hr1'_eq hWkl1_q hKl1').2 ηcb2 hWcb2
    have hOv0 : ∑ p1, ∑ p2, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψ a1 b1 p2 = θ0 * (4 : ℂ)⁻¹ := by
      calc _ = θ0 * ∑ p1, ∑ p2, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψq0 p2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi1_eq p2]; ring
        _ = θ0 * (4 : ℂ)⁻¹ := by rw [hPq0]
    have hOv1 : ∑ p1, ∑ p2, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψ a2 b2 p2 = θ1 * (4 : ℂ)⁻¹ := by
      calc _ = θ1 * ∑ p1, ∑ p2, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψq1 p2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by rw [hPsi2_eq p2]; ring
        _ = θ1 * (4 : ℂ)⁻¹ := by rw [hPq1]
    rw [hK0_qcb_val, hT0c, hT1c, hOv0, hOv1] at hConQCB
    have h4s2 : (4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hs2ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hR : (4 : ℝ) * (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
        field_simp [hs2ne]; rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact_mod_cast hR
    have hDenCB : z01 * φq * star (z00 * ηcB * φm) * ξ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq))
        (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00) (norm_one_ne_zero hηcB)) (norm_one_ne_zero hφm))))
        (norm_one_ne_zero hξ_norm)
    have hR0 : σ0 * x0 = ((w00 * ηq0 * φq) * star (w01 * ηcb1 * φm) * θ0) / (z01 * φq * star (z00 * ηcB * φm) * ξ) := by
      simp only [σ0, x0]; rw [mul_div_assoc', div_eq_div_iff hDenM hDenCB]
      have h2 := norm_one_mul_star (hη a1 b1); have h3 := norm_one_mul_star hηcB
      simp only [star_mul']
      calc star (η a0 b0) * η a1 b1 * ηcB * star ηcb1 * (w00 * ηq0 * φq * (star w01 * star (η a1 b1) * star φm) * θ0) *
            (z01 * φq * (star z00 * star ηcB * star φm) * ξ)
          = (η a1 b1 * star (η a1 b1)) * (ηcB * star ηcB) *
            (w00 * ηq0 * φq * (star w01 * star ηcb1 * star φm) * θ0 * (z01 * φq * (star z00 * star (η a0 b0) * star φm) * ξ)) := by ring
        _ = _ := by rw [h2, h3]; ring
    have hR1 : σ1 * x1 = ((u00 * ηq1 * φq) * star (u01 * ηcb2 * φm) * θ1) / (z01 * φq * star (z00 * ηcB * φm) * ξ) := by
      simp only [σ1, x1]; rw [mul_div_assoc', div_eq_div_iff hDenM hDenCB]
      have h2 := norm_one_mul_star (hη a2 b2); have h3 := norm_one_mul_star hηcB
      simp only [star_mul']
      calc star (η a0 b0) * η a2 b2 * ηcB * star ηcb2 * (u00 * ηq1 * φq * (star u01 * star (η a2 b2) * star φm) * θ1) *
            (z01 * φq * (star z00 * star ηcB * star φm) * ξ)
          = (η a2 b2 * star (η a2 b2)) * (ηcB * star ηcB) *
            (u00 * ηq1 * φq * (star u01 * star ηcb2 * star φm) * θ1 * (z01 * φq * (star z00 * star (η a0 b0) * star φm) * ξ)) := by ring
        _ = _ := by rw [h2, h3]; ring
    rw [hR0, hR1, ← add_div, div_eq_iff hDenCB]
    have hM4 := congrArg (· * (4 : ℂ)) hConQCB
    have hS : z01 * φq * star (z00 * ηcB * φm) * (ξ * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (4 : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (z01 * φq * star (z00 * ηcB * φm) * ξ) := by
      calc _ = ((4 : ℂ) * ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (z01 * φq * star (z00 * ηcB * φm) * ξ) := by ring
        _ = _ := by rw [h4s2]
    linear_combination hM4 - hS
  -- Sum `hEq0` and `hEq1`: gives `r0_val = 1/2`, contradicting `hr0_lt : r0_val < 1/2`!
  have hSumEq : ((aq : ℂ) + (bq : ℂ)) * (-((Real.sqrt 2 : ℝ) : ℂ)) = -((2 * (r0_val / Real.sqrt 2) : ℝ) : ℂ) := by
    have hAdd : ((aq : ℂ) + σ0 * (bq : ℂ)) * x0 + ((aq : ℂ) + σ1 * (bq : ℂ)) * x1 =
        -((r0_val / Real.sqrt 2 : ℝ) : ℂ) + -((r0_val / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hEq0, hEq1]
    have hLHS : ((aq : ℂ) + σ0 * (bq : ℂ)) * x0 + ((aq : ℂ) + σ1 * (bq : ℂ)) * x1 =
        (aq : ℂ) * (x0 + x1) + (bq : ℂ) * (σ0 * x0 + σ1 * x1) := by ring
    rw [hLHS, hSumX, hSumSX] at hAdd
    have h2 : ((2 * (r0_val / Real.sqrt 2) : ℝ) : ℂ) = ((r0_val / Real.sqrt 2 : ℝ) : ℂ) + ((r0_val / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2]; linear_combination hAdd
  have hRe := congrArg Complex.re hSumEq
  simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.neg_im] at hRe
  rw [hab_sum] at hRe
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2pos
  have hEqR : (2 : ℝ)⁻¹ * Real.sqrt 2 = 2 * (r0_val / Real.sqrt 2) := by linarith
  have hMul : (2 : ℝ)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) = 2 * r0_val := by
    have := congrArg (· * Real.sqrt 2) hEqR
    field_simp [hs2ne] at this ⊢; linarith
  rw [Real.mul_self_sqrt (by norm_num)] at hMul
  linarith

private lemma colHalfMergeB_k0_pairA_sub2_aligned
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m : Bus} {r : Qubit → Qubit → Bus} {vB vBperp : Qubit → ℂ} {η : Qubit → Qubit → ℂ}
    {ψ : Qubit → Qubit → Path → ℂ}
    (_hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    {a0 b0 : Qubit} {k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φm : ℂ}
    (hφm : ‖φm‖ = 1)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * (φm * uY t0 c) * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    -- `ColHalfMergeB W q` aligned data (`vAq = φq • uY t0`, `vAqp = φqp • uY (1 - t0)`):
    {q qA k0_h l0_h l1_h : Bus}
    (hRowL0 : RowRayAB4 W l0_h) (hRowL1 : RowRayAB4 W l1_h)
    {wB wBp : Qubit → ℂ} {R0 : CMatrix Qubit Path} {V0 : CMatrix Qubit Qubit}
    {ηq0 ηq1 ηAq0 ηAq1 φq φqp : ℂ} {ψq0 ψq1 : Path → ℂ}
    (hqA : qA ≠ q) (hmq : m ≠ q) (hmqA : m ≠ qA)
    (hk0l0 : k0_h ≠ l0_h) (hk0l1 : k0_h ≠ l1_h) (hl01 : l0_h ≠ l1_h)
    (hr0_l0 : r a0 b0 ≠ l0_h) (hr0_l1 : r a0 b0 ≠ l1_h)
    (hwB : ∑ d, star (wB d) * wB d = 1) (hwBp : ∑ d, star (wBp d) * wBp d = 1)
    (hwBorth : ∑ d, star (wB d) * wBp d = 0)
    (hφq : ‖φq‖ = 1) (hφqp : ‖φqp‖ = 1)
    (hR0 : R0 * R0ᴴ = 1) (_hV0L : V0ᴴ * V0 = 1) (hV0R : V0 * V0ᴴ = 1)
    (hηq0 : ‖ηq0‖ = 1) (hηq1 : ‖ηq1‖ = 1) (hηAq0 : ‖ηAq0‖ = 1) (hηAq1 : ‖ηAq1‖ = 1)
    (hLamA : ηq0 * star ηAq0 = ηq1 * star ηAq1)
    (hψq0 : ∑ p, star (ψq0 p) * ψq0 p = 1) (hψq1 : ∑ p, star (ψq1 p) * ψq1 p = 1)
    (hψq01 : ∑ p, star (ψq0 p) * ψq1 p = 0)
    (hPq0 : ∑ x1 : Path, ∑ x2 : Path, star (ψq0 x1) * ctx.ω.matrix x1 x2 * ψq0 x2 = (4 : ℂ)⁻¹)
    (hPq1 : ∑ x1 : Path, ∑ x2 : Path, star (ψq1 x1) * ctx.ω.matrix x1 x2 * ψq1 x2 = (4 : ℂ)⁻¹)
    (hR0_om : R0 * ctx.ω.matrix * R0ᴴ = ((2 : ℂ)⁻¹) • Matrix.vecMulVec wB (star wB))
    (_hR0ψ0 : R0.mulVec ψq0 = 0) (_hR0ψ1 : R0.mulVec ψq1 = 0)
    (hSuppQ : ∀ row : Bus, row ≠ k0_h → row ≠ l0_h → row ≠ l1_h →
      mediatorBlock W row q = 0 ∧ mediatorBlock W row qA = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qA → mediatorBlock W k0_h c = 0)
    (hWk0q : ∀ x y c d, W ((c, d), k0_h) ((x, y), q) = (φq * uY t0 c) * R0 d (x, y))
    (hWk0A : ∀ x y c d, W ((c, d), k0_h) ((x, y), qA) = (φqp * uY (1 - t0) c) * (V0 * R0) d (x, y))
    (hWl0q : ∀ x y c d, W ((c, d), l0_h) ((x, y), q) = ηq0 * (φq * uY t0 c) * wB d * star (ψq0 (x, y)))
    (hWl1q : ∀ x y c d, W ((c, d), l1_h) ((x, y), q) = ηq1 * (φq * uY t0 c) * wB d * star (ψq1 (x, y)))
    (hWl0A : ∀ x y c d, W ((c, d), l0_h) ((x, y), qA) = ηAq0 * (φqp * uY (1 - t0) c) * wB d * star (ψq0 (x, y)))
    (hWl1A : ∀ x y c d, W ((c, d), l1_h) ((x, y), qA) = ηAq1 * (φqp * uY (1 - t0) c) * wB d * star (ψq1 (x, y)))
    (hk0ne : k0_h ≠ r a0 b0) (hk01 : k0 ≠ k1)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k c1 c2 x1 x2, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hG0 : ∀ a c m', g (c, m') (a, r a0 b0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hG' : ∀ a c m', g (c, m') (a, k0_h) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hR0g : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = k0_h)
    (hR1g : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = k0_h) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hk0ne hG0 hG' hR0g hR1g
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have hs_ne : s ≠ 1 - s := by rcases qubit_cases s with rfl | rfl <;> decide
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_t0 : ∑ c, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_orth_t1 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  have huY_orth_s0 : ∑ c, star (uY s c) * uY (1 - s) c = 0 := by simpa [hs_ne] using uY_orth s (1 - s)
  have huY_orth_s1 : ∑ c, star (uY (1 - s) c) * uY s c = 0 := by simpa [hs_ne.symm] using uY_orth (1 - s) s
  -- Exact formulas for `W'_{k0, q}`, `W'_{k0, qA} = 0`, `W'_{k1, q} = 0`, `W'_{k1, qA}`:
  have hWr0q : mediatorBlock W (r a0 b0) q = 0 := (hSuppQ (r a0 b0) hk0ne.symm hr0_l0 hr0_l1).1
  have hWr0qA : mediatorBlock W (r a0 b0) qA = 0 := (hSuppQ (r a0 b0) hk0ne.symm hr0_l0 hr0_l1).2
  have hWk0_q : ∀ c d x y, W' ((c, d), k0) ((x, y), q) = z01 * φq * uY (1 - s) c * R0 d (x, y) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]
    calc uY (1 - s) c * z01 * ∑ a', star (uY t0 a') * (φq * uY t0 a' * R0 d (x, y))
        = uY (1 - s) c * z01 * (φq * R0 d (x, y) * ∑ a', star (uY t0 a') * uY t0 a') := by
            simp only [Fin.sum_univ_two]; ring
      _ = _ := by rw [huY_self t0]; ring
  have hWk0_qA : mediatorBlock W' k0 qA = 0 := by
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), qA) = 0; rw [hK0]
    have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), qA) = 0 := fun a' => congrFun (congrFun hWr0qA (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0A]
    calc uY (1 - s) c * z01 * ∑ a', star (uY t0 a') * (φqp * uY (1 - t0) a' * (V0 * R0) d (x, y))
        = uY (1 - s) c * z01 * (φqp * (V0 * R0) d (x, y) * ∑ a', star (uY t0 a') * uY (1 - t0) a') := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY_orth_t0, mul_zero, mul_zero]
  have hWk1_q : mediatorBlock W' k1 q = 0 := by
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), q) = 0; rw [hK1]
    have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]
    calc uY (1 - s) c * z11 * ∑ a', star (uY (1 - t0) a') * (φq * uY t0 a' * R0 d (x, y))
        = uY (1 - s) c * z11 * (φq * R0 d (x, y) * ∑ a', star (uY (1 - t0) a') * uY t0 a') := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY_orth_t1, mul_zero, mul_zero]
  have hWk1_qA : ∀ c d x y, W' ((c, d), k1) ((x, y), qA) = z11 * φqp * uY (1 - s) c * (V0 * R0) d (x, y) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k1) ((x, y), qA) = _; rw [hK1]
    have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), qA) = 0 := fun a' => congrFun (congrFun hWr0qA (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0A]
    calc uY (1 - s) c * z11 * ∑ a', star (uY (1 - t0) a') * (φqp * uY (1 - t0) a' * (V0 * R0) d (x, y))
        = uY (1 - s) c * z11 * (φqp * (V0 * R0) d (x, y) * ∑ a', star (uY (1 - t0) a') * uY (1 - t0) a') := by
            simp only [Fin.sum_univ_two]; ring
      _ = _ := by rw [huY_self (1 - t0)]; ring
  -- Apply `ab4_row_pairA_split` to `r a0 b0` paired with `k0_h`:
  have hDisj_r0 : ∀ c', mediatorBlock W (r a0 b0) c' ≠ 0 → mediatorBlock W k0_h c' = 0 := by
    intro c' hc'
    have hneq : c' ≠ q := fun h => hc' (by rw [h]; exact hWr0q)
    have hneqA : c' ≠ qA := fun h => hc' (by rw [h]; exact hWr0qA)
    exact hSuppK0 c' hneq hneqA
  obtain ⟨c0, c1, UB0, UB1, ζ0, ζ1, ψr0, hc0_ne, hc1_ne, hc01_ne, hUB0L, hUB0R, hUB1L, hUB1R,
    hζ0, hζ1, hψr0, hSupp_r0, hK1_c0, hK0_c1, hWk0_c0, hWk1_c1⟩ :=
    ab4_row_pairA_split data hW hg hk0ne hk01 hz00 hz10 hG0 hG' hR0g hR1g (hRow a0 b0) hDisj_r0
  -- Every column `c' ≠ q` on `k0` is `c0 0` or `c0 1` (and every `c' ≠ qA` on `k1` is `c1 0` or `c1 1`)!
  have hK0_only : ∀ c' : Bus, c' ≠ q → c' ≠ c0 0 → c' ≠ c0 1 → mediatorBlock W' k0 c' = 0 := by
    intro c' hcq hc'0 hc'1
    by_cases h1 : c' = c1 0 ∨ c' = c1 1
    · rcases h1 with rfl | rfl
      · exact hK0_c1 0
      · exact hK0_c1 1
    · push_neg at h1
      by_cases hqAc : c' = qA
      · subst hqAc; exact hWk0_qA
      · ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), c') = 0; rw [hK0]
        have hz0 : mediatorBlock W (r a0 b0) c' = 0 := hSupp_r0 c'
          (fun j => by rcases qubit_cases j with rfl | rfl <;> assumption)
          (fun j => by rcases qubit_cases j with rfl | rfl <;> first | exact h1.1 | exact h1.2)
        have hz1 : mediatorBlock W k0_h c' = 0 := hSuppK0 c' hcq hqAc
        simp only [show ∀ a', W ((a', d), r a0 b0) ((x, y), c') = 0 from fun a' => congrFun (congrFun hz0 (a', d)) (x, y),
          show ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 from fun a' => congrFun (congrFun hz1 (a', d)) (x, y),
          mul_zero, Finset.sum_const_zero, add_zero]
  have hK1_only : ∀ c' : Bus, c' ≠ qA → c' ≠ c1 0 → c' ≠ c1 1 → mediatorBlock W' k1 c' = 0 := by
    intro c' hcqA hc'0 hc'1
    by_cases h0 : c' = c0 0 ∨ c' = c0 1
    · rcases h0 with rfl | rfl
      · exact hK1_c0 0
      · exact hK1_c0 1
    · push_neg at h0
      by_cases hqc : c' = q
      · subst hqc; exact hWk1_q
      · ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), c') = 0; rw [hK1]
        have hz0 : mediatorBlock W (r a0 b0) c' = 0 := hSupp_r0 c'
          (fun j => by rcases qubit_cases j with rfl | rfl <;> first | exact h0.1 | exact h0.2)
          (fun j => by rcases qubit_cases j with rfl | rfl <;> assumption)
        have hz1 : mediatorBlock W k0_h c' = 0 := hSuppK0 c' hqc hcqA
        simp only [show ∀ a', W ((a', d), r a0 b0) ((x, y), c') = 0 from fun a' => congrFun (congrFun hz0 (a', d)) (x, y),
          show ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 from fun a' => congrFun (congrFun hz1 (a', d)) (x, y),
          mul_zero, Finset.sum_const_zero, add_zero]
  -- Exact formula for `W'_{k0, m}`:
  have hWk0_m : ∀ c d x y, W' ((c, d), k0) ((x, y), m) = z00 * η a0 b0 * φm * uY s c * vB d * star (ψ a0 b0 (x, y)) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), k0_h) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSuppK0 m hmq hmqA) (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWm a0 b0]
    calc uY s c * z00 * ∑ a', star (uY t0 a') * (η a0 b0 * (φm * uY t0 a') * vB d * star (ψ a0 b0 (x, y)))
        = uY s c * z00 * (η a0 b0 * φm * vB d * star (ψ a0 b0 (x, y)) * ∑ a', star (uY t0 a') * uY t0 a') := by
            simp only [Fin.sum_univ_two]; ring
      _ = _ := by rw [huY_self t0]; ring
  -- Identify `m ∈ {c0 0, c0 1}` and relate `ψr0` to `ψ a0 b0` (`ψr0 = γψ • ψ a0 b0`, `‖γψ‖ = 1`)!
  have hm_in_c0 : m = c0 0 ∨ m = c0 1 := by
    by_contra h; push_neg at h
    have hZ := hK0_only m hmq h.1 h.2
    obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
    have hψne : ∃ p : Path, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have huYne : uY s 0 ≠ 0 := by fin_cases s <;> simp [uY]
    have hAt := congrFun (congrFun hZ (0, d)) (x, y); change W' ((0, d), k0) ((x, y), m) = 0 at hAt
    rw [hWk0_m] at hAt
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
      (norm_one_ne_zero (hη a0 b0))) (norm_one_ne_zero hφm)) huYne) hd) (star_ne_zero.mpr hxy) hAt
  -- Let `cB` be the OTHER column of `{c0 0, c0 1}`! Extract `ψr0 = γψ • ψ a0 b0` and `W'_{k0, cB}`!
  have hPair_m_cB : ∃ (cB : Bus) (ηcB γψ : ℂ),
      cB ≠ m ∧ cB ≠ q ∧ cB ≠ qA ∧ ‖ηcB‖ = 1 ∧ ‖γψ‖ = 1 ∧
      (∀ p, ψr0 p = γψ * ψ a0 b0 p) ∧
      (∀ c', c' ≠ q → c' ≠ m → c' ≠ cB → mediatorBlock W' k0 c' = 0) ∧
      (∀ c d x y, W' ((c, d), k0) ((x, y), cB) = z00 * ηcB * φm * uY s c * vBperp d * star (ψ a0 b0 (x, y))) := by
    have hMatch : ∀ j : Qubit, m = c0 j →
        ∃ (γψ : ℂ) (ηcB : ℂ), ‖γψ‖ = 1 ∧ ‖ηcB‖ = 1 ∧ (∀ p, ψr0 p = γψ * ψ a0 b0 p) ∧
          (∀ c d x y, W' ((c, d), k0) ((x, y), c0 (1 - j)) = z00 * ηcB * φm * uY s c * vBperp d * star (ψ a0 b0 (x, y))) := by
      intro j hmj
      have hEq : ∀ c d x y, ζ0 j * uY s c * UB0 d j * star (ψr0 (x, y)) =
          z00 * η a0 b0 * φm * uY s c * vB d * star (ψ a0 b0 (x, y)) := fun c d x y => by
        rw [← hWk0_c0 j x y c d, ← hmj]; exact hWk0_m c d x y
      have huYne : uY s 0 ≠ 0 := by fin_cases s <;> simp [uY]
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
      have hψne : ∃ p : Path, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hUBj_ne : UB0 d0 j ≠ 0 := by
        intro h0; have hAt := hEq 0 d0 x0 y0; rw [h0, mul_zero, zero_mul] at hAt
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
          (norm_one_ne_zero (hη a0 b0))) (norm_one_ne_zero hφm)) huYne) hd0) (star_ne_zero.mpr hxy0) hAt.symm
      -- Extract `γψ`:
      let α1 : ℂ := star ((z00 * η a0 b0 * φm * vB d0) / (ζ0 j * UB0 d0 j))
      have hψ_prop : ∀ p : Path, ψr0 p = α1 * ψ a0 b0 p := by
        intro ⟨x, y⟩
        have hAt := hEq 0 d0 x y
        have h1 : (ζ0 j * UB0 d0 j) * star (ψr0 (x, y)) = (z00 * η a0 b0 * φm * vB d0) * star (ψ a0 b0 (x, y)) := by
          have h2 : uY s 0 * ((ζ0 j * UB0 d0 j) * star (ψr0 (x, y))) =
              uY s 0 * ((z00 * η a0 b0 * φm * vB d0) * star (ψ a0 b0 (x, y))) := by linear_combination hAt
          exact mul_left_cancel₀ huYne h2
        have hDen : ζ0 j * UB0 d0 j ≠ 0 := mul_ne_zero (norm_one_ne_zero (hζ0 j)) hUBj_ne
        have h2 : star (ψr0 (x, y)) = ((z00 * η a0 b0 * φm * vB d0) / (ζ0 j * UB0 d0 j)) * star (ψ a0 b0 (x, y)) := by
          rw [div_mul_eq_mul_div, eq_div_iff hDen]; linear_combination h1
        have h3 := congrArg star h2
        simpa [α1, star_mul', star_star] using h3
      have hα1_norm : ‖α1‖ = 1 := by
        have hN : star α1 * α1 = 1 := by
          have h1 : ∑ p : Path, star (ψr0 p) * ψr0 p = (star α1 * α1) * ∑ p : Path, star (ψ a0 b0 p) * ψ a0 b0 p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hψ_prop p, star_mul']; ring
          have hψ1 : ∑ p : Path, star (ψ a0 b0 p) * ψ a0 b0 p = 1 := by simpa using hψ a0 b0 a0 b0
          rw [hψr0, hψ1, mul_one] at h1; exact h1.symm
        have hRe := congrArg Complex.re hN
        rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
        nlinarith [norm_nonneg α1]
      -- Extract `UB0 · j ∥ vB` and hence `UB0 · (1 - j) ∥ vBperp`:
      have hUBj_prop : ∀ d, UB0 d j = ((z00 * η a0 b0 * φm * α1) / ζ0 j) * vB d := by
        intro d
        have hAt := hEq 0 d x0 y0
        rw [hψ_prop (x0, y0), star_mul'] at hAt
        have h1 : uY s 0 * star (ψ a0 b0 (x0, y0)) * (ζ0 j * star α1 * UB0 d j) =
            uY s 0 * star (ψ a0 b0 (x0, y0)) * (z00 * η a0 b0 * φm * vB d) := by linear_combination hAt
        have h2 := mul_left_cancel₀ (mul_ne_zero huYne (star_ne_zero.mpr hxy0)) h1
        have hS := norm_one_mul_star hα1_norm
        field_simp [norm_one_ne_zero (hζ0 j)]
        calc UB0 d j * ζ0 j = ζ0 j * (α1 * star α1) * UB0 d j := by rw [hS, mul_one]; ring
          _ = α1 * (ζ0 j * star α1 * UB0 d j) := by ring
          _ = α1 * (z00 * η a0 b0 * φm * vB d) := by rw [h2]
          _ = _ := by ring
      have hUB1_u : ∑ d : Qubit, star (UB0 d (1 - j)) * UB0 d (1 - j) = 1 := by
        have h := congrFun (congrFun hUB0L (1 - j)) (1 - j); simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      have hUB_orth : ∑ d : Qubit, star (vB d) * UB0 d (1 - j) = 0 := by
        have hne : j ≠ 1 - j := by rcases qubit_cases j with rfl | rfl <;> decide
        have h0 := congrFun (congrFun hUB0L j) (1 - j)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h0
        have hCne : star ((z00 * η a0 b0 * φm * α1) / ζ0 j) ≠ 0 :=
          star_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
            (norm_one_ne_zero (hη a0 b0))) (norm_one_ne_zero hφm)) (norm_one_ne_zero hα1_norm)) (norm_one_ne_zero (hζ0 j)))
        have hMul : star ((z00 * η a0 b0 * φm * α1) / ζ0 j) * ∑ d : Qubit, star (vB d) * UB0 d (1 - j) = 0 := by
          rw [Finset.mul_sum]
          calc _ = ∑ d, star (UB0 d j) * UB0 d (1 - j) := Finset.sum_congr rfl fun d _ => by rw [hUBj_prop d, star_mul']; ring
            _ = 0 := h0
        exact (mul_eq_zero.mp hMul).resolve_left hCne
      obtain ⟨β, hβ, hUB1_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hUB1_u hvBorth hUB_orth
      let ηcB : ℂ := ζ0 (1 - j) * β * star α1 * star z00 * star φm
      have hηcB : ‖ηcB‖ = 1 := by simp [ηcB, hζ0 (1 - j), hβ, hα1_norm, hz00, hφm]
      refine ⟨α1, ηcB, hα1_norm, hηcB, hψ_prop, fun c d x y => ?_⟩
      change (localLiftA g * W) ((c, d), k0) ((x, y), c0 (1 - j)) = _
      rw [hWk0_c0 (1 - j) x y c d, hUB1_eq d, hψ_prop (x, y), star_mul']
      have hZ0 := norm_one_mul_star hz00; have hF0 := norm_one_mul_star hφm
      calc ζ0 (1 - j) * uY s c * (β * vBperp d) * (star α1 * star (ψ a0 b0 (x, y)))
          = (z00 * star z00) * (φm * star φm) * (ζ0 (1 - j) * β * star α1 * uY s c * vBperp d * star (ψ a0 b0 (x, y))) := by
              rw [hZ0, hF0]; ring
        _ = z00 * ηcB * φm * uY s c * vBperp d * star (ψ a0 b0 (x, y)) := by simp only [ηcB]; ring
    have hc0_neq : ∀ j, c0 j ≠ q ∧ c0 j ≠ qA := fun j => by
      have hUBj_ne : ∃ d, UB0 d j ≠ 0 := unit_vec_ne_zero (by
        have h := congrFun (congrFun hUB0L j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h)
      have hψne : ∃ p : Path, ψr0 p ≠ 0 := by by_contra h0; push_neg at h0; simp [h0] at hψr0
      obtain ⟨d, hd⟩ := hUBj_ne; obtain ⟨⟨x, y⟩, hxy⟩ := hψne
      refine ⟨fun hEq => ?_, fun hEq => ?_⟩
      · have hS0 : ∑ c, star (uY s c) * W' ((c, d), k0) ((x, y), c0 j) = 0 := by
          rw [hEq]; simp_rw [hWk0_q]
          calc _ = (∑ c, star (uY s c) * uY (1 - s) c) * (z01 * φq * R0 d (x, y)) := by simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_orth_s0, zero_mul]
        have hS1 : ∑ c, star (uY s c) * W' ((c, d), k0) ((x, y), c0 j) = ζ0 j * UB0 d j * star (ψr0 (x, y)) := by
          simp_rw [show ∀ c, W' ((c, d), k0) ((x, y), c0 j) = ζ0 j * uY s c * UB0 d j * star (ψr0 (x, y)) from
            fun c => hWk0_c0 j x y c d]
          calc _ = (∑ c, star (uY s c) * uY s c) * (ζ0 j * UB0 d j * star (ψr0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            _ = _ := by rw [huY_self s, one_mul]
        rw [hS1] at hS0
        exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ0 j)) hd) (star_ne_zero.mpr hxy) hS0
      · have hAt : W' ((0, d), k0) ((x, y), c0 j) = 0 := by
          rw [hEq]; exact congrFun (congrFun hWk0_qA (0, d)) (x, y)
        rw [show W' ((0, d), k0) ((x, y), c0 j) = ζ0 j * uY s 0 * UB0 d j * star (ψr0 (x, y)) from
          hWk0_c0 j x y 0 d] at hAt
        have huYs0 : uY s 0 ≠ 0 := by fin_cases s <;> simp [uY]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ0 j)) huYs0) hd) (star_ne_zero.mpr hxy) hAt
    rcases hm_in_c0 with hm0 | hm1
    · obtain ⟨γψ, ηcB, hγψ, hηcB, hψp, hW1⟩ := hMatch 0 hm0
      exact ⟨c0 1, ηcB, γψ, by rw [hm0]; exact hc0_ne.symm, (hc0_neq 1).1, (hc0_neq 1).2, hηcB, hγψ, hψp,
        fun c' h1 h2 h3 => hK0_only c' h1 (by rwa [← hm0]) h3, by simpa using hW1⟩
    · obtain ⟨γψ, ηcB, hγψ, hηcB, hψp, hW0⟩ := hMatch 1 hm1
      exact ⟨c0 0, ηcB, γψ, by rw [hm1]; exact hc0_ne, (hc0_neq 0).1, (hc0_neq 0).2, hηcB, hγψ, hψp,
        fun c' h1 h2 h3 => hK0_only c' h1 h3 (by rwa [← hm1]), by simpa using hW0⟩
  obtain ⟨cB, ηcB, γψ, hcBm, hcBq, hcBqA, hηcB, hγψ, hψr0_eq, hK0_three, hWk0_cB⟩ := hPair_m_cB
  -- Helper A: If `ψ a0 b0 = R0ᴴ *ᵥ v`, then `‖⟨R0ᴴ wB | ω | ψ a0 b0⟩‖ = (2 * √2)⁻¹`!
  have hRowSpace_norm : ∀ (v : Qubit → ℂ), (∀ p, ψ a0 b0 p = R0ᴴ.mulVec v p) →
      ‖∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2‖ =
        (2 * Real.sqrt 2)⁻¹ := by
    intro v hv_eq
    have hv_om : ∀ u : Qubit → ℂ, ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec u p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec v p2 =
        (2 : ℂ)⁻¹ * (∑ d, star (u d) * wB d) * (∑ d, star (wB d) * v d) := by
      intro u
      calc ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec u p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec v p2
          = ∑ d1 : Qubit, ∑ d2 : Qubit, star (u d1) * (R0 * ctx.ω.matrix * R0ᴴ) d1 d2 * v d2 :=
              quad_vec_R_pull R0 ctx.ω.matrix u v
        _ = _ := by
              rw [hR0_om]
              simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    have hP_eq : (4 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (∑ d, star (v d) * wB d) * (∑ d, star (wB d) * v d) := by
      rw [← hv_om v, ← hP a0 b0]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by rw [hv_eq p1, hv_eq p2]
    have hDotSq : ‖∑ d, star (wB d) * v d‖ ^ 2 = (2 : ℝ)⁻¹ := by
      have hConj : ∑ d, star (v d) * wB d = star (∑ d, star (wB d) * v d) := by
        simp only [star_sum, star_mul', star_star, mul_comm]
      rw [hConj] at hP_eq
      have hRe := congrArg Complex.re hP_eq
      have hR : ((2 : ℂ)⁻¹ * star (∑ d, star (wB d) * v d) * (∑ d, star (wB d) * v d)).re =
          (2 : ℝ)⁻¹ * ‖∑ d, star (wB d) * v d‖ ^ 2 := by
        have h2c : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [mul_assoc, star_mul_self_eq_norm_sq, h2c, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h4 : ((4 : ℂ)⁻¹).re = (4 : ℝ)⁻¹ := by norm_num
      rw [h4, hR] at hRe; linarith
    have hDotNorm : ‖∑ d, star (wB d) * v d‖ = (Real.sqrt 2)⁻¹ := by
      have h1 : ‖∑ d, star (wB d) * v d‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [hDotSq, inv_pow, Real.sq_sqrt (by norm_num)]
      have hnn1 : 0 ≤ ‖∑ d, star (wB d) * v d‖ := norm_nonneg _
      have hnn2 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      nlinarith
    have hVal : ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2 =
        (2 : ℂ)⁻¹ * (∑ d, star (wB d) * v d) := by
      have h1 := hv_om wB
      rw [hwB, mul_one] at h1
      calc _ = ∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * R0ᴴ.mulVec v p2 :=
            Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by rw [hv_eq p2]
        _ = _ := h1
    rw [hVal, norm_mul, norm_inv, Complex.norm_ofNat, hDotNorm]
    rw [mul_inv]
  -- Helper B: `(uY(1-s), wB ; uY s, vx)` contraction of `W'_{k0, q} * ω * (W'_{k0, x})ᴴ`!
  have hFwd_k0_q_x : ∀ (x : Bus) (ηx : ℂ) (vx : Qubit → ℂ),
      (∑ d, star (vx d) * vx d = 1) →
      (∀ c d a b, W' ((c, d), k0) ((a, b), x) = z00 * ηx * φm * uY s c * vx d * star (ψ a0 b0 (a, b))) →
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
        (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 x)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vx d2 =
      z01 * φq * star (z00 * ηx * φm) *
        (∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2) := by
    intro x ηx vx hvx hWx
    have hRw : ∀ p1 : Path,
        (∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' k0 q (c1, d1) p1) =
          z01 * φq * star (R0ᴴ.mulVec wB p1) := by
      intro ⟨a1, b1⟩
      change ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), k0) ((a1, b1), q) = _
      simp_rw [hWk0_q]
      have h1 : ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * (z01 * φq * uY (1 - s) c1 * R0 d1 (a1, b1)) =
          z01 * φq * (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (wB d1) * R0 d1 (a1, b1)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self (1 - s), mul_one]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    have hRx : ∀ p2 : Path,
        (∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' k0 x (c2, d2) p2) * uY s c2 * vx d2) =
          star (z00 * ηx * φm) * ψ a0 b0 p2 := by
      intro ⟨a2, b2⟩
      change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k0) ((a2, b2), x)) * uY s c2 * vx d2 = _
      simp_rw [hWx]
      have h1 : ∑ c2 : Qubit, ∑ d2 : Qubit, star (z00 * ηx * φm * uY s c2 * vx d2 * star (ψ a0 b0 (a2, b2))) * uY s c2 * vx d2 =
          star (z00 * ηx * φm) * (∑ c2, star (uY s c2) * uY s c2) * (∑ d2, star (vx d2) * vx d2) * ψ a0 b0 (a2, b2) := by
        simp only [Fin.sum_univ_two, star_mul', star_star]; ring
      rw [h1, huY_self s, hvx]; ring
    rw [quad_block_contract]
    simp_rw [hRw, hRx]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by ring
  -- Helper C: `adj_mat(k0, row) *ᵥ ψ_row = 0` gives `star(z01 φq) * γ_row • R0ᴴ *ᵥ (M_B *ᵥ wB) + C • ψ a0 b0 = 0`!
  have hAdj_k0_extract : ∀ (row : Bus) (γ_row : ℂ) (v_out : Qubit → ℂ) (ψ_row : Path → ℂ),
      row ≠ k0 → (∑ p, star (ψ_row p) * ψ_row p = 1) →
      (∀ c d x y, W' ((c, d), row) ((x, y), q) = γ_row * v_out c * wB d * star (ψ_row (x, y))) →
      ∃ C : ℂ, ∀ p : Path,
        (star (z01 * φq) * γ_row) *
          R0ᴴ.mulVec (fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * v_out c2 * wB d2) p +
        C * ψ a0 b0 p = 0 := by
    intro row γ_row v_out ψ_row hrow hψ_row hWrow_q
    have hAdj := adj_mat_ann_eq data hW'mem hrow.symm
    have hVec := congrArg (fun M : CMatrix Path Path => M.mulVec ψ_row) hAdj
    dsimp only at hVec; rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at hVec
    -- Split sum over `c' : Bus` into `{q, m, cB}` (everything else vanishes on `k0` by `hK0_three`!):
    have hSplit : (∑ c' : Bus, ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' row c').mulVec ψ_row) =
        ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' row q).mulVec ψ_row +
        ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' row m).mulVec ψ_row +
        ((mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' row cB).mulVec ψ_row := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' row c').mulVec ψ_row) (Finset.mem_univ q)
      have h2 := Finset.add_sum_erase (Finset.univ.erase q)
        (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' row c').mulVec ψ_row)
        (Finset.mem_erase.mpr ⟨hmq, Finset.mem_univ m⟩)
      have h3 := Finset.add_sum_erase ((Finset.univ.erase q).erase m)
        (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' row c').mulVec ψ_row)
        (Finset.mem_erase.mpr ⟨hcBm, Finset.mem_erase.mpr ⟨hcBq, Finset.mem_univ cB⟩⟩)
      have hRest : ∑ c' ∈ (((Finset.univ.erase q).erase m).erase cB),
          ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' row c').mulVec ψ_row = 0 := by
        apply Finset.sum_eq_zero; intro c' hc'
        have h3' := Finset.mem_erase.mp hc'
        have h2' := Finset.mem_erase.mp h3'.2
        have h1' := Finset.mem_erase.mp h2'.2
        rw [hK0_three c' h1'.1 h2'.1 h3'.1]; simp
      rw [← h1, ← h2, ← h3, hRest, add_zero, ← add_assoc]
    rw [hSplit] at hVec
    -- Compute the `q` term:
    have hQterm : ∀ p : Path, ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' row q).mulVec ψ_row p =
        (star (z01 * φq) * γ_row) *
          R0ᴴ.mulVec (fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * v_out c2 * wB d2) p := by
      have hA : mediatorBlock W' k0 q = Matrix.of fun (q1 p' : Path) => uY (1 - s) q1.1 * (z01 * φq) * R0 q1.2 p' := by
        ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k0) ((x, y), q) = _; rw [hWk0_q]; simp only [Matrix.of_apply]; ring
      have hB : mediatorBlock W' row q = Matrix.of fun (q1 p' : Path) => γ_row * v_out q1.1 * wB q1.2 * star (ψ_row p') := by
        ext ⟨c, d⟩ ⟨x, y⟩; exact hWrow_q c d x y
      intro p; rw [hA, hB]
      exact adj_hmb_mulVec_pull (uY (1 - s)) (z01 * φq) R0 γ_row v_out wB ψ_row ctx.ω.matrix hψ_row p
    -- Both `m` and `cB` terms are scalar multiples of `ψ a0 b0`:
    let Fm : Path → ℂ := fun q1 => z00 * η a0 b0 * φm * uY s q1.1 * vB q1.2
    let FcB : Path → ℂ := fun q1 => z00 * ηcB * φm * uY s q1.1 * vBperp q1.2
    let Cm : ℂ := ∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (Fm q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' row m q2 p2 * ψ_row p2
    let CcB : ℂ := ∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (FcB q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' row cB q2 p2 * ψ_row p2
    refine ⟨Cm + CcB, fun ⟨x1, y1⟩ => ?_⟩
    have hAt := congrFun hVec (x1, y1)
    simp only [Pi.add_apply, Pi.zero_apply] at hAt
    have hMblock : mediatorBlock W' k0 m = Matrix.of (fun q p => Fm q * star (ψ a0 b0 p)) := by
      ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_m c d x y
    have hCBblock : mediatorBlock W' k0 cB = Matrix.of (fun q p => FcB q * star (ψ a0 b0 p)) := by
      ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_cB c d x y
    have hMterm : ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' row m).mulVec ψ_row (x1, y1) =
        Cm * ψ a0 b0 (x1, y1) := by
      rw [hMblock]; exact adj_rank1_mulVec_pull Fm (ψ a0 b0) ctx.ω.matrix (mediatorBlock W' row m) ψ_row (x1, y1)
    have hCBterm : ((mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' row cB).mulVec ψ_row (x1, y1) =
        CcB * ψ a0 b0 (x1, y1) := by
      rw [hCBblock]; exact adj_rank1_mulVec_pull FcB (ψ a0 b0) ctx.ω.matrix (mediatorBlock W' row cB) ψ_row (x1, y1)
    rw [hQterm (x1, y1), hMterm, hCBterm] at hAt
    linear_combination hAt
  -- Helper D: If `l_m` is `MonoA` and `l_p` is `PairA`, `fwd_{W'}(q, qA) = 0` kills it immediately!
  have hKillMixed : ∀ (l_m l_p : Bus) (ηm ηAm : ℂ) (ψm : Path → ℂ) (lo_m : Bus) (Um : CMatrix Qubit Qubit),
      l_m ≠ l_p → l_m ≠ k0_h → l_p ≠ k0_h → l_p ≠ r a0 b0 →
      ‖ηm‖ = 1 → ‖ηAm‖ = 1 → (∑ p, star (ψm p) * ψm p = 1) →
      (∑ x1 : Path, ∑ x2 : Path, star (ψm x1) * ctx.ω.matrix x1 x2 * ψm x2 = (4 : ℂ)⁻¹) →
      (∀ row, row ≠ k0_h → row ≠ l_m → row ≠ l_p → mediatorBlock W row q = 0 ∧ mediatorBlock W row qA = 0) →
      (∀ x y c d, W ((c, d), l_m) ((x, y), q) = ηm * (φq * uY t0 c) * wB d * star (ψm (x, y))) →
      (∀ x y c d, W ((c, d), l_m) ((x, y), qA) = ηAm * (φqp * uY (1 - t0) c) * wB d * star (ψm (x, y))) →
      Umᴴ * Um = 1 → Um * Umᴴ = 1 →
      (∀ a c m', g (c, m') (a, l_m) = if m' = lo_m then Um c a else 0) →
      ¬ IsMonomialCol g l_p → False := by
    intro l_m l_p ηm ηAm ψm lo_m Um hmp hmk hpk hpr hηm hηAm hψm hPm hSuppMP hWlmq hWlmA hUmL hUmR hGm hNMp
    obtain ⟨rp', kp0, kp1, sp, wp00, wp10, wp01, wp11, hrp'_ne, hkp01, hwp00, hwp10, hwp01, hwp11, _, hGp0, hGp', hRgp0, hRgp1⟩ :=
      ab4_disj_pairA_norm data hg hNMp t0
    have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
    have hrp'_k0 : rp' ≠ k0_h := by
      intro hEq; rcases hEq.symm with rfl
      have h1 : g (0, kp0) (0, k0_h) ≠ 0 := by
        rw [hGp' 0 0 kp0, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - sp)) (mul_ne_zero (norm_one_ne_zero hwp01) (star_ne_zero.mpr (huYne0 t0)))
      have hk_in : kp0 = k0 ∨ kp0 = k1 := by
        by_contra h; push_neg at h; exact h1 (by rw [hG' 0 0 kp0, if_neg h.1, if_neg h.2, mul_zero])
      have h2 : g (0, kp0) (0, l_p) ≠ 0 := by
        rw [hGp0 0 0 kp0, if_pos rfl]
        exact mul_ne_zero (huYne0 sp) (mul_ne_zero (norm_one_ne_zero hwp00) (star_ne_zero.mpr (huYne0 t0)))
      rcases hk_in with rfl | rfl
      · rcases hR0g 0 0 l_p h2 with hL | hL
        · exact hpr hL
        · exact hpk hL
      · rcases hR1g 0 0 l_p h2 with hL | hL
        · exact hpr hL
        · exact hpk hL
    have hrp'_lm : rp' ≠ l_m := by
      intro hEq; rcases hEq.symm with rfl
      have h1 : g (0, kp0) (0, l_m) ≠ 0 := by
        rw [hGp' 0 0 kp0, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - sp)) (mul_ne_zero (norm_one_ne_zero hwp01) (star_ne_zero.mpr (huYne0 t0)))
      have hk_eq : kp0 = lo_m := by by_contra hne; exact h1 (by rw [hGm 0 0 kp0, if_neg hne])
      subst hk_eq
      have h2 : g (0, kp0) (0, l_p) ≠ 0 := by
        rw [hGp0 0 0 kp0, if_pos rfl]
        exact mul_ne_zero (huYne0 sp) (mul_ne_zero (norm_one_ne_zero hwp00) (star_ne_zero.mpr (huYne0 t0)))
      exact h2 (isMonomialCol_row_zero hgUnitR hUmR hGm 0 0 l_p hmp.symm)
    have hWrp' : mediatorBlock W rp' q = 0 ∧ mediatorBlock W rp' qA = 0 := hSuppMP rp' hrp'_k0 hrp'_lm hrp'_ne
    obtain ⟨hKp0, hKp1⟩ := localLiftA_mul_row_pair g W hkp01 hrp'_ne hGp0 hGp' hRgp0 hRgp1
    -- `W'_{kp0, qA} = 0` and `W'_{kp1, q} = 0`!
    have hWkp0_qA : mediatorBlock W' kp0 qA = 0 := by
      ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kp0) ((x, y), qA) = 0; rw [hKp0]
      have hz1 : ∀ a', W ((a', d), rp') ((x, y), qA) = 0 := fun a' => congrFun (congrFun hWrp'.2 (a', d)) (x, y)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero]
      by_cases hp0 : l_p = l0_h
      · subst hp0; simp_rw [hWl0A]
        calc uY sp c * wp00 * ∑ a', star (uY t0 a') * (ηAq0 * (φqp * uY (1 - t0) a') * wB d * star (ψq0 (x, y)))
            = uY sp c * wp00 * (ηAq0 * φqp * wB d * star (ψq0 (x, y)) * ∑ a', star (uY t0 a') * uY (1 - t0) a') := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huY_orth_t0, mul_zero, mul_zero]
      · by_cases hp1 : l_p = l1_h
        · subst hp1; simp_rw [hWl1A]
          calc uY sp c * wp00 * ∑ a', star (uY t0 a') * (ηAq1 * (φqp * uY (1 - t0) a') * wB d * star (ψq1 (x, y)))
              = uY sp c * wp00 * (ηAq1 * φqp * wB d * star (ψq1 (x, y)) * ∑ a', star (uY t0 a') * uY (1 - t0) a') := by
                  simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_orth_t0, mul_zero, mul_zero]
        · have hz2 : ∀ a', W ((a', d), l_p) ((x, y), qA) = 0 := fun a' =>
            congrFun (congrFun (hSuppQ l_p hpk hp0 hp1).2 (a', d)) (x, y)
          simp [hz2]
    have hWkp1_q : mediatorBlock W' kp1 q = 0 := by
      ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kp1) ((x, y), q) = 0; rw [hKp1]
      have hz1 : ∀ a', W ((a', d), rp') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWrp'.1 (a', d)) (x, y)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero]
      have hWl_q : ∃ (ηpq : ℂ) (ψpq : Path → ℂ), ∀ a' d x y, W ((a', d), l_p) ((x, y), q) = ηpq * (φq * uY t0 a') * wB d * star (ψpq (x, y)) := by
        by_cases hp0 : l_p = l0_h
        · subst hp0; exact ⟨ηq0, ψq0, fun a' d x y => hWl0q x y a' d⟩
        · by_cases hp1 : l_p = l1_h
          · subst hp1; exact ⟨ηq1, ψq1, fun a' d x y => hWl1q x y a' d⟩
          · exact ⟨0, ψq0, fun a' d x y => by
              have hz := congrFun (congrFun (hSuppQ l_p hpk hp0 hp1).1 (a', d)) (x, y)
              simpa using hz⟩
      obtain ⟨ηpq, ψpq, hFpq⟩ := hWl_q
      simp_rw [hFpq]
      calc uY sp c * wp10 * ∑ a', star (uY (1 - t0) a') * (ηpq * (φq * uY t0 a') * wB d * star (ψpq (x, y)))
          = uY sp c * wp10 * (ηpq * φq * wB d * star (ψpq (x, y)) * ∑ a', star (uY (1 - t0) a') * uY t0 a') := by
              simp only [Fin.sum_univ_two]; ring
        _ = 0 := by rw [huY_orth_t1, mul_zero, mul_zero]
    -- Now `fwd_{W'}(q, qA) = 0` has ONLY `lo_m`!
    have hFwd := (ctx.hAnn W' hW'mem (matUnit q qA) (data.hB1 q qA hqA.symm)).1
    rw [partialTraceRight_mul_matUnit] at hFwd
    have hOnly : ∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ =
        mediatorBlock W' lo_m q * ctx.ω.matrix * (mediatorBlock W' lo_m qA)ᴴ := by
      rw [Finset.sum_eq_single lo_m]
      · intro row _ hrow
        by_cases h1 : row = k0; · subst h1; rw [hWk0_qA]; simp
        by_cases h2 : row = k1; · subst h2; rw [hWk1_q]; simp
        by_cases h3 : row = kp0; · subst h3; rw [hWkp0_qA]; simp
        by_cases h4 : row = kp1; · subst h4; rw [hWkp1_q]; simp
        have hZ : mediatorBlock W' row q = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0; rw [localLiftA_mul_apply]
          apply Finset.sum_eq_zero; intro r1 _
          by_cases hr1 : r1 = k0_h; · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hG' a' c row, if_neg h1, if_neg h2, mul_zero, zero_mul]
          by_cases hr2 : r1 = l_m; · subst hr2; apply Finset.sum_eq_zero; intro a' _; rw [hGm a' c row, if_neg hrow, zero_mul]
          by_cases hr3 : r1 = l_p; · subst hr3; apply Finset.sum_eq_zero; intro a' _; rw [hGp0 a' c row, if_neg h3, if_neg h4, mul_zero, zero_mul]
          apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hSuppMP r1 hr1 hr2 hr3).1 (a', d)) (x, y)
          change W ((a', d), r1) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
        rw [hZ]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hOnly] at hFwd
    -- Contract `hFwd` with `wB, wB` to get `(1/4) * ηm * star ηAm * |Um (φq uY t0)⟩⟨Um (φqp uY(1-t0))| = 0`:
    have hMat0 : ((4 : ℂ)⁻¹ * (ηm * star ηAm)) •
        Matrix.vecMulVec (Um.mulVec (fun c => φq * uY t0 c)) (star (Um.mulVec (fun c => φqp * uY (1 - t0) c))) = 0 := by
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
          (mediatorBlock W' lo_m q * ctx.ω.matrix * (mediatorBlock W' lo_m qA)ᴴ) (a1, d1) (a2, d2) * wB d2 = 0 := by
        rw [hFwd]; simp
      have hEq := ab4_disj_mono_fwd_term hgUnitR hUmR hGm hwB hwB hPm hWlmq hWlmA a1 a2
      rw [hEq] at hCon
      simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon
    have hu1 : ∑ c, star (φq * uY t0 c) * (φq * uY t0 c) = 1 := by
      have h1 : ∑ c, star (φq * uY t0 c) * (φq * uY t0 c) = (φq * star φq) * ∑ c, star (uY t0 c) * uY t0 c := by
        simp only [Fin.sum_univ_two, star_mul']; ring
      rw [h1, norm_one_mul_star hφq, huY_self t0, mul_one]
    have hu2 : ∑ c, star (φqp * uY (1 - t0) c) * (φqp * uY (1 - t0) c) = 1 := by
      have h1 : ∑ c, star (φqp * uY (1 - t0) c) * (φqp * uY (1 - t0) c) = (φqp * star φqp) * ∑ c, star (uY (1 - t0) c) * uY (1 - t0) c := by
        simp only [Fin.sum_univ_two, star_mul']; ring
      rw [h1, norm_one_mul_star hφqp, huY_self (1 - t0), mul_one]
    obtain ⟨a1, ha1⟩ := unit_vec_ne_zero (unit_mulVec_unit hUmL hu1)
    obtain ⟨a2, ha2⟩ := unit_vec_ne_zero (unit_mulVec_unit hUmL hu2)
    have hAt := congrFun (congrFun hMat0 a1) a2
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, smul_eq_mul] at hAt
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hηm) (star_ne_zero.mpr (norm_one_ne_zero hηAm))))
      (mul_ne_zero ha1 (star_ne_zero.mpr ha2)) hAt
  -- NOW SPLIT ON `hgDich l0_h` and `hgDich l1_h`!
  by_cases hM0 : IsMonomialCol g l0_h <;> by_cases hM1 : IsMonomialCol g l1_h
  · -- **CASE 2b: BOTH `l0_h` AND `l1_h` are `MonoA` (`U0, U1` → `lo0, lo1`)!**
    obtain ⟨lo0, U0, hU0L, hU0R, hG_l0⟩ := hM0
    obtain ⟨lo1, U1, hU1L, hU1R, hG_l1⟩ := hM1
    have hlo01 : lo0 ≠ lo1 := by
      intro hEq; subst hEq
      have h0 : ∀ c a, U1 c a = 0 := fun c a => by
        have hz := isMonomialCol_row_zero hgUnitR hU0R hG_l0 a c l1_h hl01.symm; simpa [hG_l1] using hz
      have h1 := congrFun (congrFun hU1L 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h0] at h1
    have hlo0_k0 : lo0 ≠ k0 := by
      intro hEq; subst hEq
      have h1 : g (0, lo0) (0, k0_h) ≠ 0 := by
        rw [hG' 0 0 lo0, if_pos rfl]
        have huYne : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
        exact mul_ne_zero (huYne (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne t0)))
      exact h1 (isMonomialCol_row_zero hgUnitR hU0R hG_l0 0 0 k0_h hk0l0)
    have hlo0_k1 : lo0 ≠ k1 := by
      intro hEq; subst hEq
      have h1 : g (0, lo0) (0, k0_h) ≠ 0 := by
        rw [hG' 0 0 lo0, if_neg hk01.symm, if_pos rfl]
        have huYne : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
        exact mul_ne_zero (huYne (1 - s)) (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (huYne (1 - t0))))
      exact h1 (isMonomialCol_row_zero hgUnitR hU0R hG_l0 0 0 k0_h hk0l0)
    have hlo1_k0 : lo1 ≠ k0 := by
      intro hEq; subst hEq
      have h1 : g (0, lo1) (0, k0_h) ≠ 0 := by
        rw [hG' 0 0 lo1, if_pos rfl]
        have huYne : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
        exact mul_ne_zero (huYne (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne t0)))
      exact h1 (isMonomialCol_row_zero hgUnitR hU1R hG_l1 0 0 k0_h hk0l1)
    have hlo1_k1 : lo1 ≠ k1 := by
      intro hEq; subst hEq
      have h1 : g (0, lo1) (0, k0_h) ≠ 0 := by
        rw [hG' 0 0 lo1, if_neg hk01.symm, if_pos rfl]
        have huYne : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
        exact mul_ne_zero (huYne (1 - s)) (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (huYne (1 - t0))))
      exact h1 (isMonomialCol_row_zero hgUnitR hU1R hG_l1 0 0 k0_h hk0l1)
    -- Step 2b.1: `fwd_{W'}(q, qA) = 0` forces `|U0 (uY t0)⟩⟨U0 (uY (1-t0))| + |U1 (uY t0)⟩⟨U1 (uY (1-t0))| = 0`,
    -- hence `U1 *ᵥ uY t0 = β • (U0 *ᵥ uY t0)` (`‖β‖ = 1`) and `|U1 uY t0⟩⟨U1 uY t0| = |U0 uY t0⟩⟨U0 uY t0|`!
    have hU01_proj : Matrix.vecMulVec (U1.mulVec (uY t0)) (star (U1.mulVec (uY t0))) =
        Matrix.vecMulVec (U0.mulVec (uY t0)) (star (U0.mulVec (uY t0))) := by
      have hFwd := (ctx.hAnn W' hW'mem (matUnit q qA) (data.hB1 q qA hqA.symm)).1
      rw [partialTraceRight_mul_matUnit] at hFwd
      have hSum2 : ∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ =
          mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 qA)ᴴ +
          mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 qA)ᴴ := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ) (Finset.mem_univ lo0)
        have h2 := Finset.add_sum_erase (Finset.univ.erase lo0)
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ)
          (Finset.mem_erase.mpr ⟨hlo01.symm, Finset.mem_univ lo1⟩)
        have hRest : ∑ row ∈ (Finset.univ.erase lo0).erase lo1,
            mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ = 0 := by
          apply Finset.sum_eq_zero; intro row hrow
          have hne1 := (Finset.mem_erase.mp hrow).1
          have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
          by_cases hk0' : row = k0; · subst hk0'; rw [hWk0_qA]; simp
          by_cases hk1' : row = k1; · subst hk1'; rw [hWk1_q]; simp
          have hZ : mediatorBlock W' row q = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0; rw [localLiftA_mul_apply]
            apply Finset.sum_eq_zero; intro r1 _
            by_cases hr1 : r1 = k0_h; · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hG' a' c row, if_neg hk0', if_neg hk1', mul_zero, zero_mul]
            by_cases hr2 : r1 = l0_h; · subst hr2; apply Finset.sum_eq_zero; intro a' _; rw [hG_l0 a' c row, if_neg hne0, zero_mul]
            by_cases hr3 : r1 = l1_h; · subst hr3; apply Finset.sum_eq_zero; intro a' _; rw [hG_l1 a' c row, if_neg hne1, zero_mul]
            apply Finset.sum_eq_zero; intro a' _
            have hz := congrFun (congrFun (hSuppQ r1 hr1 hr2 hr3).1 (a', d)) (x, y)
            change W ((a', d), r1) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
          rw [hZ]; simp
        rw [← h1, ← h2, hRest, add_zero]
      rw [hSum2] at hFwd
      have hOuterEq : Matrix.vecMulVec (U0.mulVec (uY t0)) (star (U0.mulVec (uY (1 - t0)))) =
          -(Matrix.vecMulVec (U1.mulVec (uY t0)) (star (U1.mulVec (uY (1 - t0))))) := by
        ext a1 a2
        have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
            (mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 qA)ᴴ +
             mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 qA)ᴴ) (a1, d1) (a2, d2) * wB d2 = 0 := by
          rw [hFwd]; simp
        have hT0 := ab4_disj_mono_fwd_term hgUnitR hU0R hG_l0 hwB hwB hPq0 hWl0q hWl0A a1 a2
        have hT1 := ab4_disj_mono_fwd_term hgUnitR hU1R hG_l1 hwB hwB hPq1 hWl1q hWl1A a1 a2
        have hSplit : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
            (mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 qA)ᴴ +
             mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 qA)ᴴ) (a1, d1) (a2, d2) * wB d2 =
            (4 : ℂ)⁻¹ * (ηq0 * star ηAq0) * (φq * star φqp) *
              (U0.mulVec (uY t0) a1 * star (U0.mulVec (uY (1 - t0)) a2) +
               U1.mulVec (uY t0) a1 * star (U1.mulVec (uY (1 - t0)) a2)) := by
          have hS : ∀ (A B : CMatrix Path Path),
              ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (A + B) (a1, d1) (a2, d2) * wB d2 =
              (∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * A (a1, d1) (a2, d2) * wB d2) +
              (∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * B (a1, d1) (a2, d2) * wB d2) := fun A B => by
            simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
          rw [hS, hT0, hT1, hLamA]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
        rw [hSplit] at hCon
        have hCoeff_ne : (4 : ℂ)⁻¹ * (ηq0 * star ηAq0) * (φq * star φqp) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hηq0) (star_ne_zero.mpr (norm_one_ne_zero hηAq0))))
            (mul_ne_zero (norm_one_ne_zero hφq) (star_ne_zero.mpr (norm_one_ne_zero hφqp)))
        have hZ := (mul_eq_zero.mp hCon).resolve_left hCoeff_ne
        simp only [Matrix.vecMulVec_apply, Matrix.neg_apply, Pi.star_apply]
        linear_combination hZ
      obtain ⟨β, hβ, hU1_eq, _⟩ := unit_vec_eq_smul_of_outer_eq
        (v2 := fun a => -(U1.mulVec (uY (1 - t0)) a))
        (unit_mulVec_unit hU0L (huY_self t0)) (unit_mulVec_unit hU0L (huY_self (1 - t0)))
        (unit_mulVec_unit hU1L (huY_self t0)) (by
          have h1 := unit_mulVec_unit hU1L (huY_self (1 - t0))
          simpa [star_neg, neg_mul, mul_neg, neg_neg] using h1)
        (fun a1 a2 => by
          have h := congrFun (congrFun hOuterEq a1) a2
          simp only [Matrix.vecMulVec_apply, Matrix.neg_apply, Pi.star_apply] at h
          rw [star_neg, mul_neg]; exact h)
      ext a1 a2; simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      rw [hU1_eq a1, hU1_eq a2]
      calc (β * U0.mulVec (uY t0) a1) * star (β * U0.mulVec (uY t0) a2)
          = (β * star β) * (U0.mulVec (uY t0) a1 * star (U0.mulVec (uY t0) a2)) := by simp only [star_mul']; ring
        _ = _ := by rw [norm_one_mul_star hβ, one_mul]
    -- Step 2b.2: Prove `ψ a0 b0 ∈ row_space(R0)` via `adj_mat(k0, lo0)` and `adj_mat(k1, lo0)`!
    have hPsi_in_rowSpace : ∃ v : Qubit → ℂ, ∀ p, ψ a0 b0 p = R0ᴴ.mulVec v p := by
      let v0 : Qubit → ℂ := fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * U0.mulVec (uY t0) c2 * wB d2
      let v1 : Qubit → ℂ := fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * U0.mulVec (uY (1 - t0)) c2 * wB d2
      -- At least one of `v0, v1` is nonzero because `{U0 uY t0, U0 uY(1-t0)}` spans `uY(1-s)` and `Ω_{1-s, 1-s} *ᵥ wB ≠ 0`!
      have hv01_ne : v0 ≠ 0 ∨ v1 ≠ 0 := by
        by_contra h; push_neg at h
        let α0 : ℂ := ∑ c, star (U0.mulVec (uY t0) c) * uY (1 - s) c
        let α1 : ℂ := ∑ c, star (U0.mulVec (uY (1 - t0)) c) * uY (1 - s) c
        have hSpan : ∀ c2 : Qubit, uY (1 - s) c2 = α0 * U0.mulVec (uY t0) c2 + α1 * U0.mulVec (uY (1 - t0)) c2 := by
          intro c2
          have hONB : ∀ i j : Qubit, U0.mulVec (uY t0) i * star (U0.mulVec (uY t0) j) +
              U0.mulVec (uY (1 - t0)) i * star (U0.mulVec (uY (1 - t0)) j) = if i = j then 1 else 0 := by
            intro i j
            have hComp : ∑ a1 : Qubit, ∑ a2 : Qubit, U0 i a1 * (uY t0 a1 * star (uY t0 a2) + uY (1 - t0) a1 * star (uY (1 - t0) a2)) * star (U0 j a2) =
                if i = j then 1 else 0 := by
              have hId : ∀ a1 a2 : Qubit, uY t0 a1 * star (uY t0 a2) + uY (1 - t0) a1 * star (uY (1 - t0) a2) = if a1 = a2 then 1 else 0 :=
                fun a1 a2 => by simpa [mul_comm] using uY_complete t0 a1 a2
              simp_rw [hId]
              have hURij := congrFun (congrFun hU0R i) j
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two] using hURij
            rw [← hComp]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
          calc uY (1 - s) c2 = ∑ j : Qubit, (if c2 = j then (1 : ℂ) else 0) * uY (1 - s) j := by simp
            _ = ∑ j : Qubit, (U0.mulVec (uY t0) c2 * star (U0.mulVec (uY t0) j) +
                  U0.mulVec (uY (1 - t0)) c2 * star (U0.mulVec (uY (1 - t0)) j)) * uY (1 - s) j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hONB c2 j]
            _ = _ := by simp only [α0, α1, Fin.sum_univ_two]; ring
        have hOmZ : (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec wB = 0 := by
          ext d1
          have h0 : α0 * v0 d1 + α1 * v1 d1 = 0 := by rw [h.1, h.2]; simp
          have hEq : (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec wB d1 = α0 * v0 d1 + α1 * v1 d1 := by
            let u0 : Qubit → ℂ := U0.mulVec (uY t0)
            let u1 : Qubit → ℂ := U0.mulVec (uY (1 - t0))
            change ∑ d2 : Qubit, (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s) c2) * wB d2 =
                α0 * (∑ d2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * u0 c2 * wB d2) +
                α1 * (∑ d2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * u1 c2 * wB d2)
            calc ∑ d2 : Qubit, (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s) c2) * wB d2
                = ∑ d2 : Qubit, (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) *
                    (α0 * u0 c2 + α1 * u1 c2)) * wB d2 := by
                    refine Finset.sum_congr rfl fun d2 _ => congrArg (· * wB d2) <|
                      Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by rw [← hSpan c2]
              _ = _ := by
                    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun d2 _ => Finset.sum_congr rfl fun c1 _ =>
                      Finset.sum_congr rfl fun c2 _ => by ring
          rw [hEq, h0]; rfl
        have hwBne : wB ≠ 0 := fun h0 => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h0 d)
        exact typeII_M01_det_ne_zero data (1 - s) (1 - s) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wB, hwBne, hOmZ⟩)
      have hWlo0_q : ∀ c d x y, W' ((c, d), lo0) ((x, y), q) = (ηq0 * φq) * U0.mulVec (uY t0) c * wB d * star (ψq0 (x, y)) := by
        intro c d x y; change (localLiftA g * W) ((c, d), lo0) ((x, y), q) = _
        rw [localLiftA_mul_row_mono hgUnitR W hU0R hG_l0]; simp_rw [hWl0q]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hWlo0_qA : ∀ c d x y, W' ((c, d), lo0) ((x, y), qA) = (ηAq0 * φqp) * U0.mulVec (uY (1 - t0)) c * wB d * star (ψq0 (x, y)) := by
        intro c d x y; change (localLiftA g * W) ((c, d), lo0) ((x, y), qA) = _
        rw [localLiftA_mul_row_mono hgUnitR W hU0R hG_l0]; simp_rw [hWl0A]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rcases hv01_ne with hv0 | hv1
      · obtain ⟨C, hC⟩ := hAdj_k0_extract lo0 (ηq0 * φq) (U0.mulVec (uY t0)) ψq0 hlo0_k0 hψq0 hWlo0_q
        have hCne : C ≠ 0 := by
          intro hC0
          have hRZ : R0ᴴ.mulVec v0 = 0 := by
            ext p; have hp := hC p; rw [hC0, zero_mul, add_zero] at hp
            have hA_ne : star (z01 * φq) * (ηq0 * φq) ≠ 0 :=
              mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq)))
                (mul_ne_zero (norm_one_ne_zero hηq0) (norm_one_ne_zero hφq))
            exact (mul_eq_zero.mp hp).resolve_left hA_ne
          have hv0z : v0 = 0 := by
            calc v0 = (R0 * R0ᴴ).mulVec v0 := by rw [hR0, Matrix.one_mulVec]
              _ = R0.mulVec (R0ᴴ.mulVec v0) := by rw [Matrix.mulVec_mulVec]
              _ = 0 := by rw [hRZ, Matrix.mulVec_zero]
          exact hv0 hv0z
        refine ⟨fun d => (-(star (z01 * φq) * (ηq0 * φq)) / C) * v0 d, fun p => ?_⟩
        have hp := hC p
        have h1 : R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (ηq0 * φq)) / C) * v0 d) p =
            (-(star (z01 * φq) * (ηq0 * φq)) / C) * R0ᴴ.mulVec v0 p := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1]; field_simp [hCne]; linear_combination hp
      · -- Use `adj_mat(k1, lo0) *ᵥ ψq0 = 0`!
        have hAdj1 := adj_mat_ann_eq data hW'mem hlo0_k1.symm
        have hVec1 := congrArg (fun M : CMatrix Path Path => M.mulVec ψq0) hAdj1
        dsimp only at hVec1; rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at hVec1
        have hSplit1 : (∑ c' : Bus, ((mediatorBlock W' k1 c')ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 c').mulVec ψq0) =
            ((mediatorBlock W' k1 qA)ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 qA).mulVec ψq0 +
            ((mediatorBlock W' k1 (c1 0))ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 (c1 0)).mulVec ψq0 +
            ((mediatorBlock W' k1 (c1 1))ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 (c1 1)).mulVec ψq0 := by
          have hc1_neqA : ∀ j, c1 j ≠ qA := fun j hEq => by
            have hUBj : ∃ d, UB1 d j ≠ 0 := unit_vec_ne_zero (by
              have h := congrFun (congrFun hUB1L j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h)
            have hψne : ∃ p, ψr0 p ≠ 0 := by by_contra h0; push_neg at h0; simp [h0] at hψr0
            obtain ⟨d, hd⟩ := hUBj; obtain ⟨⟨x, y⟩, hxy⟩ := hψne
            have hS0 : ∑ c, star (uY s c) * W' ((c, d), k1) ((x, y), c1 j) = 0 := by
              rw [hEq]; simp_rw [hWk1_qA]
              calc _ = (∑ c, star (uY s c) * uY (1 - s) c) * (z11 * φqp * (V0 * R0) d (x, y)) := by simp only [Fin.sum_univ_two]; ring
                _ = 0 := by rw [huY_orth_s0, zero_mul]
            have hS1 : ∑ c, star (uY s c) * W' ((c, d), k1) ((x, y), c1 j) = ζ1 j * UB1 d j * star (ψr0 (x, y)) := by
              simp_rw [show ∀ c, W' ((c, d), k1) ((x, y), c1 j) = ζ1 j * uY s c * UB1 d j * star (ψr0 (x, y)) from
                fun c => hWk1_c1 j x y c d]
              calc _ = (∑ c, star (uY s c) * uY s c) * (ζ1 j * UB1 d j * star (ψr0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
                _ = _ := by rw [huY_self s, one_mul]
            rw [hS1] at hS0
            exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ1 j)) hd) (star_ne_zero.mpr hxy) hS0
          have h1 := Finset.add_sum_erase Finset.univ
            (fun c' => ((mediatorBlock W' k1 c')ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 c').mulVec ψq0) (Finset.mem_univ qA)
          have h2 := Finset.add_sum_erase (Finset.univ.erase qA)
            (fun c' => ((mediatorBlock W' k1 c')ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 c').mulVec ψq0)
            (Finset.mem_erase.mpr ⟨hc1_neqA 0, Finset.mem_univ (c1 0)⟩)
          have h3 := Finset.add_sum_erase ((Finset.univ.erase qA).erase (c1 0))
            (fun c' => ((mediatorBlock W' k1 c')ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 c').mulVec ψq0)
            (Finset.mem_erase.mpr ⟨hc1_ne.symm, Finset.mem_erase.mpr ⟨hc1_neqA 1, Finset.mem_univ (c1 1)⟩⟩)
          have hRest : ∑ c' ∈ (((Finset.univ.erase qA).erase (c1 0)).erase (c1 1)),
              ((mediatorBlock W' k1 c')ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 c').mulVec ψq0 = 0 := by
            apply Finset.sum_eq_zero; intro c' hc'
            have h3' := Finset.mem_erase.mp hc'
            have h2' := Finset.mem_erase.mp h3'.2
            have h1' := Finset.mem_erase.mp h2'.2
            rw [hK1_only c' h1'.1 h2'.1 h3'.1]; simp
          rw [← h1, ← h2, ← h3, hRest, add_zero, ← add_assoc]
        rw [hSplit1] at hVec1
        -- Both `c1 0` and `c1 1` have bra `ψr0 = γψ • ψ a0 b0`, while `qA` has `(V0 * R0)ᴴ *ᵥ v1 = R0ᴴ *ᵥ (V0ᴴ *ᵥ v1)`!
        let Fj : Qubit → Path → ℂ := fun j q1 => ζ1 j * uY s q1.1 * UB1 q1.2 j * star γψ
        let C1 : ℂ := ∑ j : Qubit, ∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path,
          star (Fj j q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' lo0 (c1 j) q2 p2 * ψq0 p2
        have hEq1 : ∀ p : Path,
            (star (z11 * φqp) * (ηAq0 * φqp)) * R0ᴴ.mulVec (V0ᴴ.mulVec v1) p + C1 * ψ a0 b0 p = 0 := by
          have hA : mediatorBlock W' k1 qA = Matrix.of fun (q1 p' : Path) => uY (1 - s) q1.1 * (z11 * φqp) * (V0 * R0) q1.2 p' := by
            ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k1) ((x, y), qA) = _; rw [hWk1_qA]; simp only [Matrix.of_apply]; ring
          have hB : mediatorBlock W' lo0 qA = Matrix.of fun (q1 p' : Path) => (ηAq0 * φqp) * U0.mulVec (uY (1 - t0)) q1.1 * wB q1.2 * star (ψq0 p') := by
            ext ⟨c, d⟩ ⟨x, y⟩; exact hWlo0_qA c d x y
          intro ⟨x1, y1⟩
          have hAt := congrFun hVec1 (x1, y1)
          simp only [Pi.add_apply, Pi.zero_apply] at hAt
          have hQA : ((mediatorBlock W' k1 qA)ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 qA).mulVec ψq0 (x1, y1) =
              (star (z11 * φqp) * (ηAq0 * φqp)) * R0ᴴ.mulVec (V0ᴴ.mulVec v1) (x1, y1) := by
            rw [hA, hB, adj_hmb_mulVec_pull (uY (1 - s)) (z11 * φqp) (V0 * R0) (ηAq0 * φqp) (U0.mulVec (uY (1 - t0))) wB ψq0 ctx.ω.matrix hψq0]
            rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
          have hCJ : ∀ j : Qubit, ((mediatorBlock W' k1 (c1 j))ᴴ * ctx.ω.matrix * mediatorBlock W' lo0 (c1 j)).mulVec ψq0 (x1, y1) =
              (∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path,
                star (Fj j q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' lo0 (c1 j) q2 p2 * ψq0 p2) * ψ a0 b0 (x1, y1) := by
            intro j
            have hB : mediatorBlock W' k1 (c1 j) = Matrix.of (fun q p => Fj j q * star (ψ a0 b0 p)) := by
              ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), c1 j) = _
              rw [hWk1_c1 j x y c d, hψr0_eq (x, y), star_mul']; simp only [Fj, Matrix.of_apply]; ring
            rw [hB]; exact adj_rank1_mulVec_pull (Fj j) (ψ a0 b0) ctx.ω.matrix (mediatorBlock W' lo0 (c1 j)) ψq0 (x1, y1)
          rw [hQA, hCJ 0, hCJ 1] at hAt
          simp only [C1, Fin.sum_univ_two]; linear_combination hAt
        have hC1ne : C1 ≠ 0 := by
          intro h0
          have hRZ : R0ᴴ.mulVec (V0ᴴ.mulVec v1) = 0 := by
            ext p; have hp := hEq1 p; rw [h0, zero_mul, add_zero] at hp
            have hAne : star (z11 * φqp) * (ηAq0 * φqp) ≠ 0 :=
              mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hz11) (norm_one_ne_zero hφqp)))
                (mul_ne_zero (norm_one_ne_zero hηAq0) (norm_one_ne_zero hφqp))
            exact (mul_eq_zero.mp hp).resolve_left hAne
          have hv1z : v1 = 0 := by
            calc v1 = (V0 * V0ᴴ).mulVec v1 := by rw [hV0R, Matrix.one_mulVec]
              _ = V0.mulVec ((R0 * R0ᴴ).mulVec (V0ᴴ.mulVec v1)) := by rw [hR0, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
              _ = V0.mulVec (R0.mulVec (R0ᴴ.mulVec (V0ᴴ.mulVec v1))) := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [hRZ, Matrix.mulVec_zero, Matrix.mulVec_zero]
          exact hv1 hv1z
        refine ⟨fun d => (-(star (z11 * φqp) * (ηAq0 * φqp)) / C1) * V0ᴴ.mulVec v1 d, fun p => ?_⟩
        have hp := hEq1 p
        have h1 : R0ᴴ.mulVec (fun d => (-(star (z11 * φqp) * (ηAq0 * φqp)) / C1) * V0ᴴ.mulVec v1 d) p =
            (-(star (z11 * φqp) * (ηAq0 * φqp)) / C1) * R0ᴴ.mulVec (V0ᴴ.mulVec v1) p := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1]; field_simp [hC1ne]; linear_combination hp
    obtain ⟨v_rs, hv_rs⟩ := hPsi_in_rowSpace
    have hK0_norm : ‖∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2‖ =
        (2 * Real.sqrt 2)⁻¹ := hRowSpace_norm v_rs hv_rs
    -- Step 2b.3: `fwd_{W'}(q, m) = 0` contracted with `wB, vB` gives `α_k0 |uY(1-s)⟩⟨uY s| + (α_0 + α_1) |U0 uY t0⟩⟨U0 uY t0| = 0`!
    -- Taking trace gives `α_0 + α_1 = 0`, contradicting `α_k0 ≠ 0`!
    have hFwdQM := (ctx.hAnn W' hW'mem (matUnit q m) (data.hB1 q m hmq.symm)).1
    rw [partialTraceRight_mul_matUnit] at hFwdQM
    have hSum3 : ∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ =
        mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
        mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 m)ᴴ +
        mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 m)ᴴ := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ) (Finset.mem_univ k0)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k0)
        (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ)
        (Finset.mem_erase.mpr ⟨hlo0_k0, Finset.mem_univ lo0⟩)
      have h3 := Finset.add_sum_erase ((Finset.univ.erase k0).erase lo0)
        (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ)
        (Finset.mem_erase.mpr ⟨hlo01.symm, Finset.mem_erase.mpr ⟨hlo1_k0, Finset.mem_univ lo1⟩⟩)
      have hRest : ∑ row ∈ (((Finset.univ.erase k0).erase lo0).erase lo1),
          mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ = 0 := by
        apply Finset.sum_eq_zero; intro row hrow
        have hne1 := (Finset.mem_erase.mp hrow).1
        have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
        have hnek := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).2).1
        by_cases hk1' : row = k1; · subst hk1'; rw [hWk1_q]; simp
        have hZ : mediatorBlock W' row q = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0; rw [localLiftA_mul_apply]
          apply Finset.sum_eq_zero; intro r1 _
          by_cases hr1 : r1 = k0_h; · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hG' a' c row, if_neg hnek, if_neg hk1', mul_zero, zero_mul]
          by_cases hr2 : r1 = l0_h; · subst hr2; apply Finset.sum_eq_zero; intro a' _; rw [hG_l0 a' c row, if_neg hne0, zero_mul]
          by_cases hr3 : r1 = l1_h; · subst hr3; apply Finset.sum_eq_zero; intro a' _; rw [hG_l1 a' c row, if_neg hne1, zero_mul]
          apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hSuppQ r1 hr1 hr2 hr3).1 (a', d)) (x, y)
          change W ((a', d), r1) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
        rw [hZ]; simp
      rw [← h1, ← h2, ← h3, hRest, add_zero, add_assoc]
    rw [hSum3] at hFwdQM
    -- Each `lo_i` term contracted with `wB, vB` is a scalar multiple of `|U0 uY t0⟩⟨U0 uY t0|`!
    have hLoTerm : ∀ (li lo : Bus) (Ui : CMatrix Qubit Qubit) (ηi : ℂ) (ψi : Path → ℂ),
        Ui * Uiᴴ = 1 → (∀ a c m', g (c, m') (a, li) = if m' = lo then Ui c a else 0) →
        (∀ x y c d, W ((c, d), li) ((x, y), q) = ηi * (φq * uY t0 c) * wB d * star (ψi (x, y))) →
        Matrix.vecMulVec (Ui.mulVec (uY t0)) (star (Ui.mulVec (uY t0))) =
          Matrix.vecMulVec (U0.mulVec (uY t0)) (star (U0.mulVec (uY t0))) →
        ∃ c_i : ℂ, ∀ a1 a2 : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
            (mediatorBlock W' lo q * ctx.ω.matrix * (mediatorBlock W' lo m)ᴴ) (a1, d1) (a2, d2) * vB d2 =
          c_i * (U0.mulVec (uY t0) a1 * star (U0.mulVec (uY t0) a2)) := by
      intro li lo Ui ηi ψi hUiR hGi hWliq hProjEq
      by_cases hIn : ∃ a b, li = r a b
      · obtain ⟨a, b, rfl⟩ := hIn
        let ov : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψi x1) * ctx.ω.matrix x1 x2 * ψ a b x2
        refine ⟨ov * (ηi * star (η a b)) * (φq * star φm), fun a1 a2 => ?_⟩
        have hWloq : ∀ c d x y, W' ((c, d), lo) ((x, y), q) = (ηi * φq) * Ui.mulVec (uY t0) c * wB d * star (ψi (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), lo) ((x, y), q) = _
          rw [localLiftA_mul_row_mono hgUnitR W hUiR hGi]; simp_rw [hWliq]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hWlom : ∀ c d x y, W' ((c, d), lo) ((x, y), m) = (η a b * φm) * Ui.mulVec (uY t0) c * vB d * star (ψ a b (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), lo) ((x, y), m) = _
          rw [localLiftA_mul_row_mono hgUnitR W hUiR hGi]; simp_rw [hWm a b]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hT : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
            (mediatorBlock W' lo q * ctx.ω.matrix * (mediatorBlock W' lo m)ᴴ) (a1, d1) (a2, d2) * vB d2 =
            ov * (ηi * star (η a b)) * (φq * star φm) * (Ui.mulVec (uY t0) a1 * star (Ui.mulVec (uY t0) a2)) := by
          rw [quad_block_contract_B]
          have h1 : ∀ p1 : Path, ∑ d1 : Qubit, star (wB d1) * mediatorBlock W' lo q (a1, d1) p1 =
              (ηi * φq) * Ui.mulVec (uY t0) a1 * star (ψi p1) := fun ⟨x1, y1⟩ => by
            simp only [mediatorBlock]; simp_rw [hWloq]
            calc _ = (ηi * φq) * Ui.mulVec (uY t0) a1 * (∑ d1, star (wB d1) * wB d1) * star (ψi (x1, y1)) := by
                  simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [hwB, mul_one]
          have h2 : ∀ p2 : Path, ∑ d2 : Qubit, star (mediatorBlock W' lo m (a2, d2) p2) * vB d2 =
              star (η a b * φm) * star (Ui.mulVec (uY t0) a2) * ψ a b p2 := fun ⟨x2, y2⟩ => by
            simp only [mediatorBlock]; simp_rw [hWlom]
            calc _ = star (η a b * φm) * star (Ui.mulVec (uY t0) a2) * (∑ d2, star (vB d2) * vB d2) * ψ a b (x2, y2) := by
                  simp only [Fin.sum_univ_two, star_mul', star_star]; ring
              _ = _ := by rw [hvB, mul_one]
          simp_rw [h1, h2]
          dsimp only [ov]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by simp only [star_mul']; ring
        have hPeq := congrFun (congrFun hProjEq a1) a2
        simp only [Matrix.vecMulVec_apply, Pi.star_apply] at hPeq
        rw [hT, hPeq]
      · push_neg at hIn
        have hZm : mediatorBlock W' lo m = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), lo) ((x, y), m) = 0
          rw [localLiftA_mul_row_mono hgUnitR W hUiR hGi]
          apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hSupp li hIn) (a', d)) (x, y)
          change W ((a', d), li) ((x, y), m) = 0 at hz; rw [hz, mul_zero]
        exact ⟨0, fun a1 a2 => by rw [hZm]; simp⟩
    obtain ⟨c0_lo, hc0_lo⟩ := hLoTerm l0_h lo0 U0 ηq0 ψq0 hU0R hG_l0 hWl0q rfl
    obtain ⟨c1_lo, hc1_lo⟩ := hLoTerm l1_h lo1 U1 ηq1 ψq1 hU1R hG_l1 hWl1q hU01_proj
    -- On `k0`, `(wB, vB)` contraction is `α_k0 * uY(1-s) a1 * star (uY s a2)` with `‖α_k0‖ = (2√2)⁻¹`!
    let α_k0 : ℂ := z01 * φq * star (z00 * η a0 b0 * φm) *
      (∑ p1 : Path, ∑ p2 : Path, star (R0ᴴ.mulVec wB p1) * ctx.ω.matrix p1 p2 * ψ a0 b0 p2)
    have hK0_ab : ∀ a1 a2 : Qubit,
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
          (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (a1, d1) (a2, d2) * vB d2 =
        α_k0 * (uY (1 - s) a1 * star (uY s a2)) := by
      intro a1 a2
      rw [quad_block_contract_B]
      have h1 : ∀ p1 : Path, ∑ d1 : Qubit, star (wB d1) * mediatorBlock W' k0 q (a1, d1) p1 =
          z01 * φq * uY (1 - s) a1 * star (R0ᴴ.mulVec wB p1) := fun ⟨x1, y1⟩ => by
        simp only [mediatorBlock]; simp_rw [hWk0_q]
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have h2 : ∀ p2 : Path, ∑ d2 : Qubit, star (mediatorBlock W' k0 m (a2, d2) p2) * vB d2 =
          star (z00 * η a0 b0 * φm) * star (uY s a2) * ψ a0 b0 p2 := fun ⟨x2, y2⟩ => by
        simp only [mediatorBlock]; simp_rw [hWk0_m]
        calc _ = star (z00 * η a0 b0 * φm) * star (uY s a2) * (∑ d2, star (vB d2) * vB d2) * ψ a0 b0 (x2, y2) := by
              simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          _ = _ := by rw [hvB, mul_one]
      simp_rw [h1, h2]; simp only [α_k0, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
    have hMatSum : ∀ a1 a2 : Qubit,
        α_k0 * (uY (1 - s) a1 * star (uY s a2)) + (c0_lo + c1_lo) * (U0.mulVec (uY t0) a1 * star (U0.mulVec (uY t0) a2)) = 0 := by
      intro a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
          (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
           mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 m)ᴴ +
           mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 m)ᴴ) (a1, d1) (a2, d2) * vB d2 = 0 := by
        rw [hFwdQM]; simp
      have hSplit : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) *
          (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
           mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 m)ᴴ +
           mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 m)ᴴ) (a1, d1) (a2, d2) * vB d2 =
          (∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (a1, d1) (a2, d2) * vB d2) +
          (∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (mediatorBlock W' lo0 q * ctx.ω.matrix * (mediatorBlock W' lo0 m)ᴴ) (a1, d1) (a2, d2) * vB d2) +
          (∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (mediatorBlock W' lo1 q * ctx.ω.matrix * (mediatorBlock W' lo1 m)ᴴ) (a1, d1) (a2, d2) * vB d2) := by
        simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSplit, hK0_ab, hc0_lo, hc1_lo] at hCon; linear_combination hCon
    -- Take trace (`∑ a, hMatSum a a`): `0 + (c0_lo + c1_lo) * 1 = 0`!
    have hc_zero : c0_lo + c1_lo = 0 := by
      have hTr : ∑ a : Qubit, (α_k0 * (uY (1 - s) a * star (uY s a)) +
          (c0_lo + c1_lo) * (U0.mulVec (uY t0) a * star (U0.mulVec (uY t0) a))) = 0 :=
        Finset.sum_eq_zero fun a _ => hMatSum a a
      have h1 : ∑ a : Qubit, uY (1 - s) a * star (uY s a) = 0 := by
        simpa [mul_comm] using huY_orth_s0
      have h2 : ∑ a : Qubit, U0.mulVec (uY t0) a * star (U0.mulVec (uY t0) a) = 1 := by
        simpa [mul_comm] using unit_mulVec_unit hU0L (huY_self t0)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at hTr
      linear_combination hTr
    -- Plug `c0_lo + c1_lo = 0` back into `hMatSum` and contract with `star (uY (1-s)), uY s`: `α_k0 = 0`!
    have hα_zero : α_k0 = 0 := by
      have hS : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - s) a1) * (α_k0 * (uY (1 - s) a1 * star (uY s a2))) * uY s a2 = 0 :=
        Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by
          have h := hMatSum a1 a2; rw [hc_zero, zero_mul, add_zero] at h; rw [h]; ring
      have hEval : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - s) a1) * (α_k0 * (uY (1 - s) a1 * star (uY s a2))) * uY s a2 = α_k0 := by
        calc _ = α_k0 * (∑ a1, star (uY (1 - s) a1) * uY (1 - s) a1) * (∑ a2, star (uY s a2) * uY s a2) := by
              simp only [Fin.sum_univ_two]; ring
          _ = α_k0 := by rw [huY_self (1 - s), huY_self s]; ring
      rw [hEval] at hS; exact hS
    have hα_norm : ‖α_k0‖ = (2 * Real.sqrt 2)⁻¹ := by
      simp only [α_k0, norm_mul, norm_star, hz01, hφq, hz00, hη a0 b0, hφm, hK0_norm]; ring
    rw [hα_zero, norm_zero] at hα_norm
    have hPos : (0 : ℝ) < (2 * Real.sqrt 2)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    linarith
  · -- **CASE 2a (l0 MonoA, l1 PairA):**
    obtain ⟨lo0, U0, hU0L, hU0R, hG_l0⟩ := hM0
    exact hKillMixed l0_h l1_h ηq0 ηAq0 ψq0 lo0 U0 hl01 hk0l0.symm hk0l1.symm hr0_l1.symm
      hηq0 hηAq0 hψq0 hPq0 hSuppQ hWl0q hWl0A hU0L hU0R hG_l0 hM1
  · -- **CASE 2a' (l1 MonoA, l0 PairA):**
    obtain ⟨lo1, U1, hU1L, hU1R, hG_l1⟩ := hM1
    exact hKillMixed l1_h l0_h ηq1 ηAq1 ψq1 lo1 U1 hl01.symm hk0l1.symm hk0l0.symm hr0_l0.symm
      hηq1 hηAq1 hψq1 hPq1 (fun row h1 h2 h3 => hSuppQ row h1 h3 h2) hWl1q hWl1A hU1L hU1R hG_l1 hM0
  · -- **BOTH `l0_h` AND `l1_h` are `PairA`!**
    obtain ⟨r0', kl0, kl0', s0, w00, w10, w01, w11, hr0'_ne, hkl0_ne, hw00, hw10, hw01, hw11, _, hGl0, hGl0', hRgl0, hRgl0'⟩ :=
      ab4_disj_pairA_norm data hg hM0 t0
    have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
    have hr0'_k0 : r0' ≠ k0_h := by
      intro hEq; rcases hEq.symm with rfl
      have h1 : g (0, kl0) (0, k0_h) ≠ 0 := by
        rw [hGl0' 0 0 kl0, if_pos rfl]
        exact mul_ne_zero (huYne0 (1 - s0)) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (huYne0 t0)))
      have hk_in : kl0 = k0 ∨ kl0 = k1 := by
        by_contra h; push_neg at h; exact h1 (by rw [hG' 0 0 kl0, if_neg h.1, if_neg h.2, mul_zero])
      have h2 : g (0, kl0) (0, l0_h) ≠ 0 := by
        rw [hGl0 0 0 kl0, if_pos rfl]
        exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
      rcases hk_in with rfl | rfl
      · rcases hR0g 0 0 l0_h h2 with hL | hL
        · exact hr0_l0 hL.symm
        · exact hk0l0 hL.symm
      · rcases hR1g 0 0 l0_h h2 with hL | hL
        · exact hr0_l0 hL.symm
        · exact hk0l0 hL.symm
    have hkl0_neq : kl0 ≠ k0 ∧ kl0 ≠ k1 ∧ kl0' ≠ k0 ∧ kl0' ≠ k1 := by
      have hAux : ∀ kx : Bus, (∀ a c i', g (c, kx) (a, i') ≠ 0 → i' = l0_h ∨ i' = r0') → kx ≠ k0 ∧ kx ≠ k1 := by
        intro kx hRkx
        refine ⟨fun hEq => ?_, fun hEq => ?_⟩
        · subst hEq
          have h1 : g (0, kx) (0, k0_h) ≠ 0 := by
            rw [hG' 0 0 kx, if_pos rfl]
            exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne0 t0)))
          rcases hRkx 0 0 k0_h h1 with hL | hL
          · exact hk0l0 hL
          · exact hr0'_k0 hL.symm
        · subst hEq
          have h1 : g (0, kx) (0, k0_h) ≠ 0 := by
            rw [hG' 0 0 kx, if_neg hk01.symm, if_pos rfl]
            exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (huYne0 (1 - t0))))
          rcases hRkx 0 0 k0_h h1 with hL | hL
          · exact hk0l0 hL
          · exact hr0'_k0 hL.symm
      exact ⟨(hAux kl0 hRgl0).1, (hAux kl0 hRgl0).2, (hAux kl0' hRgl0').1, (hAux kl0' hRgl0').2⟩
    obtain ⟨hKl0, hKl0'⟩ := localLiftA_mul_row_pair g W hkl0_ne hr0'_ne hGl0 hGl0' hRgl0 hRgl0'
    -- Split: Case 2c (`r0' = l1_h`, Shared PairA `{l0_h, l1_h}`) vs Case 2d (`r0' ≠ l1_h`, Both Disjoint PairA)!
    by_cases hShared : r0' = l1_h
    · -- **CASE 2c: `r0' = l1_h` (Shared PairA `{l0_h, l1_h} → {kl0, kl0'}`)**!
      rcases hShared.symm with rfl
      -- `q` lands ONLY on `k0` and `kl0` (since `W'_{k1, q} = 0` and `W'_{kl0', q} = 0`)!
      have hWkl0'_q : mediatorBlock W' kl0' q = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kl0') ((x, y), q) = 0; rw [hKl0']
        simp_rw [hWl0q, hWl1q]
        have h1 : ∑ a', star (uY (1 - t0) a') * (ηq0 * (φq * uY t0 a') * wB d * star (ψq0 (x, y))) = 0 := by
          calc _ = (∑ a', star (uY (1 - t0) a') * uY t0 a') * (ηq0 * φq * wB d * star (ψq0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_orth_t1, zero_mul]
        have h2 : ∑ a', star (uY (1 - t0) a') * (ηq1 * (φq * uY t0 a') * wB d * star (ψq1 (x, y))) = 0 := by
          calc _ = (∑ a', star (uY (1 - t0) a') * uY t0 a') * (ηq1 * φq * wB d * star (ψq1 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_orth_t1, zero_mul]
        rw [h1, h2]; ring
      have hWkl0_q : ∀ c d x y, W' ((c, d), kl0) ((x, y), q) =
          w00 * ηq0 * φq * uY s0 c * wB d * star (ψq0 (x, y)) +
          w01 * ηq1 * φq * uY (1 - s0) c * wB d * star (ψq1 (x, y)) := by
        intro c d x y; change (localLiftA g * W) ((c, d), kl0) ((x, y), q) = _; rw [hKl0]
        simp_rw [hWl0q, hWl1q]
        calc uY s0 c * w00 * (∑ a', star (uY t0 a') * (ηq0 * (φq * uY t0 a') * wB d * star (ψq0 (x, y)))) +
              uY (1 - s0) c * w01 * (∑ a', star (uY t0 a') * (ηq1 * (φq * uY t0 a') * wB d * star (ψq1 (x, y))))
            = uY s0 c * w00 * ((∑ a', star (uY t0 a') * uY t0 a') * (ηq0 * φq * wB d * star (ψq0 (x, y)))) +
              uY (1 - s0) c * w01 * ((∑ a', star (uY t0 a') * uY t0 a') * (ηq1 * φq * wB d * star (ψq1 (x, y)))) := by
                simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [huY_self t0, one_mul, one_mul]; ring
      -- Step 2c.1: Apply `adj_mat(k0, kl0) *ᵥ ψq0 = 0` (using `ψq0 ⊥ ψq1`!) to get `ψ a0 b0 ∈ row_space(R0)`!
      have hPsi_rs : ∃ v : Qubit → ℂ, ∀ p, ψ a0 b0 p = R0ᴴ.mulVec v p := by
        have hAdj := adj_mat_ann_eq data hW'mem hkl0_neq.1.symm
        have hVec := congrArg (fun M : CMatrix Path Path => M.mulVec ψq0) hAdj
        dsimp only at hVec; rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at hVec
        have hSplit : (∑ c' : Bus, ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 c').mulVec ψq0) =
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 q).mulVec ψq0 +
            ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 m).mulVec ψq0 +
            ((mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 cB).mulVec ψq0 := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 c').mulVec ψq0) (Finset.mem_univ q)
          have h2 := Finset.add_sum_erase (Finset.univ.erase q)
            (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 c').mulVec ψq0)
            (Finset.mem_erase.mpr ⟨hmq, Finset.mem_univ m⟩)
          have h3 := Finset.add_sum_erase ((Finset.univ.erase q).erase m)
            (fun c' => ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 c').mulVec ψq0)
            (Finset.mem_erase.mpr ⟨hcBm, Finset.mem_erase.mpr ⟨hcBq, Finset.mem_univ cB⟩⟩)
          have hRest : ∑ c' ∈ (((Finset.univ.erase q).erase m).erase cB),
              ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 c').mulVec ψq0 = 0 := by
            apply Finset.sum_eq_zero; intro c' hc'
            have h3' := Finset.mem_erase.mp hc'; have h2' := Finset.mem_erase.mp h3'.2; have h1' := Finset.mem_erase.mp h2'.2
            rw [hK0_three c' h1'.1 h2'.1 h3'.1]; simp
          rw [← h1, ← h2, ← h3, hRest, add_zero, ← add_assoc]
        rw [hSplit] at hVec
        let v_s : Qubit → ℂ := (omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB
        let Fm : Path → ℂ := fun q1 => z00 * η a0 b0 * φm * uY s q1.1 * vB q1.2
        let FcB : Path → ℂ := fun q1 => z00 * ηcB * φm * uY s q1.1 * vBperp q1.2
        let Cm : ℂ := ∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (Fm q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' kl0 m q2 p2 * ψq0 p2
        let CcB : ℂ := ∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (FcB q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' kl0 cB q2 p2 * ψq0 p2
        have hMblock : mediatorBlock W' k0 m = Matrix.of (fun q p => Fm q * star (ψ a0 b0 p)) := by
          ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_m c d x y
        have hCBblock : mediatorBlock W' k0 cB = Matrix.of (fun q p => FcB q * star (ψ a0 b0 p)) := by
          ext ⟨c, d⟩ ⟨x, y⟩; exact hWk0_cB c d x y
        have hEqP : ∀ p : Path, (star (z01 * φq) * (w00 * ηq0 * φq)) * R0ᴴ.mulVec v_s p + (Cm + CcB) * ψ a0 b0 p = 0 := by
          intro ⟨x1, y1⟩
          have hAt := congrFun hVec (x1, y1); simp only [Pi.add_apply, Pi.zero_apply] at hAt
          have hQ : ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 q).mulVec ψq0 (x1, y1) =
              (star (z01 * φq) * (w00 * ηq0 * φq)) * R0ᴴ.mulVec v_s (x1, y1) := by
            have hMid : ∀ q2 : Path, (mediatorBlock W' kl0 q).mulVec ψq0 q2 =
                w00 * ηq0 * φq * uY s0 q2.1 * wB q2.2 := fun ⟨c2, d2⟩ => by
              simp only [Matrix.mulVec, dotProduct, mediatorBlock]
              have hStep : ∀ p2 : Path, W' ((c2, d2), kl0) (p2, q) * ψq0 p2 =
                  (w00 * ηq0 * φq * uY s0 c2 * wB d2) * (star (ψq0 p2) * ψq0 p2) +
                  (w01 * ηq1 * φq * uY (1 - s0) c2 * wB d2) * (star (ψq1 p2) * ψq0 p2) := fun ⟨x2, y2⟩ => by
                rw [hWkl0_q]; ring
              have h10 : ∑ p2 : Path, star (ψq1 p2) * ψq0 p2 = 0 := by
                have hs := congrArg star hψq01; simpa [star_sum, star_mul', mul_comm] using hs
              simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψq0, h10]; ring
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            have hMid' : (mediatorBlock W' kl0 q).mulVec ψq0 = fun q2 => (w00 * ηq0 * φq) * uY s0 q2.1 * wB q2.2 :=
              funext hMid
            have hA : mediatorBlock W' k0 q = Matrix.of fun (q1 p' : Path) => uY (1 - s) q1.1 * (z01 * φq) * R0 q1.2 p' := by
              ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k0) ((x, y), q) = _; rw [hWk0_q]; simp only [Matrix.of_apply]; ring
            rw [hMid', hA, adj_hmb_mulVec_pull_vec]
            congr 1; congr 1; ext d1
            simp only [v_s, Matrix.mulVec, dotProduct, omegaBlockB, Matrix.of_apply, Finset.sum_mul]
          have hM : ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 m).mulVec ψq0 (x1, y1) = Cm * ψ a0 b0 (x1, y1) := by
            rw [hMblock]; exact adj_rank1_mulVec_pull Fm (ψ a0 b0) ctx.ω.matrix (mediatorBlock W' kl0 m) ψq0 (x1, y1)
          have hCB : ((mediatorBlock W' k0 cB)ᴴ * ctx.ω.matrix * mediatorBlock W' kl0 cB).mulVec ψq0 (x1, y1) = CcB * ψ a0 b0 (x1, y1) := by
            rw [hCBblock]; exact adj_rank1_mulVec_pull FcB (ψ a0 b0) ctx.ω.matrix (mediatorBlock W' kl0 cB) ψq0 (x1, y1)
          rw [hQ, hM, hCB] at hAt; linear_combination hAt
        have hCne : Cm + CcB ≠ 0 := by
          intro h0
          have hRZ : R0ᴴ.mulVec v_s = 0 := by
            ext p; have hp := hEqP p; rw [h0, zero_mul, add_zero] at hp
            have hAne : star (z01 * φq) * (w00 * ηq0 * φq) ≠ 0 :=
              mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq)))
                (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hw00) (norm_one_ne_zero hηq0)) (norm_one_ne_zero hφq))
            exact (mul_eq_zero.mp hp).resolve_left hAne
          have hvsz : v_s = 0 := by
            calc v_s = (R0 * R0ᴴ).mulVec v_s := by rw [hR0, Matrix.one_mulVec]
              _ = R0.mulVec (R0ᴴ.mulVec v_s) := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [hRZ, Matrix.mulVec_zero]
          have hwBne : wB ≠ 0 := fun h0' => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h0' d)
          exact typeII_M01_det_ne_zero data (1 - s) s0 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wB, hwBne, hvsz⟩)
        refine ⟨fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / (Cm + CcB)) * v_s d, fun p => ?_⟩
        have hp := hEqP p
        have h1 : R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / (Cm + CcB)) * v_s d) p =
            (-(star (z01 * φq) * (w00 * ηq0 * φq)) / (Cm + CcB)) * R0ᴴ.mulVec v_s p := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1]; field_simp [hCne]; linear_combination hp
      obtain ⟨v_rs, hv_rs⟩ := hPsi_rs
      have hK0_norm := hRowSpace_norm v_rs hv_rs
      -- Step 2c.2: `fwd_{W'}(q, m) = 0` contracted with `(uY(1-s), wB ; uY s, vB)`!
      -- On `k0`: exact norm `(2√2)⁻¹`. On `kl0`: AT MOST ONE of `l0_h, l1_h` is a row of `m` (by `hNoShared`!),
      -- so `‖kl0 term‖ ≤ 1/4 < (2√2)⁻¹`!
      have hFwdQM := (ctx.hAnn W' hW'mem (matUnit q m) (data.hB1 q m hmq.symm)).1
      rw [partialTraceRight_mul_matUnit] at hFwdQM
      have hSum2 : ∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ =
          mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
          mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ) (Finset.mem_univ k0)
        have h2 := Finset.add_sum_erase (Finset.univ.erase k0)
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ)
          (Finset.mem_erase.mpr ⟨hkl0_neq.1, Finset.mem_univ kl0⟩)
        have hRest : ∑ row ∈ (Finset.univ.erase k0).erase kl0,
            mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row m)ᴴ = 0 := by
          apply Finset.sum_eq_zero; intro row hrow
          have hnel := (Finset.mem_erase.mp hrow).1
          have hnek := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
          by_cases hk1' : row = k1; · subst hk1'; rw [hWk1_q]; simp
          by_cases hkl' : row = kl0'; · subst hkl'; rw [hWkl0'_q]; simp
          have hZ : mediatorBlock W' row q = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0; rw [localLiftA_mul_apply]
            apply Finset.sum_eq_zero; intro r1 _
            by_cases hr1 : r1 = k0_h; · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hG' a' c row, if_neg hnek, if_neg hk1', mul_zero, zero_mul]
            by_cases hr2 : r1 = l0_h; · subst hr2; apply Finset.sum_eq_zero; intro a' _; rw [hGl0 a' c row, if_neg hnel, if_neg hkl', mul_zero, zero_mul]
            by_cases hr3 : r1 = l1_h; · subst hr3; apply Finset.sum_eq_zero; intro a' _; rw [hGl0' a' c row, if_neg hnel, if_neg hkl', mul_zero, zero_mul]
            apply Finset.sum_eq_zero; intro a' _
            have hz := congrFun (congrFun (hSuppQ r1 hr1 hr2 hr3).1 (a', d)) (x, y)
            change W ((a', d), r1) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
          rw [hZ]; simp
        rw [← h1, ← h2, hRest, add_zero]
      rw [hSum2] at hFwdQM
      -- Bound `‖(uY(1-s), wB ; uY s, vB) contraction of kl0 term‖ ≤ 1/4`!
      have hKl0_le : ‖∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
          (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2‖ ≤ (4 : ℝ)⁻¹ := by
        -- By `hNoShared`, CANNOT have both `l0_h = r a1 b1` AND `l1_h = r a2 b2`!
        have hNotBoth : ¬ ((∃ a1 b1, l0_h = r a1 b1) ∧ (∃ a2 b2, l1_h = r a2 b2)) := by
          rintro ⟨⟨a1, b1, h1⟩, ⟨a2, b2, h2⟩⟩
          have hne : (a1, b1) ≠ (a2, b2) := fun h => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hl01 (h1.trans h2.symm)
          have hg1 : g (0, kl0) (0, r a1 b1) ≠ 0 := by
            rw [← h1, hGl0 0 0 kl0, if_pos rfl]
            exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
          have hg2 : g (0, kl0) (0, r a2 b2) ≠ 0 := by
            rw [← h2, hGl0' 0 0 kl0, if_pos rfl]
            exact mul_ne_zero (huYne0 (1 - s0)) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (huYne0 t0)))
          exact hNoShared a1 b1 a2 b2 hne kl0 0 0 0 0 hg1 hg2
        -- Cauchy-Schwarz for PSD `ω`: `‖⟨u | ω | v⟩‖ ≤ 1/4` whenever `⟨u|ω|u⟩ = 1/4` and `⟨v|ω|v⟩ = 1/4`!
        have hCS_quarter : ∀ (u v : Path → ℂ),
            (∑ p1, ∑ p2, star (u p1) * ctx.ω.matrix p1 p2 * u p2 = (4 : ℂ)⁻¹) →
            (∑ p1, ∑ p2, star (v p1) * ctx.ω.matrix p1 p2 * v p2 = (4 : ℂ)⁻¹) →
            ‖∑ p1, ∑ p2, star (u p1) * ctx.ω.matrix p1 p2 * v p2‖ ≤ (4 : ℝ)⁻¹ :=
          fun _ _ hu hv => omega_cauchy_schwarz_quarter hu hv
        -- Evaluate the contraction depending on which of `l0_h, l1_h` (if any) is `r a b`:
        have hM_kl0 : (∀ c d x y, W' ((c, d), kl0) ((x, y), m) = 0) ∨
            (∃ (a1 b1 : Qubit) (γm : ℂ) (sm : Qubit), ‖γm‖ = 1 ∧
              ∀ c d x y, W' ((c, d), kl0) ((x, y), m) = γm * uY sm c * vB d * star (ψ a1 b1 (x, y))) := by
          by_cases h0 : ∃ a1 b1, l0_h = r a1 b1
          · obtain ⟨a1, b1, h1⟩ := h0
            have hNo1 : ∀ a2 b2, l1_h ≠ r a2 b2 := fun a2 b2 h2 => hNotBoth ⟨⟨a1, b1, h1⟩, ⟨a2, b2, h2⟩⟩
            right; refine ⟨a1, b1, w00 * η a1 b1 * φm, s0, by simp [hw00, hη a1 b1, hφm], fun c d x y => ?_⟩
            change (localLiftA g * W) ((c, d), kl0) ((x, y), m) = _; rw [hKl0]
            have hz : ∀ a', W ((a', d), l1_h) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSupp l1_h hNo1) (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
            simp_rw [h1, hWm a1 b1]
            calc uY s0 c * w00 * ∑ a', star (uY t0 a') * (η a1 b1 * (φm * uY t0 a') * vB d * star (ψ a1 b1 (x, y)))
                = uY s0 c * w00 * ((∑ a', star (uY t0 a') * uY t0 a') * (η a1 b1 * φm * vB d * star (ψ a1 b1 (x, y)))) := by
                    simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [huY_self t0, one_mul]; ring
          · by_cases h1 : ∃ a2 b2, l1_h = r a2 b2
            · obtain ⟨a2, b2, h2⟩ := h1
              push_neg at h0
              right; refine ⟨a2, b2, w01 * η a2 b2 * φm, 1 - s0, by simp [hw01, hη a2 b2, hφm], fun c d x y => ?_⟩
              change (localLiftA g * W) ((c, d), kl0) ((x, y), m) = _; rw [hKl0]
              have hz : ∀ a', W ((a', d), l0_h) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSupp l0_h h0) (a', d)) (x, y)
              simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
              simp_rw [h2, hWm a2 b2]
              calc uY (1 - s0) c * w01 * ∑ a', star (uY t0 a') * (η a2 b2 * (φm * uY t0 a') * vB d * star (ψ a2 b2 (x, y)))
                  = uY (1 - s0) c * w01 * ((∑ a', star (uY t0 a') * uY t0 a') * (η a2 b2 * φm * vB d * star (ψ a2 b2 (x, y)))) := by
                      simp only [Fin.sum_univ_two]; ring
                _ = _ := by rw [huY_self t0, one_mul]; ring
            · push_neg at h0 h1
              left; intro c d x y; change (localLiftA g * W) ((c, d), kl0) ((x, y), m) = 0; rw [hKl0]
              have hz0 : ∀ a', W ((a', d), l0_h) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSupp l0_h h0) (a', d)) (x, y)
              have hz1 : ∀ a', W ((a', d), l1_h) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSupp l1_h h1) (a', d)) (x, y)
              simp [hz0, hz1]
        rcases hM_kl0 with hZ | ⟨a1, b1, γm, sm, hγm, hWm_kl0⟩
        · have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
              (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 = 0 := by
            apply Finset.sum_eq_zero; intro c1 _; apply Finset.sum_eq_zero; intro d1 _
            apply Finset.sum_eq_zero; intro c2 _; apply Finset.sum_eq_zero; intro d2 _
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, hZ, star_zero, mul_zero,
              Finset.sum_const_zero, zero_mul]
          rw [h0, norm_zero]; norm_num
        · -- Compute contraction using `hWkl0_q` and `hWm_kl0`: only the `uY(1-s)` part of `q` survives!
          have hVal : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
              (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 =
              (if sm = s then star γm else 0) *
                (if s0 = 1 - s then (w00 * ηq0 * φq) * (∑ p1, ∑ p2, star (ψq0 p1) * ctx.ω.matrix p1 p2 * ψ a1 b1 p2)
                 else (w01 * ηq1 * φq) * (∑ p1, ∑ p2, star (ψq1 p1) * ctx.ω.matrix p1 p2 * ψ a1 b1 p2)) := by
            have hQ1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), kl0) (p1, q) =
                if s0 = 1 - s then w00 * ηq0 * φq * star (ψq0 p1) else w01 * ηq1 * φq * star (ψq1 p1) := by
              intro ⟨x1, y1⟩; simp_rw [hWkl0_q]
              rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases s0 with rfl | rfl
              · rw [show (1 : Qubit) - 0 = 1 by decide, if_neg (by decide : (0 : Qubit) ≠ 1)]
                have h10 : ∑ c1, star (uY 1 c1) * uY 0 c1 = 0 := by simpa using uY_orth 1 0
                have h11 : ∑ c1, star (uY 1 c1) * uY 1 c1 = 1 := by simpa using uY_orth 1 1
                calc _ = (∑ c1, star (uY 1 c1) * uY 0 c1) * (∑ d1, star (wB d1) * wB d1) * (w00 * ηq0 * φq * star (ψq0 (x1, y1))) +
                      (∑ c1, star (uY 1 c1) * uY 1 c1) * (∑ d1, star (wB d1) * wB d1) * (w01 * ηq1 * φq * star (ψq1 (x1, y1))) := by
                        simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [h10, h11, hwB]; ring
              · rw [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide, if_pos rfl]
                have h10 : ∑ c1, star (uY 1 c1) * uY 0 c1 = 0 := by simpa using uY_orth 1 0
                have h11 : ∑ c1, star (uY 1 c1) * uY 1 c1 = 1 := by simpa using uY_orth 1 1
                calc _ = (∑ c1, star (uY 1 c1) * uY 1 c1) * (∑ d1, star (wB d1) * wB d1) * (w00 * ηq0 * φq * star (ψq0 (x1, y1))) +
                      (∑ c1, star (uY 1 c1) * uY 0 c1) * (∑ d1, star (wB d1) * wB d1) * (w01 * ηq1 * φq * star (ψq1 (x1, y1))) := by
                        simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [h10, h11, hwB]; ring
              · rw [show (1 : Qubit) - 1 = 0 by decide, show (1 : Qubit) - 0 = 1 by decide, if_pos rfl]
                have h01 : ∑ c1, star (uY 0 c1) * uY 1 c1 = 0 := by simpa using uY_orth 0 1
                have h00 : ∑ c1, star (uY 0 c1) * uY 0 c1 = 1 := by simpa using uY_orth 0 0
                calc _ = (∑ c1, star (uY 0 c1) * uY 0 c1) * (∑ d1, star (wB d1) * wB d1) * (w00 * ηq0 * φq * star (ψq0 (x1, y1))) +
                      (∑ c1, star (uY 0 c1) * uY 1 c1) * (∑ d1, star (wB d1) * wB d1) * (w01 * ηq1 * φq * star (ψq1 (x1, y1))) := by
                        simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [h00, h01, hwB]; ring
              · rw [show (1 : Qubit) - 1 = 0 by decide, if_neg (by decide : (1 : Qubit) ≠ 0)]
                have h01 : ∑ c1, star (uY 0 c1) * uY 1 c1 = 0 := by simpa using uY_orth 0 1
                have h00 : ∑ c1, star (uY 0 c1) * uY 0 c1 = 1 := by simpa using uY_orth 0 0
                calc _ = (∑ c1, star (uY 0 c1) * uY 1 c1) * (∑ d1, star (wB d1) * wB d1) * (w00 * ηq0 * φq * star (ψq0 (x1, y1))) +
                      (∑ c1, star (uY 0 c1) * uY 0 c1) * (∑ d1, star (wB d1) * wB d1) * (w01 * ηq1 * φq * star (ψq1 (x1, y1))) := by
                        simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [h00, h01, hwB]; ring
            have hM2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kl0) (p2, m)) * uY s c2 * vB d2 =
                (if sm = s then star γm else 0) * ψ a1 b1 p2 := by
              intro ⟨x2, y2⟩; simp_rw [hWm_kl0]
              have hOrth : ∑ c2, star (uY sm c2) * uY s c2 = if sm = s then 1 else 0 := uY_orth sm s
              calc _ = star γm * (∑ c2, star (uY sm c2) * uY s c2) * (∑ d2, star (vB d2) * vB d2) * ψ a1 b1 (x2, y2) := by
                    simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                _ = _ := by rw [hOrth, hvB]; split_ifs <;> ring
            rw [quad_block_contract]
            simp_rw [show ∀ p1, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' kl0 q (c1, d1) p1 =
                if s0 = 1 - s then w00 * ηq0 * φq * star (ψq0 p1) else w01 * ηq1 * φq * star (ψq1 p1) from hQ1,
              show ∀ p2, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kl0 m (c2, d2) p2) * uY s c2 * vB d2 =
                (if sm = s then star γm else 0) * ψ a1 b1 p2 from hM2]
            split_ifs <;> simp only [Finset.mul_sum, zero_mul, mul_zero, Finset.sum_const_zero]
            · refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
            · refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
          rw [hVal]
          split_ifs with hsm hs0
          · simp only [norm_mul, norm_star, hγm, hw00, hηq0, hφq, one_mul]
            exact hCS_quarter ψq0 (ψ a1 b1) hPq0 (hP a1 b1)
          · simp only [norm_mul, norm_star, hγm, hw01, hηq1, hφq, one_mul]
            exact hCS_quarter ψq1 (ψ a1 b1) hPq1 (hP a1 b1)
          · simp only [zero_mul, norm_zero]; norm_num
          · simp only [zero_mul, norm_zero]; norm_num
      have hCon0 : (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) +
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) = 0 := by
        have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
             mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 = 0 := by
          rw [hFwdQM]; simp
        simp only [Matrix.add_apply, Fin.sum_univ_two] at h0 ⊢; linear_combination h0
      have hEqNeg : (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) =
          -(∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) := by
        linear_combination hCon0
      have hN_k0 : ‖∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2‖ =
          (2 * Real.sqrt 2)⁻¹ := by
        rw [hFwd_k0_q_x m (η a0 b0) vB hvB hWk0_m]
        simp only [norm_mul, norm_star, hz01, hφq, hz00, hη a0 b0, hφm, hK0_norm]; ring
      rw [hEqNeg, norm_neg] at hN_k0
      have hLe : (2 * Real.sqrt 2)⁻¹ ≤ (4 : ℝ)⁻¹ := hN_k0 ▸ hKl0_le
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h4 : (4 : ℝ) ≤ 2 * Real.sqrt 2 := by
        have h1 := (inv_le_inv₀ (mul_pos (by norm_num) hs2pos) (by norm_num)).mp hLe; exact h1
      nlinarith
    · -- **CASE 2d: `r0' ≠ l1_h` (BOTH `l0_h` AND `l1_h` are `Disjoint PairA`!)**
      obtain ⟨r1', kl1, kl1', s1, u00, u10, u01, u11, hr1'_ne, hkl1_ne, hu00, hu10, hu01, hu11, _, hGl1, hGl1', hRgl1, hRgl1'⟩ :=
        ab4_disj_pairA_norm data hg hM1 t0
      have hr1'_k0 : r1' ≠ k0_h := by
        intro hEq; rcases hEq.symm with rfl
        have h1 : g (0, kl1) (0, k0_h) ≠ 0 := by
          rw [hGl1' 0 0 kl1, if_pos rfl]
          exact mul_ne_zero (huYne0 (1 - s1)) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (huYne0 t0)))
        have hk_in : kl1 = k0 ∨ kl1 = k1 := by
          by_contra h; push_neg at h; exact h1 (by rw [hG' 0 0 kl1, if_neg h.1, if_neg h.2, mul_zero])
        have h2 : g (0, kl1) (0, l1_h) ≠ 0 := by
          rw [hGl1 0 0 kl1, if_pos rfl]
          exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (huYne0 t0)))
        rcases hk_in with rfl | rfl
        · rcases hR0g 0 0 l1_h h2 with hL | hL
          · exact hr0_l1 hL.symm
          · exact hk0l1 hL.symm
        · rcases hR1g 0 0 l1_h h2 with hL | hL
          · exact hr0_l1 hL.symm
          · exact hk0l1 hL.symm
      have hr1'_l0 : r1' ≠ l0_h := by
        intro hEq; rcases hEq.symm with rfl
        have h1 : g (0, kl1) (0, l0_h) ≠ 0 := by
          rw [hGl1' 0 0 kl1, if_pos rfl]
          exact mul_ne_zero (huYne0 (1 - s1)) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (huYne0 t0)))
        have hk_in : kl1 = kl0 ∨ kl1 = kl0' := by
          by_contra h; push_neg at h; exact h1 (by rw [hGl0 0 0 kl1, if_neg h.1, if_neg h.2, mul_zero])
        have h2 : g (0, kl1) (0, l1_h) ≠ 0 := by
          rw [hGl1 0 0 kl1, if_pos rfl]
          exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (huYne0 t0)))
        rcases hk_in with rfl | rfl
        · rcases hRgl0 0 0 l1_h h2 with hL | hL
          · exact hl01 hL.symm
          · exact hShared hL.symm
        · rcases hRgl0' 0 0 l1_h h2 with hL | hL
          · exact hl01 hL.symm
          · exact hShared hL.symm
      have hkl1_neq : kl1 ≠ k0 ∧ kl1 ≠ k1 ∧ kl1' ≠ k0 ∧ kl1' ≠ k1 ∧ kl1 ≠ kl0 ∧ kl1 ≠ kl0' ∧ kl1' ≠ kl0 ∧ kl1' ≠ kl0' := by
        have hAux : ∀ kx : Bus, (∀ a c i', g (c, kx) (a, i') ≠ 0 → i' = l1_h ∨ i' = r1') →
            kx ≠ k0 ∧ kx ≠ k1 ∧ kx ≠ kl0 ∧ kx ≠ kl0' := by
          intro kx hRkx
          refine ⟨fun hEq => ?_, fun hEq => ?_, fun hEq => ?_, fun hEq => ?_⟩
          · subst hEq
            have h1 : g (0, kx) (0, k0_h) ≠ 0 := by
              rw [hG' 0 0 kx, if_pos rfl]
              exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne0 t0)))
            rcases hRkx 0 0 k0_h h1 with hL | hL
            · exact hk0l1 hL
            · exact hr1'_k0 hL.symm
          · subst hEq
            have h1 : g (0, kx) (0, k0_h) ≠ 0 := by
              rw [hG' 0 0 kx, if_neg hk01.symm, if_pos rfl]
              exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (huYne0 (1 - t0))))
            rcases hRkx 0 0 k0_h h1 with hL | hL
            · exact hk0l1 hL
            · exact hr1'_k0 hL.symm
          · subst hEq
            have h1 : g (0, kx) (0, l0_h) ≠ 0 := by
              rw [hGl0 0 0 kx, if_pos rfl]
              exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
            rcases hRkx 0 0 l0_h h1 with hL | hL
            · exact hl01 hL
            · exact hr1'_l0 hL.symm
          · subst hEq
            have h1 : g (0, kx) (0, l0_h) ≠ 0 := by
              rw [hGl0 0 0 kx, if_neg hkl0_ne.symm, if_pos rfl]
              exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hw10) (star_ne_zero.mpr (huYne0 (1 - t0))))
            rcases hRkx 0 0 l0_h h1 with hL | hL
            · exact hl01 hL
            · exact hr1'_l0 hL.symm
        exact ⟨(hAux kl1 hRgl1).1, (hAux kl1 hRgl1).2.1, (hAux kl1' hRgl1').1, (hAux kl1' hRgl1').2.1,
          (hAux kl1 hRgl1).2.2.1, (hAux kl1 hRgl1).2.2.2, (hAux kl1' hRgl1').2.2.1, (hAux kl1' hRgl1').2.2.2⟩
      obtain ⟨hKl1, hKl1'⟩ := localLiftA_mul_row_pair g W hkl1_ne hr1'_ne hGl1 hGl1' hRgl1 hRgl1'
      have hWr0'q : mediatorBlock W r0' q = 0 := (hSuppQ r0' hr0'_k0 hr0'_ne hShared).1
      have hWr1'q : mediatorBlock W r1' q = 0 := (hSuppQ r1' hr1'_k0 hr1'_l0 hr1'_ne).1
      have hWkl0_q : ∀ c d x y, W' ((c, d), kl0) ((x, y), q) = (w00 * ηq0 * φq) * uY s0 c * wB d * star (ψq0 (x, y)) := by
        intro c d x y; change (localLiftA g * W) ((c, d), kl0) ((x, y), q) = _; rw [hKl0]
        have hz : ∀ a', W ((a', d), r0') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0'q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWl0q]
        calc uY s0 c * w00 * ∑ a', star (uY t0 a') * (ηq0 * (φq * uY t0 a') * wB d * star (ψq0 (x, y)))
            = uY s0 c * w00 * ((∑ a', star (uY t0 a') * uY t0 a') * (ηq0 * φq * wB d * star (ψq0 (x, y)))) := by
                simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [huY_self t0, one_mul]; ring
      have hWkl0'_q : mediatorBlock W' kl0' q = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kl0') ((x, y), q) = 0; rw [hKl0']
        have hz : ∀ a', W ((a', d), r0') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0'q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWl0q]
        calc uY s0 c * w10 * ∑ a', star (uY (1 - t0) a') * (ηq0 * (φq * uY t0 a') * wB d * star (ψq0 (x, y)))
            = uY s0 c * w10 * ((∑ a', star (uY (1 - t0) a') * uY t0 a') * (ηq0 * φq * wB d * star (ψq0 (x, y)))) := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huY_orth_t1, zero_mul, mul_zero]
      have hWkl1_q : ∀ c d x y, W' ((c, d), kl1) ((x, y), q) = (u00 * ηq1 * φq) * uY s1 c * wB d * star (ψq1 (x, y)) := by
        intro c d x y; change (localLiftA g * W) ((c, d), kl1) ((x, y), q) = _; rw [hKl1]
        have hz : ∀ a', W ((a', d), r1') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr1'q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWl1q]
        calc uY s1 c * u00 * ∑ a', star (uY t0 a') * (ηq1 * (φq * uY t0 a') * wB d * star (ψq1 (x, y)))
            = uY s1 c * u00 * ((∑ a', star (uY t0 a') * uY t0 a') * (ηq1 * φq * wB d * star (ψq1 (x, y)))) := by
                simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [huY_self t0, one_mul]; ring
      have hWkl1'_q : mediatorBlock W' kl1' q = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kl1') ((x, y), q) = 0; rw [hKl1']
        have hz : ∀ a', W ((a', d), r1') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr1'q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWl1q]
        calc uY s1 c * u10 * ∑ a', star (uY (1 - t0) a') * (ηq1 * (φq * uY t0 a') * wB d * star (ψq1 (x, y)))
            = uY s1 c * u10 * ((∑ a', star (uY (1 - t0) a') * uY t0 a') * (ηq1 * φq * wB d * star (ψq1 (x, y)))) := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huY_orth_t1, zero_mul, mul_zero]
      -- Step 2d.1: `adj_mat(k0, kl0) *ᵥ ψq0 = 0` forces `ψ a0 b0 ∈ row_space(R0)`, so `‖⟨R0ᴴ wB|ω|ψ a0 b0⟩‖ = (2√2)⁻¹`!
      obtain ⟨C_l0, hC_l0⟩ := hAdj_k0_extract kl0 (w00 * ηq0 * φq) (uY s0) ψq0 hkl0_neq.1 hψq0 hWkl0_q
      have hV0_eq : (fun d1 => ∑ d2, ∑ c1, ∑ c2, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s0 c2 * wB d2) =
          (omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB := by
        ext d1; simp only [Matrix.mulVec, dotProduct, omegaBlockB, Matrix.of_apply, Fin.sum_univ_two]; ring
      rw [hV0_eq] at hC_l0
      have hCl0_ne : C_l0 ≠ 0 := by
        intro h0
        have hRZ : R0ᴴ.mulVec ((omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB) = 0 := by
          ext p; have hp := hC_l0 p; rw [h0, zero_mul, add_zero] at hp
          exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hz01) (norm_one_ne_zero hφq)))
            (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hw00) (norm_one_ne_zero hηq0)) (norm_one_ne_zero hφq)))
        have hvz : (omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB = 0 := by
          calc _ = (R0 * R0ᴴ).mulVec ((omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB) := by rw [hR0, Matrix.one_mulVec]
            _ = R0.mulVec (R0ᴴ.mulVec ((omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB)) := by rw [← Matrix.mulVec_mulVec]
            _ = 0 := by rw [hRZ, Matrix.mulVec_zero]
        have hwBne : wB ≠ 0 := fun h0' => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h0' d)
        exact typeII_M01_det_ne_zero data (1 - s) s0 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wB, hwBne, hvz⟩)
      have hPsi_rs : ∀ p, ψ a0 b0 p = R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) *
          (omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB d) p := fun p => by
        have hp := hC_l0 p
        have h1 : R0ᴴ.mulVec (fun d => (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) * (omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB d) p =
            (-(star (z01 * φq) * (w00 * ηq0 * φq)) / C_l0) * R0ᴴ.mulVec ((omegaBlockB ctx.ω.matrix (1 - s) s0).mulVec wB) p := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1]; field_simp [hCl0_ne]; linear_combination hp
      have hK0_norm := hRowSpace_norm _ hPsi_rs
      -- Helper: on `kl ∈ {kl0, kl1}`, `q` only has support `{k0, kl0, kl1}`!
      have hFwd_3rows : ∀ (x : Bus), x ≠ q →
          mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 x)ᴴ +
          mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 x)ᴴ +
          mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 x)ᴴ = 0 := by
        intro x hxq
        have hFwd := (ctx.hAnn W' hW'mem (matUnit q x) (data.hB1 q x hxq.symm)).1
        rw [partialTraceRight_mul_matUnit] at hFwd
        have h1 := Finset.add_sum_erase Finset.univ
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row x)ᴴ) (Finset.mem_univ k0)
        have h2 := Finset.add_sum_erase (Finset.univ.erase k0)
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row x)ᴴ)
          (Finset.mem_erase.mpr ⟨hkl0_neq.1, Finset.mem_univ kl0⟩)
        have h3 := Finset.add_sum_erase ((Finset.univ.erase k0).erase kl0)
          (fun row => mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row x)ᴴ)
          (Finset.mem_erase.mpr ⟨hkl1_neq.2.2.2.2.1, Finset.mem_erase.mpr ⟨hkl1_neq.1, Finset.mem_univ kl1⟩⟩)
        have hRest : ∑ row ∈ (((Finset.univ.erase k0).erase kl0).erase kl1),
            mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row x)ᴴ = 0 := by
          apply Finset.sum_eq_zero; intro row hrow
          have hnel1 := (Finset.mem_erase.mp hrow).1
          have hnel0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
          have hnek := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).2).1
          by_cases hk1' : row = k1; · subst hk1'; rw [hWk1_q]; simp
          by_cases hkl0'' : row = kl0'; · subst hkl0''; rw [hWkl0'_q]; simp
          by_cases hkl1'' : row = kl1'; · subst hkl1''; rw [hWkl1'_q]; simp
          have hZ : mediatorBlock W' row q = 0 := by
            ext ⟨c, d⟩ ⟨a', b'⟩; change (localLiftA g * W) ((c, d), row) ((a', b'), q) = 0; rw [localLiftA_mul_apply]
            apply Finset.sum_eq_zero; intro r1 _
            by_cases hr1 : r1 = k0_h; · subst hr1; apply Finset.sum_eq_zero; intro a1 _; rw [hG' a1 c row, if_neg hnek, if_neg hk1', mul_zero, zero_mul]
            by_cases hr2 : r1 = l0_h; · subst hr2; apply Finset.sum_eq_zero; intro a1 _; rw [hGl0 a1 c row, if_neg hnel0, if_neg hkl0'', mul_zero, zero_mul]
            by_cases hr3 : r1 = l1_h; · subst hr3; apply Finset.sum_eq_zero; intro a1 _; rw [hGl1 a1 c row, if_neg hnel1, if_neg hkl1'', mul_zero, zero_mul]
            apply Finset.sum_eq_zero; intro a1 _
            have hz := congrFun (congrFun (hSuppQ r1 hr1 hr2 hr3).1 (a1, d)) (a', b')
            change W ((a1, d), r1) ((a', b'), q) = 0 at hz; rw [hz, mul_zero]
          rw [hZ]; simp
        rw [← h1, ← h2, ← h3, hRest, add_zero, ← add_assoc] at hFwd; exact hFwd
      -- Helper: compute the `(uY(1-s), wB ; uY s, vB)` contraction of `kl_i` for `m`!
      -- It is nonzero ONLY IF `s_i = 1 - s` AND `r_i' = r a_i b_i`, in which case its norm is `≤ 1/4`!
      have hCS_q : ∀ (u v : Path → ℂ),
          (∑ p1, ∑ p2, star (u p1) * ctx.ω.matrix p1 p2 * u p2 = (4 : ℂ)⁻¹) →
          (∑ p1, ∑ p2, star (v p1) * ctx.ω.matrix p1 p2 * v p2 = (4 : ℂ)⁻¹) →
          ‖∑ p1, ∑ p2, star (u p1) * ctx.ω.matrix p1 p2 * v p2‖ ≤ (4 : ℝ)⁻¹ :=
        fun _ _ hu hv => omega_cauchy_schwarz_quarter hu hv
      have hTermKL : ∀ (li ri' kli : Bus) (si : Qubit) (z_li z_ri' ηqi : ℂ) (ψqi : Path → ℂ),
          ‖z_li‖ = 1 → ‖z_ri'‖ = 1 → ‖ηqi‖ = 1 →
          (∑ p1, ∑ p2, star (ψqi p1) * ctx.ω.matrix p1 p2 * ψqi p2 = (4 : ℂ)⁻¹) →
          (∀ c d x y, W' ((c, d), kli) ((x, y), q) = (z_li * ηqi * φq) * uY si c * wB d * star (ψqi (x, y))) →
          (∀ c d x y c', W' ((c, d), kli) ((x, y), c') =
            uY si c * z_li * (∑ a', star (uY t0 a') * W ((a', d), li) ((x, y), c')) +
            uY (1 - si) c * z_ri' * (∑ a', star (uY t0 a') * W ((a', d), ri') ((x, y), c'))) →
          (si = 1 - s ∧ ∃ ai bi, ri' = r ai bi ∧
            ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
              (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 =
            (z_li * ηqi * φq) * star (z_ri' * η ai bi * φm) *
              (∑ p1, ∑ p2, star (ψqi p1) * ctx.ω.matrix p1 p2 * ψ ai bi p2)) ∨
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
              (mediatorBlock W' kli q * ctx.ω.matrix * (mediatorBlock W' kli m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 = 0) := by
        intro li ri' kli si z_li z_ri' ηqi ψqi _ _ _ _ hWq_kli hKli_mul
        by_cases hsi : si = 1 - s
        · by_cases hri : ∃ ai bi, ri' = r ai bi
          · obtain ⟨ai, bi, hri_eq⟩ := hri
            left; refine ⟨hsi, ai, bi, hri_eq, ?_⟩
            have h1s : 1 - si = s := by rw [hsi]; rcases qubit_cases s with rfl | rfl <;> decide
            have hQ1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), kli) (p1, q) =
                z_li * ηqi * φq * star (ψqi p1) := fun ⟨x1, y1⟩ => by
              simp_rw [hWq_kli, hsi]
              calc _ = (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (wB d1) * wB d1) *
                    (z_li * ηqi * φq * star (ψqi (x1, y1))) := by simp only [Fin.sum_univ_two]; ring
                _ = _ := by rw [huY_self (1 - s), hwB]; ring
            have hM2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) (p2, m)) * uY s c2 * vB d2 =
                star (z_ri' * η ai bi * φm) * ψ ai bi p2 := fun ⟨x2, y2⟩ => by
              simp_rw [show ∀ c2 d2, W' ((c2, d2), kli) ((x2, y2), m) =
                uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m)) +
                uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), m)) from
                fun c2 d2 => by simpa [hsi, h1s] using hKli_mul c2 d2 x2 y2 m]
              have hDrop : ∀ d2, ∑ c2, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m))) * uY s c2 = 0 := fun d2 => by
                calc _ = (∑ c2, star (uY (1 - s) c2) * uY s c2) * star (z_li * ∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m)) := by
                      simp only [Fin.sum_univ_two, star_mul']; ring
                  _ = 0 := by rw [huY_orth_s1, zero_mul]
              calc ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m)) +
                    uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), m))) * uY s c2 * vB d2
                  = ∑ d2 : Qubit, (∑ c2 : Qubit, star (uY s c2 * z_ri' * (∑ a', star (uY t0 a') * W ((a', d2), ri') ((x2, y2), m))) * uY s c2) * vB d2 := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d2 _ => ?_
                    simp only [star_add, add_mul, Finset.sum_add_distrib]
                    rw [← Finset.sum_mul, hDrop d2, zero_mul, zero_add, ← Finset.sum_mul]
                _ = star (z_ri' * η ai bi * φm) * ψ ai bi (x2, y2) := by
                    simp_rw [hri_eq, hWm ai bi]
                    have hInner : ∀ d2, ∑ a', star (uY t0 a') * (η ai bi * (φm * uY t0 a') * vB d2 * star (ψ ai bi (x2, y2))) =
                        η ai bi * φm * vB d2 * star (ψ ai bi (x2, y2)) := fun d2 => by
                      calc _ = (∑ a', star (uY t0 a') * uY t0 a') * (η ai bi * φm * vB d2 * star (ψ ai bi (x2, y2))) := by
                            simp only [Fin.sum_univ_two]; ring
                        _ = _ := by rw [huY_self t0, one_mul]
                    simp_rw [hInner]
                    calc _ = star (z_ri' * η ai bi * φm) * (∑ c2, star (uY s c2) * uY s c2) * (∑ d2, star (vB d2) * vB d2) * ψ ai bi (x2, y2) := by
                          simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                      _ = _ := by rw [huY_self s, hvB]; ring
            rw [quad_block_contract]
            simp_rw [show ∀ p1, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' kli q (c1, d1) p1 =
                z_li * ηqi * φq * star (ψqi p1) from hQ1,
              show ∀ p2, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli m (c2, d2) p2) * uY s c2 * vB d2 =
                star (z_ri' * η ai bi * φm) * ψ ai bi p2 from hM2]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p1 _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => by ring
          · push_neg at hri; right
            have h1s : 1 - si = s := by rw [hsi]; rcases qubit_cases s with rfl | rfl <;> decide
            have hM2z : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (mediatorBlock W' kli m (c2, d2) p2) * uY s c2 * vB d2 = 0 := fun ⟨x2, y2⟩ => by
              change ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), kli) ((x2, y2), m)) * uY s c2 * vB d2 = 0
              simp_rw [show ∀ c2 d2, W' ((c2, d2), kli) ((x2, y2), m) =
                uY (1 - s) c2 * z_li * (∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m)) from fun c2 d2 => by
                  have h := hKli_mul c2 d2 x2 y2 m; rw [h1s, hsi] at h
                  have hz : ∀ a', W ((a', d2), ri') ((x2, y2), m) = 0 := fun a' => congrFun (congrFun (hSupp ri' hri) (a', d2)) (x2, y2)
                  simpa [hz] using h]
              rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro d2 _
              calc _ = (∑ c2, star (uY (1 - s) c2) * uY s c2) * (star (z_li * ∑ a', star (uY t0 a') * W ((a', d2), li) ((x2, y2), m)) * vB d2) := by
                    simp only [Fin.sum_univ_two, star_mul']; ring
                _ = 0 := by rw [huY_orth_s1, zero_mul]
            rw [quad_block_contract]; simp_rw [hM2z]; simp
        · right
          have hsi_eq : si = s := by rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases si with rfl | rfl <;> first | rfl | exact (hsi rfl).elim
          have hQ1z : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * mediatorBlock W' kli q (c1, d1) p1 = 0 := fun ⟨x1, y1⟩ => by
            change ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (wB d1) * W' ((c1, d1), kli) ((x1, y1), q) = 0
            simp_rw [hWq_kli, hsi_eq]
            calc _ = (∑ c1, star (uY (1 - s) c1) * uY s c1) * (∑ d1, star (wB d1) * wB d1) * (z_li * ηqi * φq * star (ψqi (x1, y1))) := by
                  simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huY_orth_s1, zero_mul, zero_mul]
          rw [quad_block_contract]; simp_rw [hQ1z]; simp
      -- Evaluate `fwd_{W'}(q, m) = 0` on `{k0, kl0, kl1}`!
      have hFwdQM_3 := hFwd_3rows m hmq
      have hConQM :
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) +
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) +
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) = 0 := by
        have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ +
             mediatorBlock W' kl0 q * ctx.ω.matrix * (mediatorBlock W' kl0 m)ᴴ +
             mediatorBlock W' kl1 q * ctx.ω.matrix * (mediatorBlock W' kl1 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2 = 0 := by
          rw [hFwdQM_3]; simp
        simp only [Matrix.add_apply, Fin.sum_univ_two] at h0 ⊢; linear_combination h0
      have hN_k0_val : ‖∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2‖ =
          (2 * Real.sqrt 2)⁻¹ := by
        rw [hFwd_k0_q_x m (η a0 b0) vB hvB hWk0_m]
        simp only [norm_mul, norm_star, hz01, hφq, hz00, hη a0 b0, hφm, hK0_norm]; ring
      have hKillOne : ∀ t : ℂ, ‖t‖ ≤ (4 : ℝ)⁻¹ →
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) + t = 0 →
          False := by
        intro t ht hSum
        have hEq : (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY (1 - s) c1) * star (wB d1) *
            (mediatorBlock W' k0 q * ctx.ω.matrix * (mediatorBlock W' k0 m)ᴴ) (c1, d1) (c2, d2) * uY s c2 * vB d2) = -t := by
          linear_combination hSum
        rw [hEq, norm_neg] at hN_k0_val
        have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h4 : (4 : ℝ) ≤ 2 * Real.sqrt 2 := (inv_le_inv₀ (mul_pos (by norm_num) hs2pos) (by norm_num)).mp (hN_k0_val ▸ ht)
        nlinarith
      rcases hTermKL l0_h r0' kl0 s0 w00 w01 ηq0 ψq0 hw00 hw01 hηq0 hPq0 hWkl0_q hKl0 with
          ⟨hs0_eq, a1, b1, hr0'_eq, hT0_eq⟩ | hT0_z
      · rcases hTermKL l1_h r1' kl1 s1 u00 u01 ηq1 ψq1 hu00 hu01 hηq1 hPq1 hWkl1_q hKl1 with
            ⟨hs1_eq, a2, b2, hr1'_eq, hT1_eq⟩ | hT1_z
        · -- **BOTH `kl0` AND `kl1` CONTRIBUTE (`s0 = 1 - s`, `s1 = 1 - s`, `r0' = r a1 b1`, `r1' = r a2 b2`)!**
          subst hs0_eq; subst hs1_eq
          have hK1_cB : mediatorBlock W' k1 cB = 0 := by
            rcases hm_in_c0 with hm0 | hm1
            · have hEq : cB = c0 1 := by
                by_contra hne
                have hZ := hK0_only cB hcBq (by rwa [← hm0]) hne
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
                obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                have hAt := congrFun (congrFun hZ (0, d0)) (x0, y0); change W' ((0, d0), k0) ((x0, y0), cB) = 0 at hAt
                rw [hWk0_cB] at hAt
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
                  (norm_one_ne_zero hηcB)) (norm_one_ne_zero hφm)) (huYne0 s)) hd0) (star_ne_zero.mpr hxy0) hAt
              rw [hEq]; exact hK1_c0 1
            · have hEq : cB = c0 0 := by
                by_contra hne
                have hZ := hK0_only cB hcBq hne (by rwa [← hm1])
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h0; push_neg at h0; have h1 := hψ a0 b0 a0 b0; simp [h0] at h1
                obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                have hAt := congrFun (congrFun hZ (0, d0)) (x0, y0); change W' ((0, d0), k0) ((x0, y0), cB) = 0 at hAt
                rw [hWk0_cB] at hAt
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00)
                  (norm_one_ne_zero hηcB)) (norm_one_ne_zero hφm)) (huYne0 s)) hd0) (star_ne_zero.mpr hxy0) hAt
              rw [hEq]; exact hK1_c0 0
          exact colHalfMergeB_case2d_both data hW'mem hAuto hvB hvBp hvBorth hη hψ hP hφm hφq hηcB
            hWm hRow hRowL0 hRowL1 hmq hcBm hcBq hcBqA hl01 hr0_l0 hr0_l1 hShared hr0'_ne hr1'_ne hr1'_l0
            hkl0_neq hkl1_neq hwB hwBp hwBorth hR0 hηq0 hηq1 hψq0 hψq1 hPq0 hPq1 hR0_om hSupp hSuppK0
            hWl0q hWl1q hNoShared hz00 hz10 hz01 hw00 hw01 hu00 hu01 hG0 hGl0 hGl0' hGl1 hGl1'
            hK0 hK1 hKl0 hKl1 hK0_three hK1_cB (fun c d x y => by rw [hWk0_q]; ring) hWk0_m hWk0_cB hWkl0_q hWkl1_q hr0'_eq hr1'_eq
            hPsi_rs hFwd_3rows hFwd_k0_q_x hConQM hT0_eq hT1_eq
        · -- Only `kl0` contributes: `hKillOne` kills it!
          rw [hT1_z, add_zero] at hConQM
          refine hKillOne _ ?_ hConQM
          rw [hT0_eq]; simp only [norm_mul, norm_star, hw00, hηq0, hφq, hw01, hη a1 b1, hφm, one_mul]
          exact hCS_q ψq0 (ψ a1 b1) hPq0 (hP a1 b1)
      · rcases hTermKL l1_h r1' kl1 s1 u00 u01 ηq1 ψq1 hu00 hu01 hηq1 hPq1 hWkl1_q hKl1 with
            ⟨_, a2, b2, _, hT1_eq⟩ | hT1_z
        · -- Only `kl1` contributes: `hKillOne` kills it!
          rw [hT0_z, add_zero] at hConQM
          refine hKillOne _ ?_ hConQM
          rw [hT1_eq]; simp only [norm_mul, norm_star, hu00, hηq1, hφq, hu01, hη a2 b2, hφm, one_mul]
          exact hCS_q ψq1 (ψ a2 b2) hPq1 (hP a2 b2)
        · -- Neither contributes!
          rw [hT0_z, hT1_z, add_zero] at hConQM
          exact hKillOne 0 (by norm_num) hConQM

/-- **Universal Kill of `ColHalfMergeB k0_h` Paired with a `RowRayAB4` Row `r0 = r a0 b0` of `ColRayAB4 W m`:** -/
theorem colHalfMergeB_k0_pairA_with_ab4_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (_hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    -- `ColRayAB4 W m` data:
    {m : Bus} {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ}
    {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1) (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1) (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hmBsplit : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1) (_hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1) (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmAsplit : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b)
    -- `ColHalfMergeB W q` data (unpacked in `W` coordinates, i.e. swapped from `ColHalfMergeA (swapWholeMatrix W) q`):
    {q qA qB1 k0_h l0_h l1_h : Bus}
    (hRowL0 : RowRayAB4 W l0_h) (hRowL1 : RowRayAB4 W l1_h)
    {wB wBp vAq vAqp vABq : Qubit → ℂ} {R0 : CMatrix Qubit Path} {V0 : CMatrix Qubit Qubit}
    {ηq0 ηq1 ηAq0 ηAq1 ηBq0 ηBq1 : ℂ} {ψq0 ψq1 : Path → ℂ}
    (hqA : qA ≠ q) (hqB1 : qB1 ≠ q) (hqAB1 : qB1 ≠ qA)
    (hk0l0 : k0_h ≠ l0_h) (hk0l1 : k0_h ≠ l1_h) (hl01 : l0_h ≠ l1_h)
    (hwB : ∑ d, star (wB d) * wB d = 1) (hwBp : ∑ d, star (wBp d) * wBp d = 1)
    (hwBorth : ∑ d, star (wB d) * wBp d = 0)
    (hvAq : ∑ c, star (vAq c) * vAq c = 1) (hvAqp : ∑ c, star (vAqp c) * vAqp c = 1)
    (hvAqorth : ∑ c, star (vAq c) * vAqp c = 0)
    (hvABq : ∑ c, star (vABq c) * vABq c = 1)
    (hR0 : R0 * R0ᴴ = 1) (hV0L : V0ᴴ * V0 = 1) (hV0R : V0 * V0ᴴ = 1)
    (hηq0 : ‖ηq0‖ = 1) (hηq1 : ‖ηq1‖ = 1) (hηAq0 : ‖ηAq0‖ = 1) (hηAq1 : ‖ηAq1‖ = 1)
    (hηBq0 : ‖ηBq0‖ = 1) (hηBq1 : ‖ηBq1‖ = 1)
    (hψq0 : ∑ p, star (ψq0 p) * ψq0 p = 1) (hψq1 : ∑ p, star (ψq1 p) * ψq1 p = 1)
    (hψq01 : ∑ p, star (ψq0 p) * ψq1 p = 0)
    (hR0ψ0 : R0.mulVec ψq0 = 0) (hR0ψ1 : R0.mulVec ψq1 = 0)
    (hSuppQ : ∀ row : Bus, row ≠ k0_h → row ≠ l0_h → row ≠ l1_h →
      mediatorBlock W row q = 0 ∧ mediatorBlock W row qA = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qA → mediatorBlock W k0_h c = 0)
    (hWk0q : ∀ x y c d, W ((c, d), k0_h) ((x, y), q) = vAq c * R0 d (x, y))
    (hWk0A : ∀ x y c d, W ((c, d), k0_h) ((x, y), qA) = vAqp c * (V0 * R0) d (x, y))
    (hWl0q : ∀ x y c d, W ((c, d), l0_h) ((x, y), q) = ηq0 * vAq c * wB d * star (ψq0 (x, y)))
    (hWl1q : ∀ x y c d, W ((c, d), l1_h) ((x, y), q) = ηq1 * vAq c * wB d * star (ψq1 (x, y)))
    (hWl0A : ∀ x y c d, W ((c, d), l0_h) ((x, y), qA) = ηAq0 * vAqp c * wB d * star (ψq0 (x, y)))
    (hWl1A : ∀ x y c d, W ((c, d), l1_h) ((x, y), qA) = ηAq1 * vAqp c * wB d * star (ψq1 (x, y)))
    (hWl0B : ∀ x y c d, W ((c, d), l0_h) ((x, y), qB1) = ηBq0 * vABq c * wBp d * star (ψq0 (x, y)))
    (hWl1B : ∀ x y c d, W ((c, d), l1_h) ((x, y), qB1) = ηBq1 * vABq c * wBp d * star (ψq1 (x, y)))
    (hSignB : ηq0 * star ηBq0 + ηq1 * star ηBq1 = 0) (hLamA : ηq0 * star ηAq0 = ηq1 * star ηAq1)
    -- `g` pairs `{r a0 b0, k0_h} → {k0, k1}` (disjoint from the other 3 rows of `m`):
    {a0 b0 : Qubit} {k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φm : ℂ}
    (hk0ne : k0_h ≠ r a0 b0) (hk01 : k0 ≠ k1)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k c1 c2 x1 x2, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hZorth : z00 * star z01 + z10 * star z11 = 0)
    (hφm : ‖φm‖ = 1) (hvA_eq : ∀ c, vA c = φm * uY t0 c)
    (hG0 : ∀ a c m', g (c, m') (a, r a0 b0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hG' : ∀ a c m', g (c, m') (a, k0_h) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hR0g : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = k0_h)
    (hR1g : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = k0_h) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hk0ne hG0 hG' hR0g hR1g
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have hs_ne : s ≠ 1 - s := by rcases qubit_cases s with rfl | rfl <;> decide
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_t0 : ∑ c, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_orth_t1 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  have huY_orth_s0 : ∑ c, star (uY s c) * uY (1 - s) c = 0 := by simpa [hs_ne] using uY_orth s (1 - s)
  have huY_orth_s1 : ∑ c, star (uY (1 - s) c) * uY s c = 0 := by simpa [hs_ne.symm] using uY_orth (1 - s) s
  -- Step 0: Extract `hPq0, hPq1, hR0_om_rank1, hV0_eig` from `colHalfMergeA_L0_omega_rank1 data.swap`!
  have hStep0 :
      (∑ x1 : Path, ∑ x2 : Path, star (ψq0 x1) * ctx.ω.matrix x1 x2 * ψq0 x2 = (4 : ℂ)⁻¹) ∧
      (∑ x1 : Path, ∑ x2 : Path, star (ψq1 x1) * ctx.ω.matrix x1 x2 * ψq1 x2 = (4 : ℂ)⁻¹) ∧
      R0 * ctx.ω.matrix * R0ᴴ = ((2 : ℂ)⁻¹) • Matrix.vecMulVec wB (star wB) ∧
      ∃ α : ℂ, ‖α‖ = 1 ∧ (∀ d : Qubit, V0.mulVec wB d = α * wB d) := by
    let L0s : CMatrix Qubit Path := fun d p => R0 d p.swap
    have hL0s_cois : L0s * L0sᴴ = 1 := by
      ext d1 d2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L0s]
      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0 d1 p * star (R0 d2 p))
      have h0 := congrFun (congrFun hR0 d1) d2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hSw.trans h0
    have hL0sψ0 : L0s.mulVec (fun p => ψq0 p.swap) = 0 := by
      ext d; simp only [Matrix.mulVec, dotProduct, L0s, Pi.zero_apply]
      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0 d p * ψq0 p)
      simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ0 d)
    have hL0sψ1 : L0s.mulVec (fun p => ψq1 p.swap) = 0 := by
      ext d; simp only [Matrix.mulVec, dotProduct, L0s, Pi.zero_apply]
      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0 d p * ψq1 p)
      simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ1 d)
    have hψs0 : ∑ p : Path, star (ψq0 p.swap) * ψq0 p.swap = 1 :=
      (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψq0 p) * ψq0 p)).trans hψq0
    have hψs1 : ∑ p : Path, star (ψq1 p.swap) * ψq1 p.swap = 1 :=
      (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψq1 p) * ψq1 p)).trans hψq1
    have hψs01 : ∑ p : Path, star (ψq0 p.swap) * ψq1 p.swap = 0 :=
      (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψq0 p) * ψq1 p)).trans hψq01
    have hWswap : swapWholeMatrix W ∈ ctx.swap.G := by simpa [QuantumContext.swap, swapWholeMatrix_involutive] using hW
    have hRes := colHalfMergeA_L0_omega_rank1 data.swap hWswap hqA hqB1 hqAB1
      hk0l0 hk0l1 hl01 hwB hwBp hwBorth hvAq hvAqp hvABq hL0s_cois hV0L hV0R
      hηq0 hηq1 hηAq0 hηAq1 hηBq0 hηBq1 hψs0 hψs1 hψs01 hL0sψ0 hL0sψ1
      (fun r h1 h2 h3 => ⟨mediatorBlock_swapWholeMatrix_zero (hSuppQ r h1 h2 h3).1,
        mediatorBlock_swapWholeMatrix_zero (hSuppQ r h1 h2 h3).2⟩)
      (fun c h1 h2 => mediatorBlock_swapWholeMatrix_zero (hSuppK0 c h1 h2))
      (fun x y c d => by change W ((d, c), k0_h) ((y, x), q) = _; rw [hWk0q]; rfl)
      (fun x y c d => by
        change W ((d, c), k0_h) ((y, x), qA) = _; rw [hWk0A]
        simp only [Matrix.mul_apply, L0s, Prod.swap_prod_mk])
      (fun x y c d => by change W ((d, c), l0_h) ((y, x), q) = _; rw [hWl0q]; dsimp only [Prod.swap]; ring)
      (fun x y c d => by change W ((d, c), l1_h) ((y, x), q) = _; rw [hWl1q]; dsimp only [Prod.swap]; ring)
      (fun x y c d => by change W ((d, c), l0_h) ((y, x), qA) = _; rw [hWl0A]; dsimp only [Prod.swap]; ring)
      (fun x y c d => by change W ((d, c), l1_h) ((y, x), qA) = _; rw [hWl1A]; dsimp only [Prod.swap]; ring)
      (fun x y c d => by change W ((d, c), l0_h) ((y, x), qB1) = _; rw [hWl0B]; dsimp only [Prod.swap]; ring)
      (fun x y c d => by change W ((d, c), l1_h) ((y, x), qB1) = _; rw [hWl1B]; dsimp only [Prod.swap]; ring)
      hSignB hLamA
    have hSwapQ : ∀ ψx : Path → ℂ,
        ∑ x1 : Path, ∑ x2 : Path, star (ψx x1) * ctx.ω.matrix x1 x2 * ψx x2 =
        ∑ x1 : Path, ∑ x2 : Path, star (ψx x1.swap) * ctx.swap.ω.matrix x1 x2 * ψx x2.swap := by
      intro ψx
      have h1 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun x1 : Path => ∑ x2 : Path, star (ψx x1) * ctx.ω.matrix x1 x2 * ψx x2)
      rw [← h1]; refine Finset.sum_congr rfl fun x1 _ => ?_
      have h2 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun x2 : Path => star (ψx x1.swap) * ctx.ω.matrix x1.swap x2 * ψx x2)
      exact h2.symm
    have hEqMat : R0 * ctx.ω.matrix * R0ᴴ = L0s * ctx.swap.ω.matrix * L0sᴴ := by
      ext d1 d2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L0s, QuantumContext.swap]
      have hSw1 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun p2 : Path => (∑ p1 : Path, R0 d1 p1 * ctx.ω.matrix p1 p2) * star (R0 d2 p2))
      rw [← hSw1]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      have hSw2 := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun p1 : Path => R0 d1 p1 * ctx.ω.matrix p1 p2.swap)
      simpa using congrArg (· * star (R0 d2 p2.swap)) hSw2.symm
    obtain ⟨hP0s, hP1s, hMs, α, hα, hV0act, _⟩ := hRes
    exact ⟨(hSwapQ ψq0).trans hP0s, (hSwapQ ψq1).trans hP1s, hEqMat.trans hMs, ⟨α, hα, hV0act⟩⟩
  obtain ⟨hPq0, hPq1, hR0_om_rank1, αV0, hαV0, hV0_wB⟩ := hStep0
  -- Step 1: `m ≠ q` and `m ≠ qA` (since `k0_h` is NOT one of `r a b`, because `k0_h` has only 2 cols while every `r a b` has 4 cols!).
  have hk0_not_r : ∀ a b : Qubit, k0_h ≠ r a b := by
    intro a b hEq
    obtain ⟨c0, c1, c2, _, h01, h02, _, h12, _, _, hz0, hz1, hz2, _⟩ := ab4_row_has_four_nonzero_cols (hRow a b)
    have hIn : ∀ c, mediatorBlock W (r a b) c ≠ 0 → c = q ∨ c = qA := fun c hc => by
      by_contra h; push_neg at h; rw [← hEq] at hc; exact hc (hSuppK0 c h.1 h.2)
    rcases hIn c0 hz0 with rfl | rfl <;> rcases hIn c1 hz1 with h1' | h1' <;> rcases hIn c2 hz2 with h2' | h2'
    all_goals first | exact h01 h1'.symm | exact h02 h2'.symm | exact h12 (h1'.trans h2'.symm)
  have hWk0m : mediatorBlock W k0_h m = 0 := hSupp k0_h hk0_not_r
  have hmq : m ≠ q := by
    intro hEq; subst hEq
    obtain ⟨c, hc⟩ := unit_vec_ne_zero hvAq
    have hR0ne : ∃ d x y, R0 d (x, y) ≠ 0 := by
      by_contra h; push_neg at h
      have h1 := congrFun (congrFun hR0 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
    obtain ⟨d, x, y, hd⟩ := hR0ne
    have h0 : W ((c, d), k0_h) ((x, y), m) = 0 := congrFun (congrFun hWk0m (c, d)) (x, y)
    rw [hWk0q] at h0; exact mul_ne_zero hc hd h0
  have hmqA : m ≠ qA := by
    intro hEq; subst hEq
    obtain ⟨c, hc⟩ := unit_vec_ne_zero hvAqp
    have hVR0 : (V0 * R0) * (V0 * R0)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V0, hR0, Matrix.mul_one, hV0R]
    have hR0ne : ∃ d x y, (V0 * R0) d (x, y) ≠ 0 := by
      by_contra h; push_neg at h
      have h1 := congrFun (congrFun hVR0 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
    obtain ⟨d, x, y, hd⟩ := hR0ne
    have h0 : W ((c, d), k0_h) ((x, y), m) = 0 := congrFun (congrFun hWk0m (c, d)) (x, y)
    rw [hWk0A] at h0; exact mul_ne_zero hc hd h0
  have hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹ :=
    fun a b => by
      simpa [one_div] using colRayAB4_p_eq_quarter data hW hrInj hSupp hvA hvB hη hψ hWm hvBp
        hmBne hvAB hηB hηBorth hWB hmBsplit hvAp hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA a b
  -- Step 2: `adj_pop(k0, k1)` on `q` forces `vAq` aligned with `uY t0` or `uY (1 - t0)`!
  -- Works uniformly whether `r a0 b0 ∈ {l0_h, l1_h}` or `r a0 b0 ∉ {l0_h, l1_h}`!
  have hvAq_align : (∑ a', star (uY t0 a') * vAq a' = 0) ∨ (∑ a', star (uY (1 - t0) a') * vAq a' = 0) := by
    have hPop := adj_pop_ann_eq data hW'mem hk01 q
    let c0 : ℂ := ∑ a', star (uY t0 a') * vAq a'
    let c1 : ℂ := ∑ a', star (uY (1 - t0) a') * vAq a'
    -- Compute `W'_{k0, q}` and `W'_{k1, q}` by cases on `r a0 b0 = l0_h ∨ r a0 b0 = l1_h`:
    by_cases hInL : r a0 b0 = l0_h ∨ r a0 b0 = l1_h
    · -- `r a0 b0 = l0_h` or `l1_h`: `R0 ψq = 0` kills cross terms; `1/2 - ⟨wB | Ω_{s,s} | wB⟩ > 0`!
      have hAuxL : ∀ (ηq : ℂ) (ψq : Path → ℂ), ‖ηq‖ = 1 → (∑ p, star (ψq p) * ψq p = 1) → R0.mulVec ψq = 0 →
          (∀ x y c d, W ((c, d), r a0 b0) ((x, y), q) = ηq * vAq c * wB d * star (ψq (x, y))) →
          c0 = 0 ∨ c1 = 0 := by
        intro ηq ψq hηq hψq hR0ψ hWrq
        have hK0q : ∀ c d x y, W' ((c, d), k0) ((x, y), q) =
            uY s c * z00 * c0 * ηq * wB d * star (ψq (x, y)) + uY (1 - s) c * z01 * c0 * R0 d (x, y) := by
          intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
          simp_rw [hWrq, hWk0q]; simp only [c0, Fin.sum_univ_two]; ring
        have hK1q : ∀ c d x y, W' ((c, d), k1) ((x, y), q) =
            uY s c * z10 * c1 * ηq * wB d * star (ψq (x, y)) + uY (1 - s) c * z11 * c1 * R0 d (x, y) := by
          intro c d x y; change (localLiftA g * W) ((c, d), k1) ((x, y), q) = _; rw [hK1]
          simp_rw [hWrq, hWk0q]; simp only [c1, Fin.sum_univ_two]; ring
        have hR0ψ_star : ∀ d, ∑ p : Path, star (R0 d p) * star (ψq p) = 0 := fun d => by
          have := congrArg star (congrFun hR0ψ d)
          simpa [Matrix.mulVec, dotProduct, star_sum, star_mul'] using this
        have hTrEval : Matrix.trace ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) =
            star c0 * c1 * (star z01 * z11) *
              ((2 : ℂ)⁻¹ - ∑ d1, ∑ d2, star (wB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wB d2) := by
          have hZrel : star z00 * z10 = -(star z01 * z11) := by
            have h1 := congrArg (fun z => star z00 * z * z11) hZorth
            dsimp only at h1
            have h2 := norm_one_mul_star hz00; have h3 := norm_one_mul_star hz11
            have h4 : star z00 * (z00 * star z01 + z10 * star z11) * z11 =
                (z00 * star z00) * (star z01 * z11) + (z11 * star z11) * (star z00 * z10) := by ring
            rw [h4, h2, h3, one_mul, one_mul] at h1; linear_combination h1
          have hTrR0 : ∑ d1 : Qubit, ∑ d2 : Qubit, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 *
              (R0 * R0ᴴ) d2 d1 = (2 : ℂ)⁻¹ := by
            rw [hR0]
            have hTrB : ∑ d : Qubit, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d d = (2 : ℂ)⁻¹ := by
              have hEq : ∀ d, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d d = (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix d d :=
                fun d => by simpa [omegaBlockB, smul_eq_mul] using data.hDiagA (1 - s) d d
              simp_rw [hEq, ← Finset.mul_sum]
              have hTrM : ∑ d : Qubit, reducedB ctx.ω.matrix d d = 1 := by
                have hTrOm : ∑ d : Qubit, reducedB ctx.ω.matrix d d = Matrix.trace ctx.ω.matrix := by
                  simp only [reducedB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
                rw [hTrOm, ctx.ω.trace_one]
              rw [hTrM, mul_one]
            simpa [Matrix.one_apply, Fin.sum_univ_two] using hTrB
          -- Expand trace `∑ p, ∑ q1, ∑ q2, star(W'_{k0, q}(q1, p)) * ω(q1, q2) * W'_{k1, q}(q2, p)`:
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          calc ∑ p : Path, ∑ q2 : Path, (∑ q1 : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2) * W' (q2, k1) (p, q)
              = ∑ q1 : Path, ∑ q2 : Path, ctx.ω.matrix q1 q2 * ∑ p : Path, star (W' (q1, k0) (p, q)) * W' (q2, k1) (p, q) := by
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  calc ∑ p : Path, ∑ q2 : Path, ∑ q1 : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2 * W' (q2, k1) (p, q)
                      = ∑ q2 : Path, ∑ q1 : Path, ∑ p : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2 * W' (q2, k1) (p, q) := by
                          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = _ := by
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
                            Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ c1' : Qubit, ∑ d1 : Qubit, ∑ c2' : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (c1', d1) (c2', d2) *
                  ((star (uY s c1' * z00 * c0 * ηq * wB d1) * (uY s c2' * z10 * c1 * ηq * wB d2)) * 1 +
                   (star (uY (1 - s) c1' * z01 * c0) * (uY (1 - s) c2' * z11 * c1)) * (R0 * R0ᴴ) d2 d1) := by
                  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun c1' _ => Finset.sum_congr rfl fun d1 _ => ?_
                  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun c2' _ => Finset.sum_congr rfl fun d2 _ => ?_
                  congr 1
                  have hPsum : ∑ p : Path, star (W' ((c1', d1), k0) (p, q)) * W' ((c2', d2), k1) (p, q) =
                      star (uY s c1' * z00 * c0 * ηq * wB d1) * (uY s c2' * z10 * c1 * ηq * wB d2) * (∑ p, ψq p * star (ψq p)) +
                      star (uY s c1' * z00 * c0 * ηq * wB d1) * (uY (1 - s) c2' * z11 * c1) * (∑ p, R0 d2 p * ψq p) +
                      star (uY (1 - s) c1' * z01 * c0) * (uY s c2' * z10 * c1 * ηq * wB d2) * (∑ p, star (R0 d1 p) * star (ψq p)) +
                      star (uY (1 - s) c1' * z01 * c0) * (uY (1 - s) c2' * z11 * c1) * (∑ p, R0 d2 p * star (R0 d1 p)) := by
                    simp only [Fintype.sum_prod_type]
                    simp_rw [hK0q, hK1q]
                    simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                  have hR0d2 : ∑ p : Path, R0 d2 p * ψq p = 0 := congrFun hR0ψ d2
                  have hψ1 : ∑ p : Path, ψq p * star (ψq p) = 1 := by
                    simpa [mul_comm] using hψq
                  rw [hPsum, hψ1, hR0d2, hR0ψ_star d1]
                  simp only [mul_zero, add_zero, Matrix.mul_apply, Matrix.conjTranspose_apply]
            _ = star c0 * c1 * (star z00 * z10) * (ηq * star ηq) *
                  (∑ d1, ∑ d2, star (wB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wB d2) +
                star c0 * c1 * (star z01 * z11) *
                  (∑ d1, ∑ d2, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * (R0 * R0ᴴ) d2 d1) := by
                  simp only [omegaBlockB, Matrix.of_apply, Fin.sum_univ_two, star_mul']; ring
            _ = _ := by rw [norm_one_mul_star hηq, hZrel, hTrR0]; ring
        rw [hTrEval] at hPop
        have hDiff_ne : (2 : ℂ)⁻¹ - ∑ d1, ∑ d2, star (wB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wB d2 ≠ 0 := by
          intro hEq
          have hSum : (∑ d1, ∑ d2, star (wB d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wB d2) +
              (∑ d1, ∑ d2, star (wBp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wBp d2) = (2 : ℂ)⁻¹ := by
            let U : CMatrix Qubit Qubit := fun d j => if j = 0 then wB d else wBp d
            have hUL : Uᴴ * U = 1 := by
              ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
              rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
              · simpa using hwB
              · simpa using hwBorth
              · have hs := congrArg star hwBorth; simpa [star_sum, star_mul', mul_comm, Fin.sum_univ_two] using hs
              · simpa using hwBp
            have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
            have hTr : Matrix.trace (Uᴴ * omegaBlockB ctx.ω.matrix s s * U) = Matrix.trace (omegaBlockB ctx.ω.matrix s s) := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUR, Matrix.mul_one]
            have hTrVal : Matrix.trace (omegaBlockB ctx.ω.matrix s s) = (2 : ℂ)⁻¹ := by
              have hEqD : ∀ d, omegaBlockB ctx.ω.matrix s s d d = (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix d d :=
                fun d => by simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d d
              simp only [Matrix.trace, Matrix.diag, hEqD, ← Finset.mul_sum]
              have hTrM : ∑ d : Qubit, reducedB ctx.ω.matrix d d = 1 := by
                have hTrOm : ∑ d : Qubit, reducedB ctx.ω.matrix d d = Matrix.trace ctx.ω.matrix := by
                  simp only [reducedB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
                rw [hTrOm, ctx.ω.trace_one]
              rw [hTrM, mul_one]
            rw [hTrVal] at hTr
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
              Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hTr ⊢
            linear_combination hTr
          have hBp0 : ∑ d1, ∑ d2, star (wBp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wBp d2 = 0 := by
            linear_combination hSum + hEq
          have hwBpne : wBp ≠ 0 := fun h0 => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwBp; exact hd (congrFun h0 d)
          have hPos := typeII_M01_quad_re_pos data s s hwBpne
          have hEqQ : star wBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec wBp =
              ∑ d1, ∑ d2, star (wBp d1) * omegaBlockB ctx.ω.matrix s s d1 d2 * wBp d2 := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
          rw [hEqQ, hBp0, Complex.zero_re] at hPos; linarith
        have hP1 := (mul_eq_zero.mp hPop).resolve_right hDiff_ne
        have hP2 := (mul_eq_zero.mp hP1).resolve_right (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz01)) (norm_one_ne_zero hz11))
        rcases mul_eq_zero.mp hP2 with hc0 | hc1
        · exact Or.inl (star_eq_zero.mp hc0)
        · exact Or.inr hc1
      rcases hInL with h0 | h1
      · exact hAuxL ηq0 ψq0 hηq0 hψq0 hR0ψ0 (fun x y c d => by rw [h0]; exact hWl0q x y c d)
      · exact hAuxL ηq1 ψq1 hηq1 hψq1 hR0ψ1 (fun x y c d => by rw [h1]; exact hWl1q x y c d)
    · -- `r a0 b0 ∉ {l0_h, l1_h}`: `W_{r a0 b0, q} = 0`, so `adj_pop` gives `(1/2) * star c0 * c1 = 0`!
      push_neg at hInL
      have hWr0q : mediatorBlock W (r a0 b0) q = 0 := (hSuppQ (r a0 b0) hk0ne.symm hInL.1 hInL.2).1
      have hK0q : ∀ c d x y, W' ((c, d), k0) ((x, y), q) = uY (1 - s) c * z01 * c0 * R0 d (x, y) := by
        intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
        have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]; simp only [c0, Fin.sum_univ_two]; ring
      have hK1q : ∀ c d x y, W' ((c, d), k1) ((x, y), q) = uY (1 - s) c * z11 * c1 * R0 d (x, y) := by
        intro c d x y; change (localLiftA g * W) ((c, d), k1) ((x, y), q) = _; rw [hK1]
        have hz : ∀ a', W ((a', d), r a0 b0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]; simp only [c1, Fin.sum_univ_two]; ring
      have hTrEval : Matrix.trace ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) =
          star c0 * c1 * (star z01 * z11) * (2 : ℂ)⁻¹ := by
        have hTrB : ∑ d : Qubit, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d d = (2 : ℂ)⁻¹ := by
          have hEq : ∀ d, omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d d = (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix d d :=
            fun d => by simpa [omegaBlockB, smul_eq_mul] using data.hDiagA (1 - s) d d
          simp_rw [hEq, ← Finset.mul_sum]
          have hTrM : ∑ d : Qubit, reducedB ctx.ω.matrix d d = 1 := by
            have hTrOm : ∑ d : Qubit, reducedB ctx.ω.matrix d d = Matrix.trace ctx.ω.matrix := by
              simp only [reducedB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
            rw [hTrOm, ctx.ω.trace_one]
          rw [hTrM, mul_one]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        calc ∑ p : Path, ∑ q2 : Path, (∑ q1 : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2) * W' (q2, k1) (p, q)
            = ∑ q1 : Path, ∑ q2 : Path, ctx.ω.matrix q1 q2 * ∑ p : Path, star (W' (q1, k0) (p, q)) * W' (q2, k1) (p, q) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                calc ∑ p : Path, ∑ q2 : Path, ∑ q1 : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2 * W' (q2, k1) (p, q)
                    = ∑ q2 : Path, ∑ q1 : Path, ∑ p : Path, star (W' (q1, k0) (p, q)) * ctx.ω.matrix q1 q2 * W' (q2, k1) (p, q) := by
                        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := by
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
                          Finset.sum_congr rfl fun p _ => by ring
          _ = star c0 * c1 * (star z01 * z11) * ∑ d1 : Qubit, ∑ d2 : Qubit,
                omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * (R0 * R0ᴴ) d2 d1 := by
                have hP : ∀ c1' d1 c2' d2 : Qubit,
                    ∑ p : Path, star (W' ((c1', d1), k0) (p, q)) * W' ((c2', d2), k1) (p, q) =
                    star c0 * c1 * (star z01 * z11) * (star (uY (1 - s) c1') * uY (1 - s) c2') * (R0 * R0ᴴ) d2 d1 := by
                  intro c1' d1 c2' d2
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => by rw [hK0q, hK1q]; simp only [star_mul']; ring
                rw [Fintype.sum_prod_type]
                calc ∑ c1' : Qubit, ∑ d1 : Qubit, ∑ q2 : Path, ctx.ω.matrix (c1', d1) q2 *
                      ∑ p : Path, star (W' ((c1', d1), k0) (p, q)) * W' (q2, k1) (p, q)
                    = ∑ c1' : Qubit, ∑ d1 : Qubit, ∑ c2' : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (c1', d1) (c2', d2) *
                        (star c0 * c1 * (star z01 * z11) * (star (uY (1 - s) c1') * uY (1 - s) c2') * (R0 * R0ᴴ) d2 d1) := by
                        refine Finset.sum_congr rfl fun c1' _ => Finset.sum_congr rfl fun d1 _ => ?_
                        rw [Fintype.sum_prod_type]
                        refine Finset.sum_congr rfl fun c2' _ => Finset.sum_congr rfl fun d2 _ => by rw [hP]
                  _ = _ := by simp only [omegaBlockB, Matrix.of_apply, Fin.sum_univ_two]; ring
          _ = _ := by rw [hR0]; simpa [Matrix.one_apply, Fin.sum_univ_two] using congrArg (star c0 * c1 * (star z01 * z11) * ·) hTrB
      rw [hTrEval] at hPop
      have hP1 := (mul_eq_zero.mp hPop).resolve_right (by norm_num)
      have hP2 := (mul_eq_zero.mp hP1).resolve_right (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz01)) (norm_one_ne_zero hz11))
      rcases mul_eq_zero.mp hP2 with hc0 | hc1
      · exact Or.inl (star_eq_zero.mp hc0)
      · exact Or.inr hc1
  -- Extract `tq ∈ {t0, 1 - t0}` and unit phases `φq, φqp` with `vAq = φq • uY tq`, `vAqp = φqp • uY (1 - tq)`!
  obtain ⟨tq, φq, hφq, hvAq_eq⟩ := uY_align_of_orth hvAq hvAq_align
  have htq_ne : tq ≠ 1 - tq := by rcases qubit_cases tq with rfl | rfl <;> decide
  have huY_tq_orth : ∑ c, star (uY tq c) * uY (1 - tq) c = 0 := by simpa [htq_ne] using uY_orth tq (1 - tq)
  have hvAqp_orth_tq : ∑ c, star (uY tq c) * vAqp c = 0 := by
    have h1 : star φq * ∑ c, star (uY tq c) * vAqp c = 0 := by
      rw [Finset.mul_sum]; calc _ = ∑ c, star (vAq c) * vAqp c := Finset.sum_congr rfl fun c _ => by rw [hvAq_eq c, star_mul']; ring
        _ = 0 := hvAqorth
    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφq))
  obtain ⟨φqp, hφqp, hvAqp_eq⟩ := unit_orth_vec_eq_smul (huY_self tq) (huY_self (1 - tq)) hvAqp huY_tq_orth hvAqp_orth_tq
  -- By swapping `q ↔ qA` (if `tq = 1 - t0`), we get a unified column `q_live ∈ {q, qA}` with `uY t0` (landing on `k0`)
  -- and partner `q_dead ∈ {q, qA}` with `uY (1 - t0)` (landing on `k1`)!
  -- Wait: first handle Subcase 1 (`r a0 b0 = l0_h ∨ r a0 b0 = l1_h`) directly — it doesn't even depend on `tq = t0`!
  by_cases hInL : r a0 b0 = l0_h ∨ r a0 b0 = l1_h
  · -- **SUBCASE 1: `r a0 b0 ∈ {l0_h, l1_h}`!**
    -- WLOG let `l_pair := r a0 b0`, `l_other` be the other of `{l0_h, l1_h}`!
    -- On `k0` and `k1`, `q` goes ONLY to `k_q` (where `tq` lands) and `qA` goes ONLY to `k_qA` (the other of `{k0, k1}`),
    -- so `q` and `qA` have ZERO overlap on `{k0, k1}`!
    -- Thus `l_other` CANNOT be `MonoA` (by `fwd_{W'}(q, qA) = 0`), so `l_other` is `PairA`!
    -- And `adj_mat(k_q, k_lother) *ᵥ ψ_other = 0` gives `R0ᴴ * (omegaBlockB (1-s) s_l *ᵥ wB) = 0`, contradicting `typeII_M01_det_ne_zero`!
    have hSub1 : ∀ (l_p l_o : Bus) (ηp ηo ηAp ηAo : ℂ) (ψp ψo : Path → ℂ),
        r a0 b0 = l_p → l_o ≠ k0_h → l_o ≠ l_p →
        ‖ηp‖ = 1 → ‖ηo‖ = 1 → ‖ηAp‖ = 1 → ‖ηAo‖ = 1 →
        (∑ p, star (ψp p) * ψp p = 1) → (∑ p, star (ψo p) * ψo p = 1) → (∑ p, star (ψp p) * ψo p = 0) →
        (∑ x1 : Path, ∑ x2 : Path, star (ψo x1) * ctx.ω.matrix x1 x2 * ψo x2 = (4 : ℂ)⁻¹) →
        R0.mulVec ψp = 0 → R0.mulVec ψo = 0 →
        (∀ r, r ≠ k0_h → r ≠ l_p → r ≠ l_o → mediatorBlock W r q = 0 ∧ mediatorBlock W r qA = 0) →
        (∀ x y c d, W ((c, d), l_p) ((x, y), q) = ηp * vAq c * wB d * star (ψp (x, y))) →
        (∀ x y c d, W ((c, d), l_o) ((x, y), q) = ηo * vAq c * wB d * star (ψo (x, y))) →
        (∀ x y c d, W ((c, d), l_p) ((x, y), qA) = ηAp * vAqp c * wB d * star (ψp (x, y))) →
        (∀ x y c d, W ((c, d), l_o) ((x, y), qA) = ηAo * vAqp c * wB d * star (ψo (x, y))) →
        False := by
      intro l_p l_o ηp ηo ηAp ηAo ψp ψo hEqp hlo_k0 hlo_p hηp hηo hηAp hηAo hψp hψo hψpo hPo
        hR0p hR0o hSuppPQ hWlpq hWloq hWlpA hWloA
      have hG0p : ∀ a c m', g (c, m') (a, l_p) = uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0) := by
        rw [← hEqp]; exact hG0
      have hR0gp : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = l_p ∨ i' = k0_h := fun a c i' h => by rw [← hEqp]; exact hR0g a c i' h
      have hR1gp : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = l_p ∨ i' = k0_h := fun a c i' h => by rw [← hEqp]; exact hR1g a c i' h
      have hk0nep : k0_h ≠ l_p := by rw [← hEqp]; exact hk0ne
      have hRowp : RowRayAB4 W l_p := by rw [← hEqp]; exact hRow a0 b0
      -- Define `k_q, k_qA` depending on `tq = t0` vs `tq = 1 - t0`:
      have hK_split : ∃ (kq kqA : Bus) (zq0 zq1 : ℂ),
          kq ≠ kqA ∧ ‖zq0‖ = 1 ∧ ‖zq1‖ = 1 ∧
          (∀ a c m', g (c, m') (a, l_p) = uY s c * (if m' = kq then zq0 * star (uY tq a) else if m' = kqA then (if tq = t0 then z10 else z00) * star (uY (1 - tq) a) else 0)) ∧
          (∀ a c m', g (c, m') (a, k0_h) = uY (1 - s) c * (if m' = kq then zq1 * star (uY tq a) else if m' = kqA then (if tq = t0 then z11 else z01) * star (uY (1 - tq) a) else 0)) ∧
          (∀ a c i', g (c, kq) (a, i') ≠ 0 → i' = l_p ∨ i' = k0_h) ∧
          (∀ a c i', g (c, kqA) (a, i') ≠ 0 → i' = l_p ∨ i' = k0_h) := by
        by_cases htq : tq = t0
        · subst htq; exact ⟨k0, k1, z00, z01, hk01, hz00, hz01, by simpa using hG0p, by simpa using hG', hR0gp, hR1gp⟩
        · have htq1 : tq = 1 - t0 := qubit_eq_one_sub_of_ne htq
          have h1tq : 1 - tq = t0 := by rw [htq1]; rcases qubit_cases t0 with rfl | rfl <;> decide
          refine ⟨k1, k0, z10, z11, hk01.symm, hz10, hz11, ?_, ?_, hR1gp, hR0gp⟩
          · intro a c m'; rw [hG0p a c m', if_neg htq, h1tq, htq1]
            by_cases h1 : m' = k1
            · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
            · by_cases h0 : m' = k0
              · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
              · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]
          · intro a c m'; rw [hG' a c m', if_neg htq, h1tq, htq1]
            by_cases h1 : m' = k1
            · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
            · by_cases h0 : m' = k0
              · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
              · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]
      obtain ⟨kq, kqA, zq0, zq1, hkq_ne, hzq0, hzq1, hG0q, hG'q, hRq, hRqA⟩ := hK_split
      obtain ⟨hKq_mul, hKqA_mul⟩ := localLiftA_mul_row_pair g W hkq_ne hk0nep hG0q hG'q hRq hRqA
      have hWkq_qA : mediatorBlock W' kq qA = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kq) ((x, y), qA) = 0; rw [hKq_mul]
        simp_rw [hWlpA, hWk0A, hvAqp_eq]
        have h1 : ∑ a', star (uY tq a') * (ηAp * (φqp * uY (1 - tq) a') * wB d * star (ψp (x, y))) = 0 := by
          calc _ = (∑ a', star (uY tq a') * uY (1 - tq) a') * (ηAp * φqp * wB d * star (ψp (x, y))) := by
                simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_tq_orth, zero_mul]
        have h2 : ∑ a', star (uY tq a') * (φqp * uY (1 - tq) a' * (V0 * R0) d (x, y)) = 0 := by
          calc _ = (∑ a', star (uY tq a') * uY (1 - tq) a') * (φqp * (V0 * R0) d (x, y)) := by
                simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_tq_orth, zero_mul]
        rw [h1, h2]; ring
      have hWkqA_q : mediatorBlock W' kqA q = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kqA) ((x, y), q) = 0; rw [hKqA_mul]
        simp_rw [hWlpq, hWk0q, hvAq_eq]
        have huY_tq_orth' : ∑ a', star (uY (1 - tq) a') * uY tq a' = 0 := by simpa [htq_ne.symm] using uY_orth (1 - tq) tq
        have h1 : ∑ a', star (uY (1 - tq) a') * (ηp * (φq * uY tq a') * wB d * star (ψp (x, y))) = 0 := by
          calc _ = (∑ a', star (uY (1 - tq) a') * uY tq a') * (ηp * φq * wB d * star (ψp (x, y))) := by
                simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_tq_orth', zero_mul]
        have h2 : ∑ a', star (uY (1 - tq) a') * (φq * uY tq a' * R0 d (x, y)) = 0 := by
          calc _ = (∑ a', star (uY (1 - tq) a') * uY tq a') * (φq * R0 d (x, y)) := by
                simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_tq_orth', zero_mul]
        rw [h1, h2]; ring
      rcases hgDich l_o with ⟨lo_out, Uo, hUoL, hUoR, hGo⟩ |
          ⟨ro', ko0, ko1, so, to', wo00, wo10, wo01, wo11, hro'_ne, hko01, hwo00, hwo10, hwo01, hwo11, _, hGo0, hGo', hRgo0, hRgo1⟩
      · -- `l_o` is `MonoA`: `fwd_{W'}(q, qA) = 0` gets ONLY `lo_out` (nonzero rank-1)!
        have hFwd := (ctx.hAnn W' hW'mem (matUnit q qA) (data.hB1 q qA hqA.symm)).1
        rw [partialTraceRight_mul_matUnit] at hFwd
        have hOnly : ∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qA)ᴴ =
            mediatorBlock W' lo_out q * ctx.ω.matrix * (mediatorBlock W' lo_out qA)ᴴ := by
          rw [Finset.sum_eq_single lo_out]
          · intro row _ hrow
            by_cases hrq : row = kq
            · subst hrq; rw [hWkq_qA]; simp
            · by_cases hrqA : row = kqA
              · subst hrqA; rw [hWkqA_q]; simp
              · have hZ : mediatorBlock W' row q = 0 := by
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0
                  rw [localLiftA_mul_apply]
                  apply Finset.sum_eq_zero; intro r1 _
                  by_cases h1 : r1 = k0_h
                  · subst h1; apply Finset.sum_eq_zero; intro a' _; rw [hG'q a' c row, if_neg hrq, if_neg hrqA, mul_zero, zero_mul]
                  · by_cases h2 : r1 = l_p
                    · subst h2; apply Finset.sum_eq_zero; intro a' _; rw [hG0q a' c row, if_neg hrq, if_neg hrqA, mul_zero, zero_mul]
                    · by_cases h3 : r1 = l_o
                      · subst h3; apply Finset.sum_eq_zero; intro a' _; rw [hGo a' c row, if_neg hrow, zero_mul]
                      · apply Finset.sum_eq_zero; intro a' _
                        have hz := congrFun (congrFun (hSuppPQ r1 h1 h2 h3).1 (a', d)) (x, y)
                        change W ((a', d), r1) ((x, y), q) = 0 at hz; rw [hz, mul_zero]
                rw [hZ]; simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hOnly] at hFwd
        have hWlo_q : ∀ c d x y, W' ((c, d), lo_out) ((x, y), q) = ηo * Uo.mulVec vAq c * wB d * star (ψo (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), lo_out) ((x, y), q) = _
          rw [localLiftA_mul_row_mono hgUnitR W hUoR hGo]; simp_rw [hWloq]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hWlo_qA : ∀ c d x y, W' ((c, d), lo_out) ((x, y), qA) = ηAo * Uo.mulVec vAqp c * wB d * star (ψo (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), lo_out) ((x, y), qA) = _
          rw [localLiftA_mul_row_mono hgUnitR W hUoR hGo]; simp_rw [hWloA]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hUv1 : ∑ c : Qubit, star (Uo.mulVec vAq c) * Uo.mulVec vAq c = 1 := by
          calc _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (vAq a1) * (Uoᴴ * Uo) a1 a2 * vAq a2 := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Fin.sum_univ_two, star_add, star_mul']; ring
            _ = 1 := by rw [hUoL]; simpa [Matrix.one_apply, Fin.sum_univ_two] using hvAq
        have hUv2 : ∑ c : Qubit, star (Uo.mulVec vAqp c) * Uo.mulVec vAqp c = 1 := by
          calc _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (vAqp a1) * (Uoᴴ * Uo) a1 a2 * vAqp a2 := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Fin.sum_univ_two, star_add, star_mul']; ring
            _ = 1 := by rw [hUoL]; simpa [Matrix.one_apply, Fin.sum_univ_two] using hvAqp
        have hCon : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (Uo.mulVec vAq c1) * star (wB d1) *
            (mediatorBlock W' lo_out q * ctx.ω.matrix * (mediatorBlock W' lo_out qA)ᴴ) (c1, d1) (c2, d2) *
            Uo.mulVec vAqp c2 * wB d2 = 0 := by rw [hFwd]; simp
        have hVal : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit, star (Uo.mulVec vAq c1) * star (wB d1) *
            (mediatorBlock W' lo_out q * ctx.ω.matrix * (mediatorBlock W' lo_out qA)ᴴ) (c1, d1) (c2, d2) *
            Uo.mulVec vAqp c2 * wB d2 = ηo * star ηAo * (4 : ℂ)⁻¹ := by
          rw [quad_block_contract]
          have h1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit,
              star (Uo.mulVec vAq c1) * star (wB d1) * mediatorBlock W' lo_out q (c1, d1) p1 =
              ηo * star (ψo p1) := fun ⟨x1, y1⟩ => by
            simp only [mediatorBlock]; simp_rw [hWlo_q]
            calc _ = (∑ c1, star (Uo.mulVec vAq c1) * Uo.mulVec vAq c1) * (∑ d1, star (wB d1) * wB d1) *
                  ηo * star (ψo (x1, y1)) := by simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [hUv1, hwB]; ring
          have h2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit,
              star (mediatorBlock W' lo_out qA (c2, d2) p2) * Uo.mulVec vAqp c2 * wB d2 =
              star ηAo * ψo p2 := fun ⟨x2, y2⟩ => by
            simp only [mediatorBlock]; simp_rw [hWlo_qA]
            calc _ = (∑ c2, star (Uo.mulVec vAqp c2) * Uo.mulVec vAqp c2) * (∑ d2, star (wB d2) * wB d2) *
                  star ηAo * ψo (x2, y2) := by simp only [Fin.sum_univ_two, star_mul', star_star]; ring
              _ = _ := by rw [hUv2, hwB]; ring
          simp_rw [h1, h2]
          calc _ = ηo * star ηAo * ∑ p1 : Path, ∑ p2 : Path, star (ψo p1) * ctx.ω.matrix p1 p2 * ψo p2 := by
                simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
            _ = _ := by rw [hPo]
        rw [hVal] at hCon
        exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηo) (star_ne_zero.mpr (norm_one_ne_zero hηAo))) (by norm_num) hCon
      · -- `l_o` is `PairA` paired with `ro'` into `{ko0, ko1}`!
        have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
        have hro'_k0 : ro' ≠ k0_h := by
          intro hEq; rcases hEq.symm with rfl
          have h1 : g (0, ko0) (0, k0_h) ≠ 0 := by
            rw [hGo' 0 0 ko0, if_pos rfl]
            exact mul_ne_zero (huYne0 (1 - so)) (mul_ne_zero (norm_one_ne_zero hwo01) (star_ne_zero.mpr (huYne0 to')))
          have hIn : ko0 = kq ∨ ko0 = kqA := by
            by_contra h; push_neg at h; exact h1 (by rw [hG'q 0 0 ko0, if_neg h.1, if_neg h.2, mul_zero])
          have h2 : g (0, ko0) (0, l_o) ≠ 0 := by
            rw [hGo0 0 0 ko0, if_pos rfl]
            exact mul_ne_zero (huYne0 so) (mul_ne_zero (norm_one_ne_zero hwo00) (star_ne_zero.mpr (huYne0 to')))
          rcases hIn with rfl | rfl
          · rcases hRq 0 0 l_o h2 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
          · rcases hRqA 0 0 l_o h2 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
        have hro'_lp : ro' ≠ l_p := by
          intro hEq; rcases hEq.symm with rfl
          have h1 : g (0, ko0) (0, l_p) ≠ 0 := by
            rw [hGo' 0 0 ko0, if_pos rfl]
            exact mul_ne_zero (huYne0 (1 - so)) (mul_ne_zero (norm_one_ne_zero hwo01) (star_ne_zero.mpr (huYne0 to')))
          have hIn : ko0 = kq ∨ ko0 = kqA := by
            by_contra h; push_neg at h; exact h1 (by rw [hG0q 0 0 ko0, if_neg h.1, if_neg h.2, mul_zero])
          have h2 : g (0, ko0) (0, l_o) ≠ 0 := by
            rw [hGo0 0 0 ko0, if_pos rfl]
            exact mul_ne_zero (huYne0 so) (mul_ne_zero (norm_one_ne_zero hwo00) (star_ne_zero.mpr (huYne0 to')))
          rcases hIn with rfl | rfl
          · rcases hRq 0 0 l_o h2 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
          · rcases hRqA 0 0 l_o h2 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
        have hko_neq : ko0 ≠ kq ∧ ko1 ≠ kq := by
          refine ⟨fun hEq => ?_, fun hEq => ?_⟩
          · subst hEq
            have h1 : g (0, ko0) (0, l_o) ≠ 0 := by
              rw [hGo0 0 0 ko0, if_pos rfl]
              exact mul_ne_zero (huYne0 so) (mul_ne_zero (norm_one_ne_zero hwo00) (star_ne_zero.mpr (huYne0 to')))
            rcases hRq 0 0 l_o h1 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
          · subst hEq
            have h1 : g (0, ko1) (0, l_o) ≠ 0 := by
              rw [hGo0 0 0 ko1, if_neg hko01.symm, if_pos rfl]
              exact mul_ne_zero (huYne0 so) (mul_ne_zero (norm_one_ne_zero hwo10) (star_ne_zero.mpr (huYne0 (1 - to'))))
            rcases hRq 0 0 l_o h1 with hL | hL
            · exact hlo_p hL
            · exact hlo_k0 hL
        obtain ⟨hKo0, hKo1⟩ := localLiftA_mul_row_pair g W hko01 hro'_ne hGo0 hGo' hRgo0 hRgo1
        have hWro'q : mediatorBlock W ro' q = 0 := (hSuppPQ ro' hro'_k0 hro'_lp hro'_ne).1
        -- Pick `ko_q ∈ {ko0, ko1}` where `vAq = φq • uY tq` lands!
        have hKo_q_ex : ∃ (ko_q : Bus) (wo_q : ℂ), ko_q ≠ kq ∧ ‖wo_q‖ = 1 ∧
            ∀ c d x y, W' ((c, d), ko_q) ((x, y), q) = (wo_q * ηo * φq) * uY so c * wB d * star (ψo (x, y)) := by
          by_cases hto : to' = tq
          · subst hto; refine ⟨ko0, wo00, hko_neq.1, hwo00, fun c d x y => ?_⟩
            change (localLiftA g * W) ((c, d), ko0) ((x, y), q) = _; rw [hKo0]
            have hz : ∀ a', W ((a', d), ro') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWro'q (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWloq, hvAq_eq]
            calc _ = (∑ a', star (uY to' a') * uY to' a') * ((wo00 * ηo * φq) * uY so c * wB d * star (ψo (x, y))) := by
                  simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [huY_self to', one_mul]
          · have h1to : 1 - to' = tq := by
              rcases qubit_cases to' with rfl | rfl <;> rcases qubit_cases tq with rfl | rfl <;>
                first | exact (hto rfl).elim | rfl
            refine ⟨ko1, wo10, hko_neq.2, hwo10, fun c d x y => ?_⟩
            change (localLiftA g * W) ((c, d), ko1) ((x, y), q) = _; rw [hKo1]
            have hz : ∀ a', W ((a', d), ro') ((x, y), q) = 0 := fun a' => congrFun (congrFun hWro'q (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWloq, hvAq_eq, ← h1to]
            calc _ = (∑ a', star (uY (1 - to') a') * uY (1 - to') a') * ((wo10 * ηo * φq) * uY so c * wB d * star (ψo (x, y))) := by
                  simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [huY_self (1 - to'), one_mul]
        obtain ⟨ko_q, wo_q, hkoq_ne, hwoq, hWkoq_q⟩ := hKo_q_ex
        -- Exact formula for `W'_{kq, q}` and shared-ket structure of `W'_{kq, c'}` for `c' ≠ q`:
        have hWkq_q : ∀ c d x y, W' ((c, d), kq) ((x, y), q) =
            (zq0 * ηp * φq) * uY s c * wB d * star (ψp (x, y)) + (zq1 * φq) * uY (1 - s) c * R0 d (x, y) := by
          intro c d x y; change (localLiftA g * W) ((c, d), kq) ((x, y), q) = _; rw [hKq_mul]
          simp_rw [hWlpq, hWk0q, hvAq_eq]
          calc _ = (∑ a', star (uY tq a') * uY tq a') * ((zq0 * ηp * φq) * uY s c * wB d * star (ψp (x, y))) +
                (∑ a', star (uY tq a') * uY tq a') * ((zq1 * φq) * uY (1 - s) c * R0 d (x, y)) := by
                simp only [Fin.sum_univ_two]; ring
            _ = _ := by rw [huY_self tq, one_mul, one_mul]
        -- On `l_p = r a0 b0` (`RowRayAB4 W l_p`), every column has bra `star(ψp)`!
        obtain ⟨Fr, hWr⟩ := rowRayAB4_ket_eq_of_col hRowp hvAq hwB hηp hψp hWlpq
        -- Evaluate `adj_mat(kq, ko_q) *ᵥ ψo = 0` and apply `R0.mulVec` (killing `ψp` since `R0 *ᵥ ψp = 0`!)
        have hAdj := adj_mat_ann_eq data hW'mem hkoq_ne.symm
        have hVec := congrArg (fun M : CMatrix Path Path => M.mulVec ψo) hAdj
        dsimp only at hVec; rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at hVec
        have hNonQ_ker : ∀ c' : Bus, c' ≠ q →
            R0.mulVec (((mediatorBlock W' kq c')ᴴ * ctx.ω.matrix * mediatorBlock W' ko_q c').mulVec ψo) = 0 := by
          intro c' hc'q
          by_cases hc'A : c' = qA
          · subst hc'A; rw [hWkq_qA]; simp
          · have hWkq_c' : ∀ c d x y, W' ((c, d), kq) ((x, y), c') =
                (uY s c * zq0 * ∑ a', star (uY tq a') * Fr c' (a', d)) * star (ψp (x, y)) := by
              intro c d x y; change (localLiftA g * W) ((c, d), kq) ((x, y), c') = _; rw [hKq_mul]
              have hz1 : ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 := fun a' => congrFun (congrFun (hSuppK0 c' hc'q hc'A) (a', d)) (x, y)
              simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWr]; simp only [Fin.sum_univ_two]; ring
            let Fc' : Path → ℂ := fun q1 => uY s q1.1 * zq0 * ∑ a', star (uY tq a') * Fr c' (a', q1.2)
            have hB : mediatorBlock W' kq c' = Matrix.of (fun q p => Fc' q * star (ψp p)) := by
              ext ⟨c, d⟩ ⟨x, y⟩; exact hWkq_c' c d x y
            have hVecPull : ((mediatorBlock W' kq c')ᴴ * ctx.ω.matrix * mediatorBlock W' ko_q c').mulVec ψo =
                (∑ p2 : Path, ∑ q2 : Path, ∑ q1 : Path, star (Fc' q1) * ctx.ω.matrix q1 q2 * mediatorBlock W' ko_q c' q2 p2 * ψo p2) • ψp := by
              ext p1; rw [hB, Pi.smul_apply, smul_eq_mul]
              exact adj_rank1_mulVec_pull Fc' ψp ctx.ω.matrix (mediatorBlock W' ko_q c') ψo p1
            rw [hVecPull, Matrix.mulVec_smul, hR0p, smul_zero]
        have hR0_vec := congrArg R0.mulVec hVec
        rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hR0_vec
        rw [Finset.sum_eq_single q (fun c' _ hc' => hNonQ_ker c' hc') (fun h => (h (Finset.mem_univ q)).elim)] at hR0_vec
        have hQ_eval : R0.mulVec (((mediatorBlock W' kq q)ᴴ * ctx.ω.matrix * mediatorBlock W' ko_q q).mulVec ψo) =
            (star (zq1 * φq) * (wo_q * ηo * φq)) • (omegaBlockB ctx.ω.matrix (1 - s) so).mulVec wB := by
          have hVecQ : ((mediatorBlock W' kq q)ᴴ * ctx.ω.matrix * mediatorBlock W' ko_q q).mulVec ψo =
              (star (zq0 * ηp * φq) * (wo_q * ηo * φq) * (∑ d1, ∑ d2, star (wB d1) * omegaBlockB ctx.ω.matrix s so d1 d2 * wB d2)) • ψp +
              (star (zq1 * φq) * (wo_q * ηo * φq)) • R0ᴴ.mulVec ((omegaBlockB ctx.ω.matrix (1 - s) so).mulVec wB) := by
            have hMid : ∀ q2 : Path, (mediatorBlock W' ko_q q).mulVec ψo q2 =
                wo_q * ηo * φq * uY so q2.1 * wB q2.2 := fun ⟨c2, d2⟩ => by
              simp only [Matrix.mulVec, dotProduct, mediatorBlock]
              have hStep : ∀ p2 : Path, W' ((c2, d2), ko_q) (p2, q) * ψo p2 =
                  (wo_q * ηo * φq * uY so c2 * wB d2) * (star (ψo p2) * ψo p2) := fun ⟨x2, y2⟩ => by
                rw [hWkoq_q]; ring
              simp_rw [hStep, ← Finset.mul_sum, hψo, mul_one]
            ext ⟨x1, y1⟩
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            have hMid' : (mediatorBlock W' ko_q q).mulVec ψo = fun q2 => wo_q * ηo * φq * uY so q2.1 * wB q2.2 :=
              funext hMid
            rw [hMid']
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mediatorBlock,
              Fintype.sum_prod_type, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWkq_q]
            simp only [omegaBlockB, Matrix.of_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          rw [hVecQ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hR0p, smul_zero, zero_add,
            Matrix.mulVec_mulVec, hR0, Matrix.one_mulVec]
        rw [hQ_eval] at hR0_vec
        have hOmZ : (omegaBlockB ctx.ω.matrix (1 - s) so).mulVec wB = 0 := by
          ext d; have hd := congrFun hR0_vec d; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd
          exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hzq1) (norm_one_ne_zero hφq)))
            (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hwoq) (norm_one_ne_zero hηo)) (norm_one_ne_zero hφq)))
        have hwBne : wB ≠ 0 := fun h0 => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hwB; exact hd (congrFun h0 d)
        exact typeII_M01_det_ne_zero data (1 - s) so (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wB, hwBne, hOmZ⟩)
    rcases hInL with h0 | h1
    · exact hSub1 l0_h l1_h ηq0 ηq1 ηAq0 ηAq1 ψq0 ψq1 h0 hk0l1.symm hl01.symm hηq0 hηq1 hηAq0 hηAq1
        hψq0 hψq1 hψq01 hPq1 hR0ψ0 hR0ψ1 hSuppQ hWl0q hWl1q hWl0A hWl1A
    · exact hSub1 l1_h l0_h ηq1 ηq0 ηAq1 ηAq0 ψq1 ψq0 h1 hk0l0.symm hl01 hηq1 hηq0 hηAq1 hηAq0
        hψq1 hψq0 (by have hs := congrArg star hψq01; simpa [star_sum, star_mul', mul_comm] using hs) hPq0
        hR0ψ1 hR0ψ0 (fun r h1' h2' h3' => hSuppQ r h1' h3' h2') hWl1q hWl0q hWl1A hWl0A
  · -- **SUBCASE 2: `r a0 b0 ∉ {l0_h, l1_h}`!**
    push_neg at hInL
    have hWm_al : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * (φm * uY t0 c) * vB d * star (ψ a b (x, y)) :=
      fun a b x y c d => by rw [hWm a b x y c d, hvA_eq c]
    by_cases htq : tq = t0
    · subst htq
      exact colHalfMergeB_k0_pairA_sub2_aligned data hW hAuto hg hrInj hSupp hvB hvBp hvBorth hη hψ hP hφm
        hWm_al hRow hRowL0 hRowL1 hqA hmq hmqA hk0l0 hk0l1 hl01 hInL.1 hInL.2 hwB hwBp hwBorth hφq hφqp
        hR0 hV0L hV0R hηq0 hηq1 hηAq0 hηAq1 hLamA hψq0 hψq1 hψq01 hPq0 hPq1 hR0_om_rank1 hR0ψ0 hR0ψ1
        hSuppQ hSuppK0 (fun x y c d => by rw [hWk0q, hvAq_eq]) (fun x y c d => by rw [hWk0A, hvAqp_eq])
        (fun x y c d => by rw [hWl0q, hvAq_eq]) (fun x y c d => by rw [hWl1q, hvAq_eq])
        (fun x y c d => by rw [hWl0A, hvAqp_eq]) (fun x y c d => by rw [hWl1A, hvAqp_eq])
        hk0ne hk01 hNoShared hz00 hz10 hz01 hz11 hG0 hG' hR0g hR1g
    · -- Swap `q ↔ qA`: `vAqp = φqp • uY t0`, `vAq = φq • uY (1 - t0)`, `R0' = V0 * R0`, `V0' = V0ᴴ`!
      have htq1 : tq = 1 - t0 := qubit_eq_one_sub_of_ne htq
      have h1tq : 1 - tq = t0 := by rw [htq1]; rcases qubit_cases t0 with rfl | rfl <;> decide
      have hR0'_cois : (V0 * R0) * (V0 * R0)ᴴ = 1 := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V0, hR0, Matrix.mul_one, hV0R]
      have hV0'_L : (V0ᴴ)ᴴ * V0ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV0R
      have hV0'_R : V0ᴴ * (V0ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV0L
      have hLamA' : ηAq0 * star ηq0 = ηAq1 * star ηq1 := by
        have h := congrArg star hLamA; simpa [star_mul', star_star, mul_comm] using h
      have hR0'_om : (V0 * R0) * ctx.ω.matrix * (V0 * R0)ᴴ = ((2 : ℂ)⁻¹) • Matrix.vecMulVec wB (star wB) := by
        calc (V0 * R0) * ctx.ω.matrix * (V0 * R0)ᴴ
            = V0 * (R0 * ctx.ω.matrix * R0ᴴ) * V0ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = ((2 : ℂ)⁻¹) • (V0 * Matrix.vecMulVec wB (star wB) * V0ᴴ) := by
              rw [hR0_om_rank1]; rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = ((2 : ℂ)⁻¹) • Matrix.vecMulVec wB (star wB) := by
              congr 1; ext d1 d2
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
              have h1 : ∑ j : Qubit, (∑ k : Qubit, V0 d1 k * (wB k * star (wB j))) * star (V0 d2 j) =
                  V0.mulVec wB d1 * star (V0.mulVec wB d2) := by
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
              rw [h1, hV0_wB d1, hV0_wB d2, star_mul']
              calc αV0 * wB d1 * (star αV0 * star (wB d2)) = (αV0 * star αV0) * (wB d1 * star (wB d2)) := by ring
                _ = wB d1 * star (wB d2) := by rw [norm_one_mul_star hαV0, one_mul]
      have hR0'ψ0 : (V0 * R0).mulVec ψq0 = 0 := by rw [← Matrix.mulVec_mulVec, hR0ψ0, Matrix.mulVec_zero]
      have hR0'ψ1 : (V0 * R0).mulVec ψq1 = 0 := by rw [← Matrix.mulVec_mulVec, hR0ψ1, Matrix.mulVec_zero]
      have hV0'R0' : V0ᴴ * (V0 * R0) = R0 := by rw [← Matrix.mul_assoc, hV0L, Matrix.one_mul]
      exact colHalfMergeB_k0_pairA_sub2_aligned data hW hAuto hg hrInj hSupp hvB hvBp hvBorth hη hψ hP hφm
        hWm_al hRow hRowL0 hRowL1 hqA.symm hmqA hmq hk0l0 hk0l1 hl01 hInL.1 hInL.2 hwB hwBp hwBorth hφqp hφq
        hR0'_cois hV0'_L hV0'_R hηAq0 hηAq1 hηq0 hηq1 hLamA' hψq0 hψq1 hψq01 hPq0 hPq1 hR0'_om hR0'ψ0 hR0'ψ1
        (fun row h1 h2 h3 => (hSuppQ row h1 h2 h3).symm)
        (fun c h1 h2 => hSuppK0 c h2 h1)
        (fun x y c d => by rw [hWk0A, hvAqp_eq, h1tq])
        (fun x y c d => by rw [hV0'R0', hWk0q, hvAq_eq, htq1])
        (fun x y c d => by rw [hWl0A, hvAqp_eq, h1tq])
        (fun x y c d => by rw [hWl1A, hvAqp_eq, h1tq])
        (fun x y c d => by rw [hWl0q, hvAq_eq, htq1])
        (fun x y c d => by rw [hWl1q, hvAq_eq, htq1])
        hk0ne hk01 hNoShared hz00 hz10 hz01 hz11 hG0 hG' hR0g hR1g

/-- **Master Disjoint `PairA` Partner Theorem for `ColRayAB4 W m`:**
When a `ColRayAB4 W m` row `r a0 b0` pairs disjointly with `r' ≠ r a0 b0` into `{k0, k1}` (with `hNoShared`),
EITHER `RowRayAB4 W r'` holds OR `RowRayAB4 (localLiftA g * W) k0` ALREADY holds!
(Kills `ColSole`, `ColRayA2`, `ColHalfMergeA k0_h`, `ColHalfMergeB k0_h`; upgrades `ColRayB2` directly to `RowRayAB4 W' k0`.) -/
theorem ab4_disj_pairA_partner_row_or_out
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    -- `ColRayAB4 W m` data:
    {m : Bus} {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ}
    {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1) (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1) (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hmBsplit : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1) (hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1) (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmAsplit : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b)
    -- Disjoint `PairA` at `r a0 b0`:
    {a0 b0 : Qubit} {r' k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φm : ℂ}
    (hr'ne : r' ≠ r a0 b0) (hk01 : k0 ≠ k1)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k c1 c2 x1 x2, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hZorth : z00 * star z01 + z10 * star z11 = 0)
    (hφm : ‖φm‖ = 1) (hvA_eq : ∀ c, vA c = φm * uY t0 c)
    (hG0 : ∀ a c m', g (c, m') (a, r a0 b0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hG' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hR0g : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = r')
    (hR1g : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = r') :
    RowRayAB4 W r' ∨ RowRayAB4 (localLiftA g * W) k0 := by
  -- First find a nonzero column `q` on row `r'` (by unitarity of `W`):
  have hExQ : ∃ q : Bus, mediatorBlock W r' q ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have hU := (ctx.hG_unit W hW).2
    have h1 := congrFun (congrFun hU ((0, 0), r')) ((0, 0), r')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    rw [Fintype.sum_prod_type] at h1
    have h0 : ∑ p : Path, ∑ q : Bus, W ((0, 0), r') (p, q) * star (W ((0, 0), r') (p, q)) = 0 := by
      apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro q _
      have hz := congrFun (congrFun (hAll q) (0, 0)) p; change W ((0, 0), r') (p, q) = 0 at hz
      rw [hz, zero_mul]
    rw [h0] at h1; exact zero_ne_one h1
  obtain ⟨q, hNZq⟩ := hExQ
  -- Compute `frobSq (mediatorBlock (localLiftA g * W) k0 m) = 1`:
  have hWr'm : mediatorBlock W r' m = 0 := by
    apply hSupp r'; intro a1 b1 hEq
    have hne : (a1, b1) ≠ (a0, b0) := fun h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hr'ne hEq
    have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
    have h1 : g (0, k0) (0, r a1 b1) ≠ 0 := by
      rw [← hEq, hG' 0 0 k0, if_pos rfl]
      exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne0 t0)))
    have h2 : g (0, k0) (0, r a0 b0) ≠ 0 := by
      rw [hG0 0 0 k0, if_pos rfl]
      exact mul_ne_zero (huYne0 s) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (huYne0 t0)))
    exact hNoShared a1 b1 a0 b0 hne k0 0 0 0 0 h1 h2
  have hFrobM : frobSq (mediatorBlock (localLiftA g * W) k0 m) = 1 := by
    obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk01 hr'ne hG0 hG' hR0g hR1g
    have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
    refine frobSq_rank1 (η := z00 * η a0 b0 * φm) (by rw [norm_mul, norm_mul, hz00, hη a0 b0, hφm]; norm_num) (huY_self s) hvB (by simpa using hψ a0 b0 a0 b0) ?_
    intro x y c d; change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), r') ((x, y), m) = 0 := fun a' => congrFun (congrFun hWr'm (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWm a0 b0, hvA_eq]
    calc uY s c * z00 * ∑ a', star (uY t0 a') * (η a0 b0 * (φm * uY t0 a') * vB d * star (ψ a0 b0 (x, y)))
        = (∑ a', star (uY t0 a') * uY t0 a') * (z00 * η a0 b0 * φm * uY s c * vB d * star (ψ a0 b0 (x, y))) := by
            simp only [Fin.sum_univ_two]; ring
      _ = _ := by rw [huY_self t0, one_mul]
  have hElim := ab4_disj_elim_sole_rayA2_upgrade_rayB2 data hKer hW hAuto hg hr'ne hk01 hz01 hz11 hG0 hG' hR0g hR1g hFrobM hNZq
  -- Dispatch on all 6 cases of `hAuto q : AutoColRankGe3 W q`:
  rcases hAuto q with hSole | hA2 | hB2 | hAB4 | hHMA | hHMB
  · exact (hElim.1 hSole).elim
  · exact (hElim.2.1 hA2).elim
  · exact Or.inr (hElim.2.2 hB2)
  · left
    obtain ⟨rQ, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppQ, _, _, _, _, _, hRowQ, _⟩ := hAB4
    have hIn : ∃ a b, r' = rQ a b := by by_contra h; push_neg at h; exact hNZq (hSuppQ r' h)
    obtain ⟨a, b, rfl⟩ := hIn; exact hRowQ a b
  · -- `ColHalfMergeA W q`:
    obtain ⟨qB, qA1, k0_h, l0_h, l1_h, wA, wAp, vBq, vBqp, vBAq, L0, V0, η0, η1, ηB0, ηB1, ηA0, ηA1, ψ0, ψ1,
      hqB, hqA1, hqBA1, hk0l0, hk0l1, hl01, hwA, hwAp, hwAorth, hvBq, hvBqp, hvBqorth, hvBAq, hL0, hV0L, hV0R,
      hη0, hη1, hηB0, hηB1, hηA0, hηA1, hψ0, hψ1, hψ01, hL0ψ0, hL0ψ1, hRowL0, hRowL1, hSuppQ, hSuppK0,
      hWk0q, hWk0B, hWl0q, hWl1q, hWl0B, hWl1B, hWl0A, hWl1A, hSignA, hLamB⟩ := hHMA
    have hIn : r' = k0_h ∨ r' = l0_h ∨ r' = l1_h := by
      by_contra h; push_neg at h; exact hNZq (hSuppQ r' h.1 h.2.1 h.2.2).1
    rcases hIn with hEqk0 | rfl | rfl
    · exfalso
      rcases hEqk0 with rfl
      obtain ⟨Fr0, hWr0⟩ := rowRayAB4_ket_eq_of_col (hRow a0 b0) hvA hvB (hη a0 b0)
        (by simpa using hψ a0 b0 a0 b0) (hWm a0 b0)
      have hP0 := colRayAB4_p_eq_quarter data hW hrInj hSupp hvA hvB hη hψ hWm hvBp
        hmBne hvAB hηB hηBorth hWB hmBsplit hvAp hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA a0 b0
      have hψr0_om : ∑ x1 : Path, ∑ x2 : Path, star (ψ a0 b0 x1) * ctx.ω.matrix x1 x2 * ψ a0 b0 x2 ≠ 0 := by
        rw [hP0]; norm_num
      exact colHalfMergeA_k0_pairA_false data hW hg hqB hqA1 hqBA1 hk0l0 hk0l1 hl01 hwA hwAp hwAorth
        hvBq hvBqp hvBqorth hvBAq hL0 hV0L hV0R hη0 hη1 hηB0 hηB1 hηA0 hηA1 hψ0 hψ1 hψ01 hL0ψ0 hL0ψ1
        hSuppQ hSuppK0 hWk0q hWk0B hWl0q hWl1q hWl0B hWl1B hWl0A hWl1A hSignA hLamB
        (by simpa using hψ a0 b0 a0 b0) hψr0_om hWr0 hr'ne hk01 hz00 hz10 hz01 hz11 hG0 hG' hR0g hR1g
    · exact Or.inl hRowL0
    · exact Or.inl hRowL1
  · -- `ColHalfMergeB W q` (`ColHalfMergeA (swapWholeMatrix W) q`):
    obtain ⟨qA, qB1, k0_h, l0_h, l1_h, wB, wBp, vAq, vAqp, vABq, L0s, V0, ηq0, ηq1, ηAq0, ηAq1, ηBq0, ηBq1, ψs0, ψs1,
      hqA, hqB1, hqAB1, hk0l0, hk0l1, hl01, hwB, hwBp, hwBorth, hvAq, hvAqp, hvAqorth, hvABq, hL0s, hV0L, hV0R,
      hηq0, hηq1, hηAq0, hηAq1, hηBq0, hηBq1, hψs0, hψs1, hψs01, hL0sψ0, hL0sψ1, hRowL0s, hRowL1s, hSuppQs, hSuppK0s,
      hWk0qs, hWk0As, hWl0qs, hWl1qs, hWl0As, hWl1As, hWl0Bs, hWl1Bs, hSignB, hLamA⟩ := hHMB
    have hRowL0 : RowRayAB4 W l0_h := rowRayAB4_swap.mp hRowL0s
    have hRowL1 : RowRayAB4 W l1_h := rowRayAB4_swap.mp hRowL1s
    have hSuppQ : ∀ row : Bus, row ≠ k0_h → row ≠ l0_h → row ≠ l1_h →
        mediatorBlock W row q = 0 ∧ mediatorBlock W row qA = 0 := fun row h1 h2 h3 =>
      ⟨by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppQs row h1 h2 h3).1,
       by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppQs row h1 h2 h3).2⟩
    have hIn : k0_h = r' ∨ l0_h = r' ∨ l1_h = r' := by
      by_contra h; push_neg at h; exact hNZq (hSuppQ r' h.1.symm h.2.1.symm h.2.2.symm).1
    rcases hIn with rfl | rfl | rfl
    · exfalso
      let R0 : CMatrix Qubit Path := fun d p => L0s d p.swap
      let ψq0 : Path → ℂ := fun p => ψs0 p.swap
      let ψq1 : Path → ℂ := fun p => ψs1 p.swap
      have hR0 : R0 * R0ᴴ = 1 := by
        ext d1 d2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R0]
        have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => L0s d1 p * star (L0s d2 p))
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hSw.trans (congrFun (congrFun hL0s d1) d2)
      have hψq0 : ∑ p : Path, star (ψq0 p) * ψq0 p = 1 :=
        (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψs0 p) * ψs0 p)).trans hψs0
      have hψq1 : ∑ p : Path, star (ψq1 p) * ψq1 p = 1 :=
        (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψs1 p) * ψs1 p)).trans hψs1
      have hψq01 : ∑ p : Path, star (ψq0 p) * ψq1 p = 0 :=
        (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψs0 p) * ψs1 p)).trans hψs01
      have hR0ψ0 : R0.mulVec ψq0 = 0 := by
        ext d; simp only [Matrix.mulVec, dotProduct, R0, ψq0, Pi.zero_apply]
        have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => L0s d p * ψs0 p)
        simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hL0sψ0 d)
      have hR0ψ1 : R0.mulVec ψq1 = 0 := by
        ext d; simp only [Matrix.mulVec, dotProduct, R0, ψq1, Pi.zero_apply]
        have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => L0s d p * ψs1 p)
        simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hL0sψ1 d)
      have hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qA → mediatorBlock W k0_h c = 0 := fun c h1 h2 => by
        simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppK0s c h1 h2)
      exact colHalfMergeB_k0_pairA_with_ab4_false data hKer hW hAuto hg hrInj hSupp hvA hvB hη hψ hWm hRow
        hvBp hvBorth hmBne hvAB hηB hηBorth hWB hmBsplit hvAp hvAorth hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA
        hRowL0 hRowL1 hqA hqB1 hqAB1 hk0l0 hk0l1 hl01 hwB hwBp hwBorth hvAq hvAqp hvAqorth hvABq
        hR0 hV0L hV0R hηq0 hηq1 hηAq0 hηAq1 hηBq0 hηBq1 hψq0 hψq1 hψq01 hR0ψ0 hR0ψ1 hSuppQ hSuppK0
        (fun x y c d => by simpa [R0] using hWk0qs y x d c)
        (fun x y c d => by
          have h := hWk0As y x d c; change W ((c, d), k0_h) ((x, y), qA) = _ at h
          rw [h]; simp only [Matrix.mul_apply, R0, Prod.swap_prod_mk])
        (fun x y c d => by have h := hWl0qs y x d c; change W ((c, d), l0_h) ((x, y), q) = _ at h; rw [h]; dsimp only [ψq0, Prod.swap]; ring)
        (fun x y c d => by have h := hWl1qs y x d c; change W ((c, d), l1_h) ((x, y), q) = _ at h; rw [h]; dsimp only [ψq1, Prod.swap]; ring)
        (fun x y c d => by have h := hWl0As y x d c; change W ((c, d), l0_h) ((x, y), qA) = _ at h; rw [h]; dsimp only [ψq0, Prod.swap]; ring)
        (fun x y c d => by have h := hWl1As y x d c; change W ((c, d), l1_h) ((x, y), qA) = _ at h; rw [h]; dsimp only [ψq1, Prod.swap]; ring)
        (fun x y c d => by have h := hWl0Bs y x d c; change W ((c, d), l0_h) ((x, y), qB1) = _ at h; rw [h]; dsimp only [ψq0, Prod.swap]; ring)
        (fun x y c d => by have h := hWl1Bs y x d c; change W ((c, d), l1_h) ((x, y), qB1) = _ at h; rw [h]; dsimp only [ψq1, Prod.swap]; ring)
        hSignB hLamA hr'ne hk01 hNoShared hz00 hz10 hz01 hz11 hZorth hφm hvA_eq hG0 hG' hR0g hR1g
    · exact Or.inl hRowL0
    · exact Or.inl hRowL1

end B1TypeIIRankGe3RayAB4Disj3B

end SixBirdsQGGR.Verdict
