import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4SharedStep

/-!
# Diagonal B1 Type II — `ColRayAB4` Shared-Pair Top Dispatch (`RayAB4SharedStepTop`)

Exports `ab4_shared_stepA`: whenever `ColRayAB4 W m` holds (`W ∈ ctx.G`, `AutoStateRankGe3 W`)
and `localLiftA g ∈ ctx.G` pairs two distinct rows `{r a1 b1, r a2 b2}` of `m`'s support into
shared outputs `{k0, k0'}`, `ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m`
holds across ALL 4 topologies (`Open-Open`, `B-Ring`, `A-Ring`, `Closed 4×4`) and ALL 3 pair types
(`same-b`, `same-a`, `diag`) on ALL of `TypeIICell_RankGe3 ctx` (ZERO `PosDef` hypotheses).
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

section B1TypeIIRankGe3RayAB4SharedStepTop

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-- Universal adjoint-alignment lemma for any two distinct output rows `kOut1 ≠ kOut2`
(either the same pair `{k0, k0'}` or a cross-pair `{k0, k1'}`): if every column `q` either
lies in `C` (with aligned `star (η1 q) * η2 q * F(uA q) = σ * F(v0)` and unit `uB q`) OR
contributes `0` (misses `r1`, misses `r2`, has `uY 1` on `r1`, or has `uY 0` on `r2`),
then `v0` aligns to `{uY 0, uY 1}`! -/
private lemma ab4_pair_adj_uY_general
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r1 r1' r2 r2' kOut1 kOut2 : Bus} {s1 s2 : Qubit} {z0 z0' z1 z1' : ℂ}
    {v0 : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hkNe : kOut1 ≠ kOut2) (hz0 : ‖z0‖ = 1) (hz1 : ‖z1‖ = 1)
    (hv0 : ∑ c : Qubit, star (v0 c) * v0 c = 1)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hKet1' : ∀ q : Bus, (mediatorBlock W r1' q).mulVec ψ1 = 0)
    (hKet2' : ∀ q : Bus, (mediatorBlock W r2' q).mulVec ψ2 = 0)
    (hGk1 : ∀ c d x y q,
      (localLiftA g * W) ((c, d), kOut1) ((x, y), q) =
        uY s1 c * z0 * (∑ a, star (uY 0 a) * W ((a, d), r1) ((x, y), q)) +
        uY (1 - s1) c * z0' * (∑ a, star (uY 0 a) * W ((a, d), r1') ((x, y), q)))
    (hGk2 : ∀ c d x y q,
      (localLiftA g * W) ((c, d), kOut2) ((x, y), q) =
        uY s2 c * z1 * (∑ a, star (uY 1 a) * W ((a, d), r2) ((x, y), q)) +
        uY (1 - s2) c * z1' * (∑ a, star (uY 1 a) * W ((a, d), r2') ((x, y), q)))
    (C : Finset Bus) (hC_ne : C.Nonempty)
    (η1 η2 : Bus → ℂ) (uA uB : Bus → Qubit → ℂ) (σ : ℂ) (hσ : σ ≠ 0)
    (hOut : ∀ q : Bus, q ∉ C →
      mediatorBlock W r1 q = 0 ∨ mediatorBlock W r2 q = 0 ∨
      (∃ (η1q : ℂ) (uB1q : Qubit → ℂ), ∀ x y c d, W ((c, d), r1) ((x, y), q) = η1q * uY 1 c * uB1q d * star (ψ1 (x, y))) ∨
      (∃ (η2q : ℂ) (uB2q : Qubit → ℂ), ∀ x y c d, W ((c, d), r2) ((x, y), q) = η2q * uY 0 c * uB2q d * star (ψ2 (x, y))))
    (huBC : ∀ q ∈ C, ∑ d : Qubit, star (uB q d) * uB q d = 1)
    (hWc1 : ∀ q ∈ C, ∀ x y c d, W ((c, d), r1) ((x, y), q) = η1 q * uA q c * uB q d * star (ψ1 (x, y)))
    (hWc2 : ∀ q ∈ C, ∀ x y c d, W ((c, d), r2) ((x, y), q) = η2 q * uA q c * uB q d * star (ψ2 (x, y)))
    (hAlign : ∀ q ∈ C,
      (star (η1 q) * η2 q) *
        (star (∑ a : Qubit, star (uY 0 a) * uA q a) * (∑ a : Qubit, star (uY 1 a) * uA q a)) =
      σ * (star (∑ a : Qubit, star (uY 0 a) * v0 a) * (∑ a : Qubit, star (uY 1 a) * v0 a))) :
    ∃ (t0 : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c : Qubit, v0 c = φ * uY t0 c := by
  set W' : JointMat := localLiftA g * W
  have hAnn := adj_mat_ann_eq data (ctx.hG_mul _ hg _ hW) hkNe
  have hSand : ∑ q : Bus, star ψ1 ⬝ᵥ ((mediatorBlock W' kOut1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kOut2 q).mulVec ψ2 = 0 := by
    have h0 : star ψ1 ⬝ᵥ (∑ q : Bus, (mediatorBlock W' kOut1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kOut2 q).mulVec ψ2 = 0 := by
      rw [hAnn, Matrix.zero_mulVec, dotProduct_zero]
    rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
  have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ), star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hMul1 : ∀ (q : Bus) (c d : Qubit),
      (mediatorBlock W' kOut1 q).mulVec ψ1 (c, d) =
        uY s1 c * z0 * ∑ a : Qubit, star (uY 0 a) * (mediatorBlock W r1 q).mulVec ψ1 (a, d) := fun q c d => by
    simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
    have hZ' : ∀ a : Qubit, ∑ x : Qubit, ∑ y : Qubit, W ((a, d), r1') ((x, y), q) * ψ1 (x, y) = 0 := fun a => by
      simpa [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type] using congrFun (hKet1' q) (a, d)
    have hStep : ∀ x y : Qubit, W' ((c, d), kOut1) ((x, y), q) * ψ1 (x, y) =
        uY s1 c * z0 * (∑ a, star (uY 0 a) * (W ((a, d), r1) ((x, y), q) * ψ1 (x, y))) +
        uY (1 - s1) c * z0' * (∑ a, star (uY 0 a) * (W ((a, d), r1') ((x, y), q) * ψ1 (x, y))) := fun x y => by
      rw [hGk1 c d x y q]; simp only [Fin.sum_univ_two]; ring
    simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ x : Qubit, ∑ y : Qubit, ∑ a : Qubit, star (uY 0 a) * (W ((a, d), r1') ((x, y), q) * ψ1 (x, y)) = 0 := by
      simp only [Fin.sum_univ_two]
      have h0 := hZ' 0; have h1 := hZ' 1; simp only [Fin.sum_univ_two] at h0 h1
      linear_combination star (uY 0 0) * h0 + star (uY 0 1) * h1
    rw [h2, mul_zero, add_zero]
    simp only [Fin.sum_univ_two]; ring
  have hMul2 : ∀ (q : Bus) (c d : Qubit),
      (mediatorBlock W' kOut2 q).mulVec ψ2 (c, d) =
        uY s2 c * z1 * ∑ a : Qubit, star (uY 1 a) * (mediatorBlock W r2 q).mulVec ψ2 (a, d) := fun q c d => by
    simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
    have hZ' : ∀ a : Qubit, ∑ x : Qubit, ∑ y : Qubit, W ((a, d), r2') ((x, y), q) * ψ2 (x, y) = 0 := fun a => by
      simpa [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type] using congrFun (hKet2' q) (a, d)
    have hStep : ∀ x y : Qubit, W' ((c, d), kOut2) ((x, y), q) * ψ2 (x, y) =
        uY s2 c * z1 * (∑ a, star (uY 1 a) * (W ((a, d), r2) ((x, y), q) * ψ2 (x, y))) +
        uY (1 - s2) c * z1' * (∑ a, star (uY 1 a) * (W ((a, d), r2') ((x, y), q) * ψ2 (x, y))) := fun x y => by
      rw [hGk2 c d x y q]; simp only [Fin.sum_univ_two]; ring
    simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ x : Qubit, ∑ y : Qubit, ∑ a : Qubit, star (uY 1 a) * (W ((a, d), r2') ((x, y), q) * ψ2 (x, y)) = 0 := by
      simp only [Fin.sum_univ_two]
      have h0 := hZ' 0; have h1 := hZ' 1; simp only [Fin.sum_univ_two] at h0 h1
      linear_combination star (uY 1 0) * h0 + star (uY 1 1) * h1
    rw [h2, mul_zero, add_zero]
    simp only [Fin.sum_univ_two]; ring
  have hSub : ∑ q : Bus, star ψ1 ⬝ᵥ ((mediatorBlock W' kOut1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kOut2 q).mulVec ψ2 =
      ∑ q ∈ C, star ψ1 ⬝ᵥ ((mediatorBlock W' kOut1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kOut2 q).mulVec ψ2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hNot => ?_).symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
    rcases hOut q hNot with hZ1 | hZ2 | ⟨η1q, uB1q, hq1⟩ | ⟨η2q, uB2q, hq2⟩
    · have h0 : (mediatorBlock W' kOut1 q).mulVec ψ1 = 0 := by
        ext ⟨c, d⟩; rw [hMul1 q c d, hZ1, Matrix.zero_mulVec]; simp
      rw [h0, star_zero, zero_dotProduct]
    · have h0 : (mediatorBlock W' kOut2 q).mulVec ψ2 = 0 := by
        ext ⟨c, d⟩; rw [hMul2 q c d, hZ2, Matrix.zero_mulVec]; simp
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]
    · have h0 : (mediatorBlock W' kOut1 q).mulVec ψ1 = 0 := by
        ext ⟨c, d⟩; rw [hMul1 q c d]
        have h01 : ∑ a : Qubit, star (uY 0 a) * uY 1 a = 0 := by simpa [show (0 : Qubit) ≠ 1 by decide] using uY_orth 0 1
        have hR : ∀ a, (mediatorBlock W r1 q).mulVec ψ1 (a, d) = η1q * uY 1 a * uB1q d := fun a => by
          simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
          simp_rw [hq1]; calc _ = (η1q * uY 1 a * uB1q d) * ∑ p : Path, star (ψ1 p) * ψ1 p := by
                rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            _ = _ := by rw [hψ1, mul_one]
        simp_rw [hR]
        have hS : ∑ a : Qubit, star (uY 0 a) * (η1q * uY 1 a * uB1q d) = (η1q * uB1q d) * ∑ a, star (uY 0 a) * uY 1 a := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, h01, mul_zero, mul_zero]; rfl
      rw [h0, star_zero, zero_dotProduct]
    · have h0 : (mediatorBlock W' kOut2 q).mulVec ψ2 = 0 := by
        ext ⟨c, d⟩; rw [hMul2 q c d]
        have h10 : ∑ a : Qubit, star (uY 1 a) * uY 0 a = 0 := by simpa [show (1 : Qubit) ≠ 0 by decide] using uY_orth 1 0
        have hR : ∀ a, (mediatorBlock W r2 q).mulVec ψ2 (a, d) = η2q * uY 0 a * uB2q d := fun a => by
          simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
          simp_rw [hq2]; calc _ = (η2q * uY 0 a * uB2q d) * ∑ p : Path, star (ψ2 p) * ψ2 p := by
                rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            _ = _ := by rw [hψ2, mul_one]
        simp_rw [hR]
        have hS : ∑ a : Qubit, star (uY 1 a) * (η2q * uY 0 a * uB2q d) = (η2q * uB2q d) * ∑ a, star (uY 1 a) * uY 0 a := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, h10, mul_zero, mul_zero]; rfl
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]
  rw [hSub] at hSand
  let F0 : ℂ := star (∑ a : Qubit, star (uY 0 a) * v0 a) * (∑ a : Qubit, star (uY 1 a) * v0 a)
  have hTermC : ∀ q ∈ C,
      star ψ1 ⬝ᵥ ((mediatorBlock W' kOut1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' kOut2 q).mulVec ψ2 =
        (star z0 * z1 * σ * F0) * (star (uB q) ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec (uB q)) := fun q hq => by
    have hV1 : ∀ c d, (mediatorBlock W' kOut1 q).mulVec ψ1 (c, d) =
        uY s1 c * z0 * η1 q * (∑ a, star (uY 0 a) * uA q a) * uB q d := fun c d => by
      rw [hMul1 q c d]
      have hR : ∀ a, (mediatorBlock W r1 q).mulVec ψ1 (a, d) = η1 q * uA q a * uB q d := fun a => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
        simp_rw [hWc1 q hq]; calc _ = (η1 q * uA q a * uB q d) * ∑ p : Path, star (ψ1 p) * ψ1 p := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = _ := by rw [hψ1, mul_one]
      simp_rw [hR]; simp only [Fin.sum_univ_two]; ring
    have hV2 : ∀ c d, (mediatorBlock W' kOut2 q).mulVec ψ2 (c, d) =
        uY s2 c * z1 * η2 q * (∑ a, star (uY 1 a) * uA q a) * uB q d := fun c d => by
      rw [hMul2 q c d]
      have hR : ∀ a, (mediatorBlock W r2 q).mulVec ψ2 (a, d) = η2 q * uA q a * uB q d := fun a => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock, Fintype.sum_prod_type]
        simp_rw [hWc2 q hq]; calc _ = (η2 q * uA q a * uB q d) * ∑ p : Path, star (ψ2 p) * ψ2 p := by
              rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = _ := by rw [hψ2, mul_one]
      simp_rw [hR]; simp only [Fin.sum_univ_two]; ring
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hV1]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hV2, omegaBlockB, Matrix.of_apply, Fin.sum_univ_two, star_mul']
    have hAl := hAlign q hq; dsimp only [F0]
    simp only [Fin.sum_univ_two] at hAl
    linear_combination (star z0 * z1 *
      (star (uB q 0) * ((star (uY s1 0) * ctx.ω.matrix (0, 0) (0, 0) * uY s2 0 +
          star (uY s1 0) * ctx.ω.matrix (0, 0) (1, 0) * uY s2 1 +
          (star (uY s1 1) * ctx.ω.matrix (1, 0) (0, 0) * uY s2 0 +
           star (uY s1 1) * ctx.ω.matrix (1, 0) (1, 0) * uY s2 1)) * uB q 0 +
        (star (uY s1 0) * ctx.ω.matrix (0, 0) (0, 1) * uY s2 0 +
          star (uY s1 0) * ctx.ω.matrix (0, 0) (1, 1) * uY s2 1 +
          (star (uY s1 1) * ctx.ω.matrix (1, 0) (0, 1) * uY s2 0 +
           star (uY s1 1) * ctx.ω.matrix (1, 0) (1, 1) * uY s2 1)) * uB q 1) +
      star (uB q 1) * ((star (uY s1 0) * ctx.ω.matrix (0, 1) (0, 0) * uY s2 0 +
          star (uY s1 0) * ctx.ω.matrix (0, 1) (1, 0) * uY s2 1 +
          (star (uY s1 1) * ctx.ω.matrix (1, 1) (0, 0) * uY s2 0 +
           star (uY s1 1) * ctx.ω.matrix (1, 1) (1, 0) * uY s2 1)) * uB q 0 +
        (star (uY s1 0) * ctx.ω.matrix (0, 1) (0, 1) * uY s2 0 +
          star (uY s1 0) * ctx.ω.matrix (0, 1) (1, 1) * uY s2 1 +
          (star (uY s1 1) * ctx.ω.matrix (1, 1) (0, 1) * uY s2 0 +
           star (uY s1 1) * ctx.ω.matrix (1, 1) (1, 1) * uY s2 1)) * uB q 1))) * hAl
  rw [Finset.sum_congr rfl hTermC, ← Finset.mul_sum] at hSand
  have hSumPos : 0 < (∑ q ∈ C, star (uB q) ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec (uB q)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos (fun q hq => ?_) hC_ne
    obtain ⟨d0, hd0⟩ := unit_vec_ne_zero (huBC q hq)
    have hne : uB q ≠ 0 := fun h0 => hd0 (congrFun h0 d0)
    by_cases hs : s1 = s2
    · subst hs
      have hEq : omegaBlockB ctx.ω.matrix s1 s1 = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
        ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s1 d1 d2
      have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := uB q) hne
      rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [(Complex.pos_iff.mp hPos).1]
    · exact typeII_M01_quad_re_pos data s1 s2 hne
  have hSumNe : ∑ q ∈ C, star (uB q) ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec (uB q) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at hSumPos; linarith
  have hF0_zero : F0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hSand).resolve_right hSumNe)).resolve_left
      (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz0)) (norm_one_ne_zero hz1)) hσ)
  exact uY_align_of_orth hv0 (t := 0) (by
    rcases mul_eq_zero.mp hF0_zero with h0 | h1
    · exact Or.inl (star_eq_zero.mp h0)
    · exact Or.inr (by simpa using h1))

/-- **Master `ColRayAB4` Shared-Pair Alice Step (`ab4_shared_stepA`):**
Whenever `ColRayAB4 W m` holds (`W ∈ ctx.G`, `AutoStateRankGe3 W`) and `localLiftA g ∈ ctx.G`
maps two distinct rows `{r a1 b1, r a2 b2}` of `m`'s support into a shared output row `k0`,
`ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m` holds unconditionally
across ALL 4 topologies and ALL 3 pair types on `TypeIICell_RankGe3 ctx`! -/
theorem ab4_shared_stepA
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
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
    {a1 b1 a2 b2 : Qubit} (hne12 : (a1, b1) ≠ (a2, b2))
    {kHit : Bus} {c1 c2 x1 x2 : Qubit}
    (hG1nz : g (c1, kHit) (x1, r a1 b1) ≠ 0) (hG2nz : g (c2, kHit) (x2, r a2 b2) ≠ 0) :
    ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m := by
  have hUnitW := ctx.hG_unit W hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hP : ∀ a b : Qubit, ∑ x1 : Path, ∑ x2 : Path,
      star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹ := fun a b => by
    simpa [one_div] using colRayAB4_p_eq_quarter data hW hrInj hSupp hvA hvB hη hψ hWm hvBp hmBne
      hvAB hηB hηBorth hWB hmBsplit hvAp hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA a b
  obtain ⟨a3, b3, a4, b4, hne31, hne32, hne41, hne42, hne34, hCov, hOut4⟩ :=
    qubit_fin4_pair_exhaust hrInj hne12
  let r1 := r a1 b1; let r2 := r a2 b2; let r3 := r a3 b3; let r4 := r a4 b4
  have hr12 : r1 ≠ r2 := fun h => hne12 (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr13 : r1 ≠ r3 := fun h => hne31.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr14 : r1 ≠ r4 := fun h => hne41.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr23 : r2 ≠ r3 := fun h => hne32.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr24 : r2 ≠ r4 := fun h => hne42.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr34 : r3 ≠ r4 := fun h => hne34 (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hSupp4 : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row m = 0 :=
    fun row h1 h2 h3 h4 => hSupp row (hOut4 row h1 h2 h3 h4)
  -- `r1` is NOT monomial, and its `PairA` partner is `r2`!
  have hNM1 : ¬ IsMonomialCol g r1 := by
    rintro ⟨l, U, _, hUR, hCol⟩
    have hl : kHit = l := by by_contra hne; exact hG1nz (by rw [hCol x1 c1 kHit, if_neg hne])
    rw [hl] at hG2nz
    exact hG2nz (isMonomialCol_row_zero hgUnitR hUR hCol x2 c2 r2 hr12.symm)
  obtain ⟨r', k0, k0', s0, z00, z10, z01, z11, hr'1, hk0ne, hz00, hz10, hz01, hz11, hZorth,
    hColG1, hColG', hRowGk0, hRowGk0'⟩ := ab4_disj_pairA_norm data hg hNM1 0
  have hr'_eq : r' = r2 := by
    have hkHit : kHit = k0 ∨ kHit = k0' := by
      by_contra h; push_neg at h; exact hG1nz (by rw [hColG1 x1 c1 kHit, if_neg h.1, if_neg h.2, mul_zero])
    rcases hkHit with rfl | rfl
    · exact ((hRowGk0 x2 c2 r2 hG2nz).resolve_left hr12.symm).symm
    · exact ((hRowGk0' x2 c2 r2 hG2nz).resolve_left hr12.symm).symm
  subst hr'_eq
  rename_i hColG2
  -- Basic helpers:
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have huY_orth : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY (1 - u) c = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  let F : (Qubit → ℂ) → ℂ := fun v => star (∑ c : Qubit, star (uY 0 c) * v c) * (∑ c : Qubit, star (uY 1 c) * v c)
  have hF_orth : ∀ (u v : Qubit → ℂ), (∑ c, star (u c) * u c = 1) → (∑ c, star (v c) * v c = 1) →
      (∑ c, star (u c) * v c = 0) → F v = -F u := by
    intro u v hu hv huv
    have h0 : ∑ c, uY 0 c * star (uY 1 c) = 0 := by
      have hs := congrArg star (by simpa [show (0 : Qubit) ≠ 1 by decide] using uY_orth 0 1)
      simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs
    have hComp : ∀ c1 c2 : Qubit, u c1 * star (u c2) + v c1 * star (v c2) = if c1 = c2 then 1 else 0 := by
      let U : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then u c else v c
      have hUL : Uᴴ * U = 1 := by
        ext j1 j2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
        rcases qubit_cases j1 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl
        · simpa using hu
        · simpa [show (0 : Qubit) ≠ 1 by decide] using huv
        · have hs := congrArg star huv; simp only [star_sum, star_mul', star_star, star_zero] at hs
          simpa [show (1 : Qubit) ≠ 0 by decide, mul_comm] using hs
        · simpa using hv
      have hUR := mul_eq_one_comm.mp hUL
      intro c1 c2; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply,
        Fin.sum_univ_two] using congrFun (congrFun hUR c1) c2
    have hAdd : F u + F v = 0 := by
      simp only [F, Fin.sum_univ_two, star_add, star_mul', star_star]
      have h00 := hComp 0 0; have h01 := hComp 0 1; have h10 := hComp 1 0; have h11 := hComp 1 1
      simp only [ite_true, ite_false, one_ne_zero, zero_ne_one] at h00 h01 h10 h11
      simp only [Fin.sum_univ_two] at h0
      linear_combination (uY 0 0 * star (uY 1 0)) * h00 + (uY 0 0 * star (uY 1 1)) * h10 +
        (uY 0 1 * star (uY 1 0)) * h01 + (uY 0 1 * star (uY 1 1)) * h11 + h0
    linear_combination hAdd
  have hF_phase : ∀ (u v : Qubit → ℂ) (φ : ℂ), ‖φ‖ = 1 → (∀ c, u c = φ * v c) → F u = F v := by
    intro u v φ hφ hEq; simp only [F, hEq]
    have h0 : ∑ c, star (uY 0 c) * (φ * v c) = φ * ∑ c, star (uY 0 c) * v c := by simp only [Fin.sum_univ_two]; ring
    have h1 : ∑ c, star (uY 1 c) * (φ * v c) = φ * ∑ c, star (uY 1 c) * v c := by simp only [Fin.sum_univ_two]; ring
    rw [h0, h1, star_mul']
    calc _ = (φ * star φ) * (star (∑ c, star (uY 0 c) * v c) * ∑ c, star (uY 1 c) * v c) := by ring
      _ = _ := by rw [norm_one_mul_star hφ, one_mul]
  -- Helper: from `vA ∥ uY t0` AND `vAB a ∥ uY tB`, build `hExN` on `r a b`!
  have hExN_of_align : ∀ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 → (∀ c, vA c = φm * uY t0 c) →
      ∀ (a b : Qubit), (∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB a c = φB * uY tB c) →
      ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
        ∀ x y c d, W ((c, d), r a b) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a b (x, y)) := by
    intro t0 φm hφm hvA_eq a b ⟨tB, φB, hφB, hvAB_eq⟩
    by_cases ht : tB = t0
    · subst ht
      exact ⟨mB a, ηB a b * φB, hmBne a, by simp [hηB, hφB], fun x y c d => by rw [hWB a b, hvAB_eq c]; ring⟩
    · have ht1 : tB = 1 - t0 := qubit_eq_one_sub_of_ne ht
      have hWm_ab : ∀ x y c d, W ((c, d), r a b) ((x, y), m) = (η a b * φm) * uY t0 c * vB d * star (ψ a b (x, y)) :=
        fun x y c d => by rw [hWm a b, hvA_eq c]; ring
      obtain ⟨c1', c2', c3', uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, _, _, _,
        hSuppR, hζ1', hζ2', hζ3', huA1, huA2, huA3, _, _, _, hW1, hW2, hW3, hSp⟩ :=
        rowRayAB4_unpack_at_col (hRow a b) (by simp [hη, hφm]) (huY_self t0) (huY_self (1 - t0)) (huY_orth t0)
          hvB hvBp hvBorth (by simpa using hψ a b a b) hWm_ab
      rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
      · exact ⟨c1', ζ1', hc1m, hζ1', hW1⟩
      · -- `B`-split: `mB a` carries `(uY (1 - t0), vBp)`, so `mB a ∈ {c2', c3'}` and the OTHER has `uY t0`!
        have hNZB : mediatorBlock W (r a b) (mB a) ≠ 0 := by
          intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a b) ((x0, y0), mB a) = 0 at hAt
          rw [hWB a b, hvAB_eq 0] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB))
            (uY_ne_zero tB 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        have hIn : mB a = c1' ∨ mB a = c2' ∨ mB a = c3' := by
          by_contra h; push_neg at h; exact hNZB (hSuppR (mB a) (hmBne a) h.1 h.2.1 h.2.2)
        have hMatchU : ∀ (uA : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (uA c) * uA c = 1) →
            (∀ x y c d, ζ * uA c * vBperp d * star (ψ a b (x, y)) = (ηB a b * φB) * uY (1 - t0) c * vBperp d * star (ψ a b (x, y))) →
            ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, uA c = φ * uY (1 - t0) c := by
          intro uA ζ hζ huA hEq
          obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hS : ∑ c, star (uY t0 c) * (ζ * uA c * vBperp d0 * star (ψ a b (x0, y0))) =
              ∑ c, star (uY t0 c) * ((ηB a b * φB) * uY (1 - t0) c * vBperp d0 * star (ψ a b (x0, y0))) :=
            Finset.sum_congr rfl fun c _ => by rw [hEq x0 y0 c d0]
          have hL : ∑ c, star (uY t0 c) * (ζ * uA c * vBperp d0 * star (ψ a b (x0, y0))) =
              (ζ * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c, star (uY t0 c) * uA c := by simp only [Fin.sum_univ_two]; ring
          have hR : ∑ c, star (uY t0 c) * ((ηB a b * φB) * uY (1 - t0) c * vBperp d0 * star (ψ a b (x0, y0))) = 0 := by
            calc _ = ((ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c, star (uY t0 c) * uY (1 - t0) c := by
                  simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huY_orth t0, mul_zero]
          rw [hL, hR] at hS
          exact unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) huA (huY_orth t0)
            ((mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) hd0) (star_ne_zero.mpr hxy0)))
        rcases hIn with hEq1 | hEq2 | hEq3
        · exfalso
          obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a)
          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hS : ∑ d, star (vBperp d) * W ((c0, d), r a b) ((x0, y0), mB a) =
              ∑ d, star (vBperp d) * W ((c0, d), r a b) ((x0, y0), c1') := Finset.sum_congr rfl fun d _ => by rw [hEq1]
          have hL : ∑ d, star (vBperp d) * W ((c0, d), r a b) ((x0, y0), mB a) = ηB a b * vAB a c0 * star (ψ a b (x0, y0)) := by
            simp_rw [hWB a b]; calc _ = (∑ d, star (vBperp d) * vBperp d) * (ηB a b * vAB a c0 * star (ψ a b (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
              _ = _ := by rw [hvBp, one_mul]
          have hR : ∑ d, star (vBperp d) * W ((c0, d), r a b) ((x0, y0), c1') = 0 := by
            have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
            simp_rw [hW1]; calc _ = (ζ1' * uY (1 - t0) c0 * star (ψ a b (x0, y0))) * ∑ d, star (vBperp d) * vB d := by simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [show ∑ d, star (vBperp d) * vB d = 0 from by rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _, mul_zero]
          rw [hL, hR] at hS; exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) hc0) (star_ne_zero.mpr hxy0) hS
        · obtain ⟨φ2, hφ2, hu2⟩ := hMatchU uA2 ζ2' hζ2' huA2 (fun x y c d => by rw [← hW2, ← hEq2, hWB a b, hvAB_eq c, ht1]; ring)
          have hu3_orth : ∑ c, star (uY (1 - t0) c) * uA3 c = 0 := by
            have h1 : star φ2 * ∑ c, star (uY (1 - t0) c) * uA3 c = 0 := by
              calc _ = ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu2 c, star_mul']; ring
                _ = 0 := h23orth
            exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ2))
          obtain ⟨φ3, hφ3, hu3⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA3 (by simpa [sub_sub_cancel] using huY_orth (1 - t0)) hu3_orth
          exact ⟨c3', ζ3' * φ3, hc3m, by simp [hζ3', hφ3], fun x y c d => by rw [hW3, hu3 c]; ring⟩
        · obtain ⟨φ3, hφ3, hu3⟩ := hMatchU uA3 ζ3' hζ3' huA3 (fun x y c d => by rw [← hW3, ← hEq3, hWB a b, hvAB_eq c, ht1]; ring)
          have hu2_orth : ∑ c, star (uY (1 - t0) c) * uA2 c = 0 := by
            have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
            have h1 : star φ3 * ∑ c, star (uY (1 - t0) c) * uA2 c = 0 := by
              calc _ = ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu3 c, star_mul']; ring
                _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
            exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ3))
          obtain ⟨φ2, hφ2, hu2⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA2 (by simpa [sub_sub_cancel] using huY_orth (1 - t0)) hu2_orth
          exact ⟨c2', ζ2' * φ2, hc2m, by simp [hζ2', hφ2], fun x y c d => by rw [hW2, hu2 c]; ring⟩
  -- Helper: finish directly from `vA ∥ uY t0` AND `vAB a1 ∥ uY` AND `vAB a2 ∥ uY`!
  have hFinish : (∃ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 ∧ ∀ c, vA c = φm * uY t0 c) →
      (∃ (tB1 : Qubit) (φB1 : ℂ), ‖φB1‖ = 1 ∧ ∀ c, vAB a1 c = φB1 * uY tB1 c) →
      (∃ (tB2 : Qubit) (φB2 : ℂ), ‖φB2‖ = 1 ∧ ∀ c, vAB a2 c = φB2 * uY tB2 c) →
      ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m := by
    rintro ⟨t0, φm, hφm, hvA_eq⟩ hAB1 hAB2
    have hvAp_orth : ∑ c, star (uY t0 c) * vAperp c = 0 := by
      have h1 : star φm * ∑ c, star (uY t0 c) * vAperp c = 0 := by
        calc _ = ∑ c, star (vA c) * vAperp c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvA_eq c, star_mul']; ring
          _ = 0 := hvAorth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφm))
    obtain ⟨φp, hφp, hvAp_eq⟩ := unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) hvAp (huY_orth t0) hvAp_orth
    have hExN1 := hExN_of_align t0 φm hφm hvA_eq a1 b1 hAB1
    have hExN2 := hExN_of_align t0 φm hφm hvA_eq a2 b2 hAB2
    rcases qubit_cases t0 with rfl | rfl
    · exact ab4_shared_close_of_aligned_and_n0 data hW hAuto hg hrInj hSupp hvA hvB hη hψ hP hWm hRow
        hvBp hvBorth hmBne hvAB hηB hηBorth hWB hmBsplit hvAp hvAorth hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA
        hne12 hne31 hne32 hne41 hne42 hne34 hCov hk0ne hz00 hz10 hz01 hz11 hZorth hφm hφp hvA_eq hvAp_eq
        hColG1 hColG2 hRowGk0 hRowGk0' hExN1 hExN2
    · -- Swap `k0 ↔ k0'` and `(z00, z01) ↔ (z10, z11)` so `t0 = 1` matches `hColG1, hColG2`!
      have h10 : (1 : Qubit) - 1 = 0 := by decide
      have hZorth' : z10 * star z11 + z00 * star z01 = 0 := by linear_combination hZorth
      have hColG1' : ∀ a c m', g (c, m') (a, r1) = uY s0 c * (if m' = k0' then z10 * star (uY 1 a) else if m' = k0 then z00 * star (uY (1 - 1) a) else 0) :=
        fun a c m' => by rw [hColG1 a c m', h10]; by_cases h1 : m' = k0 <;> by_cases h2 : m' = k0' <;> simp_all
      have hColG2' : ∀ a c m', g (c, m') (a, r2) = uY (1 - s0) c * (if m' = k0' then z11 * star (uY 1 a) else if m' = k0 then z01 * star (uY (1 - 1) a) else 0) :=
        fun a c m' => by rw [hColG2 a c m', h10]; by_cases h1 : m' = k0 <;> by_cases h2 : m' = k0' <;> simp_all
      exact ab4_shared_close_of_aligned_and_n0 data hW hAuto hg hrInj hSupp hvA hvB hη hψ hP hWm hRow
        hvBp hvBorth hmBne hvAB hηB hηBorth hWB hmBsplit hvAp hvAorth hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA
        hne12 hne31 hne32 hne41 hne42 hne34 hCov hk0ne.symm hz10 hz00 hz11 hz01 hZorth' hφm hφp hvA_eq hvAp_eq
        hColG1' hColG2' hRowGk0' hRowGk0 hExN1 hExN2
  -- Helper: ket annihilation on any `r a' b'` for `ψ a b` when `(a', b') ≠ (a, b)`:
  have hRowKetZero : ∀ (a b a' b' : Qubit), (a', b') ≠ (a, b) → ∀ q : Bus, (mediatorBlock W (r a' b') q).mulVec (ψ a b) = 0 := by
    intro a b a' b' hne q
    have hOrth : ∑ p : Path, star (ψ a' b' p) * ψ a b p = 0 := by
      have h0 := hψ a' b' a b; rw [if_neg (fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2))] at h0; exact h0
    obtain ⟨F', hF'⟩ := rowRayAB4_ket_eq_of_col (hRow a' b') hvA hvB (hη a' b') (by simpa using hψ a' b' a' b') (hWm a' b')
    ext ⟨c, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
    have hStep : ∀ p : Path, W ((c, d), r a' b') (p, q) * ψ a b p = F' q (c, d) * (star (ψ a' b' p) * ψ a b p) := fun ⟨x, y⟩ => by
      rw [hF' q x y c d]; ring
    simp_rw [hStep, ← Finset.mul_sum, hOrth, mul_zero]
  -- Helper: pair multiplication formulas for `{k0, k0'}`:
  obtain ⟨hGk0_pair, hGk0'_pair⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
  -- Helper: from `vAp ∥ uY t`, get `vA ∥ uY (1 - t)`:
  have hvA_of_vAp : (∃ (t : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c, vAperp c = φ * uY t c) →
      ∃ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 ∧ ∀ c, vA c = φm * uY t0 c := by
    rintro ⟨t, φ, hφ, hEq⟩
    have hOrth : ∑ c, star (uY t c) * vA c = 0 := by
      have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
      have h1 : star φ * ∑ c, star (uY t c) * vA c = 0 := by
        calc _ = ∑ c, star (vAperp c) * vA c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq c, star_mul']; ring
          _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ))
    obtain ⟨φm, hφm, hvA_eq⟩ := unit_orth_vec_eq_smul (huY_self t) (huY_self (1 - t)) hvA (huY_orth t) hOrth
    exact ⟨1 - t, φm, hφm, hvA_eq⟩
  -- Helper: align any unit `v` from `ab4_disjoint_pairA_align` output `(∑ c, star (uY 0 c) * v c = 0) ∨ (∑ c, star (uY 1 c) * v c = 0)`:
  have hAlignVec : ∀ (v : Qubit → ℂ), (∑ c, star (v c) * v c = 1) →
      ((∑ c, star (uY 0 c) * v c = 0) ∨ (∑ c, star (uY (1 - 0) c) * v c = 0)) →
      ∃ (t : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c, v c = φ * uY t c := fun v hv hOr =>
    uY_align_of_orth hv (t := 0) hOr
  -- =========================================================================
  -- TOPOLOGY DISPATCH: `hmBsplit` (`mB 0 ≠ mB 1` vs `mB 0 = mB 1`)!
  -- =========================================================================
  rcases hmBsplit with ⟨hmBeq, hvABeq⟩ | hDisjB
  · -- `mB 0 = mB 1`: EITHER `Closed 4×4` (`mA 0 = mA 1`) OR `B-Ring` (`mA 0 ≠ mA 1`)!
    rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
    · -- **CASE C: `Closed 4×4` (`mB 0 = mB 1` AND `mA 0 = mA 1`)!**
      obtain ⟨hLamOrMu, mAB, vA4, vB4, ηAB, hmAB_m, hmAB_B, hmAB_A, hSuppAB, hvA4, hvB4, hηAB, hWAB,
        hAB_orthM, hAB_orthB, hAB_orthA, hOrthM, hOrthB, hOrthA⟩ :=
        ab4_closed_4x4_phases data hW hAuto hrInj hSupp hvA hvB hη hψ hP hWm hRow
          hvBp hmBne hvAB hηB hηBorth hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
      have hSuppA : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mA 0) = 0 := by
        have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ _ => hvBA 0) hηA
          (fun a b => by simpa using hψ a b a b)
          (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d)
        exact fun row h1 h2 h3 h4 => hS row (hOut4 row h1 h2 h3 h4)
      have hSuppB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mB 0) = 0 := by
        have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAB 0) (fun _ _ => hvBp) hηB
          (fun a b => by simpa using hψ a b a b)
          (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d)
        exact fun row h1 h2 h3 h4 => hS row (hOut4 row h1 h2 h3 h4)
      have hSuppAB4 : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row mAB = 0 :=
        fun row h1 h2 h3 h4 => hSuppAB row (hOut4 row h1 h2 h3 h4)
      -- Helper: if ANY `r3` or `r4` pairs with an external `r_ext ∉ {r1, r2, r3, r4}`, both `vA` and `vAB 0` align via `ab4_disjoint_pairA_align`!
      have hExtAlign : ∀ (a0 b0 : Qubit) (rExt k1 k1' : Bus) (s1 : Qubit) (w00 w10 w01 w11 : ℂ),
          rExt ≠ r1 → rExt ≠ r2 → rExt ≠ r3 → rExt ≠ r4 → k1 ≠ k1' → ‖w00‖ = 1 → ‖w10‖ = 1 →
          (∀ a c m', g (c, m') (a, r a0 b0) = uY s1 c * (if m' = k1 then w00 * star (uY 0 a) else if m' = k1' then w10 * star (uY (1 - 0) a) else 0)) →
          (∀ a c m', g (c, m') (a, rExt) = uY (1 - s1) c * (if m' = k1 then w01 * star (uY 0 a) else if m' = k1' then w11 * star (uY (1 - 0) a) else 0)) →
          (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = rExt) →
          (∀ a c i', g (c, k1') (a, i') ≠ 0 → i' = r a0 b0 ∨ i' = rExt) →
          ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m := by
        intro a0 b0 rExt k1 k1' s1 w00 w10 w01 w11 h1 h2 h3 h4 hk1 hw00 hw10 hG0 hGe hR0 hR1
        have hrNe : rExt ≠ r a0 b0 := hOut4 rExt h1 h2 h3 h4 a0 b0
        have hAlA := hAlignVec vA hvA (ab4_disjoint_pairA_align data hW hg hrNe hk1 hw00 hw10 (hη a0 b0) hvB
          (by simpa using hψ a0 b0 a0 b0) (hWm a0 b0) (hSupp4 rExt h1 h2 h3 h4) hG0 hGe hR0 hR1)
        have hAlB := hAlignVec (vAB 0) (hvAB 0) (ab4_disjoint_pairA_align data hW hg hrNe hk1 hw00 hw10 (hηB a0 b0) hvBp
          (by simpa using hψ a0 b0 a0 b0) (fun x y c d => by rcases qubit_cases a0 with rfl | rfl; exact hWB 0 b0 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b0 x y c d)
          (hSuppB rExt h1 h2 h3 h4) hG0 hGe hR0 hR1)
        exact hFinish hAlA
          (by rcases qubit_cases a1 with rfl | rfl; exact hAlB; rwa [hvABeq])
          (by rcases qubit_cases a2 with rfl | rfl; exact hAlB; rwa [hvABeq])
      by_cases hM3 : IsMonomialCol g r3
      · by_cases hM4 : IsMonomialCol g r4
        · -- BOTH `r3, r4` `MonoA` → `ab4_closed_4x4_half_mono_both_false`!
          exfalso
          -- First prove `vAB 0 ⊥ vA4` (holds on `r 0 0` whether `A`-split or `B`-split!):
          have hvAB_orth4 : ∑ c : Qubit, star (vAB 0 c) * vA4 c = 0 := by
            by_cases h0 : ∑ c, star (vAB 0 c) * vA4 c = 0
            · exact h0
            · exfalso
              have hvB4_orth : ∑ d, star (vBperp d) * vB4 d = 0 := (mul_eq_zero.mp hAB_orthB).resolve_left h0
              obtain ⟨φ4, hφ4, hvB4_eq⟩ := unit_orth_vec_eq_smul hvBp hvB hvB4 (by
                have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _) hvB4_orth
              have hvA4_orthA : ∑ c, star (vA c) * vA4 c = 0 := by
                have hDot : ∑ d, star (vB d) * vB4 d = φ4 := by
                  calc _ = φ4 * ∑ d, star (vB d) * vB d := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvB4_eq d]; ring
                    _ = φ4 := by rw [hvB, mul_one]
                exact (mul_eq_zero.mp (hDot ▸ hAB_orthM)).resolve_right (norm_one_ne_zero hφ4)
              -- Also `m` (`vA, vB`) and `mB 0` (`vAB 0, vBp`) and `mA 0` (`vAp, vBA 0`): check `ab4_row_two_cols_match` on `(mB 0, mA 0)`:
              have hBA_orth := (ab4_row_two_cols_match (hRow 0 0) (hηB 0 0) (hηA 0 0) (hvAB 0) hvBp (by simpa using hψ 0 0 0 0)
                hvAp (hvBA 0) (by simpa using hψ 0 0 0 0) (hWB 0 0) (hWA 0 0)).2 (hmBneA 0 0)
              rcases mul_eq_zero.mp hBA_orth with hA0 | hB0
              · -- `vAB 0 ⊥ vAp` → `vAB 0 ∥ vA ⊥ vA4`, contradicting `h0`!
                have h1 : ∑ c, star (vAperp c) * vAB 0 c = 0 := by
                  have hs := congrArg star hA0; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
                obtain ⟨φB, _, hEqB⟩ := unit_orth_vec_eq_smul hvAp hvA (hvAB 0) (by
                  have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _) h1
                exact h0 (by calc _ = star φB * ∑ c, star (vA c) * vA4 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEqB c, star_mul']; ring
                  _ = 0 := by rw [hvA4_orthA, mul_zero])
              · -- `vBp ⊥ vBA 0` → `vBA 0 ∥ vB ∥ vB4`, so `hAB_orthA` gives `vAp ⊥ vA4`, hence `vA4 ⊥ vA ∧ vA4 ⊥ vAp` → `False`!
                obtain ⟨φA, hφA, hvBA_eq'⟩ := unit_orth_vec_eq_smul hvBp hvB (hvBA 0) (by
                  have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _) hB0
                have hvA4_orthAp : ∑ c, star (vAperp c) * vA4 c = 0 := by
                  have hDot : ∑ d, star (vBA 0 d) * vB4 d = star φA * φ4 := by
                    calc _ = star φA * φ4 * ∑ d, star (vB d) * vB d := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvBA_eq' d, hvB4_eq d, star_mul']; ring
                      _ = star φA * φ4 := by rw [hvB, mul_one]
                  exact (mul_eq_zero.mp (hDot ▸ hAB_orthA)).resolve_right (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφA)) (norm_one_ne_zero hφ4))
                obtain ⟨φ4', hφ4', hEq4'⟩ := unit_orth_vec_eq_smul hvA hvAp hvA4 hvAorth hvA4_orthA
                have hZero : φ4' * ∑ c, star (vAperp c) * vAperp c = 0 := by
                  calc _ = ∑ c, star (vAperp c) * vA4 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq4' c]; ring
                    _ = 0 := hvA4_orthAp
                rw [hvAp, mul_one] at hZero; exact norm_one_ne_zero hφ4' hZero
          obtain ⟨l3, U3, hU3L, hU3R, hColG3⟩ := hM3
          obtain ⟨l4, U4, hU4L, hU4R, hColG4⟩ := hM4
          have hU4_nz : ∃ c a, U4 c a ≠ 0 := by
            by_contra h; push_neg at h; have h1 := congrFun (congrFun hU4L 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
          obtain ⟨c4, a4', hc4a4⟩ := hU4_nz
          have hl34 : l3 ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 a4' c4 r4 hr34.symm
            exact hc4a4 (by rw [← hColG4 a4' c4 l4, if_pos rfl, ← h]; exact h0)
          have hk0_l3 : k0 ≠ l3 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r1 hr13
            exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              (by rw [← hColG1 0 0 k0, if_pos rfl] at *; exact h ▸ h0)
          have hk0_l4 : k0 ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU4R hColG4 0 0 r1 hr14
            exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              (by rw [← hColG1 0 0 k0, if_pos rfl] at *; exact h ▸ h0)
          have hk0'_l3 : k0' ≠ l3 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r1 hr13
            exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero (1 - 0) 0)))
              (by rw [← hColG1 0 0 k0', if_neg hk0ne.symm, if_pos rfl] at *; exact h ▸ h0)
          have hk0'_l4 : k0' ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU4R hColG4 0 0 r1 hr14
            exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero (1 - 0) 0)))
              (by rw [← hColG1 0 0 k0', if_neg hk0ne.symm, if_pos rfl] at *; exact h ▸ h0)
          let idx : Fin 4 → Qubit × Qubit := ![ (a1, b1), (a2, b2), (a3, b3), (a4, b4) ]
          have hSum4_eq : ∀ f : Qubit → Qubit → ℂ, ∑ i : Fin 4, f (idx i).1 (idx i).2 = ∑ a : Qubit, ∑ b : Qubit, f a b := by
            intro f
            have hInj4 : Function.Injective idx := by
              intro i j h; fin_cases i <;> fin_cases j <;> simp [idx] at h <;>
                first | rfl | exact (hne12 h).elim | exact (hne12.symm h).elim |
                  exact (hne31 h).elim | exact (hne31.symm h).elim | exact (hne32 h).elim | exact (hne32.symm h).elim |
                  exact (hne41 h).elim | exact (hne41.symm h).elim | exact (hne42 h).elim | exact (hne42.symm h).elim |
                  exact (hne34 h).elim | exact (hne34.symm h).elim
            have hSurj4 : Function.Surjective idx := fun ⟨a, b⟩ => by
              rcases hCov a b with h | h | h | h
              · exact ⟨0, h.symm⟩
              · exact ⟨1, h.symm⟩
              · exact ⟨2, h.symm⟩
              · exact ⟨3, h.symm⟩
            calc ∑ i : Fin 4, f (idx i).1 (idx i).2 = ∑ p : Qubit × Qubit, f p.1 p.2 :=
                  Equiv.sum_comp (Equiv.ofBijective idx ⟨hInj4, hSurj4⟩) (fun p : Qubit × Qubit => f p.1 p.2)
              _ = ∑ a : Qubit, ∑ b : Qubit, f a b := Fintype.sum_prod_type _
          have hOrth_m_A : ∑ a : Qubit, ∑ b : Qubit, η a b * star (ηA a b) = 0 := by
            simp only [Fin.sum_univ_two]
            rw [show η 0 0 * star (ηA 0 0) + η 0 1 * star (ηA 0 1) + (η 1 0 * star (ηA 1 0) + η 1 1 * star (ηA 1 1)) =
              (η 0 0 * star (ηA 0 0) + η 1 0 * star (ηA 1 0)) + (η 0 1 * star (ηA 0 1) + η 1 1 * star (ηA 1 1)) by ring,
              hηAorth 0, hηAorth 1, add_zero]
          have hOrth_m_B : ∑ a : Qubit, ∑ b : Qubit, η a b * star (ηB a b) = 0 := by
            simp only [Fin.sum_univ_two, hηBorth 0, hηBorth 1, add_zero]
          have hOrth_A_B : ∑ a : Qubit, ∑ b : Qubit, ηA a b * star (ηB a b) = 0 := by
            have hAnn := (ctx.hAnn W hW (matUnit (mA 0) (mB 0)) (data.hB1 (mA 0) (mB 0) (hmBneA 0 0).symm)).1
            rw [partialTraceRight_mul_matUnit] at hAnn
            have hSub : ∑ row : Bus, mediatorBlock W row (mA 0) * ctx.ω.matrix * (mediatorBlock W row (mB 0))ᴴ =
                ∑ a : Qubit, ∑ b : Qubit, mediatorBlock W (r a b) (mA 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mB 0))ᴴ := by
              have hS4 : ∑ row : Bus, mediatorBlock W row (mA 0) * ctx.ω.matrix * (mediatorBlock W row (mB 0))ᴴ =
                  ∑ row ∈ ({r1, r2, r3, r4} : Finset Bus), mediatorBlock W row (mA 0) * ctx.ω.matrix * (mediatorBlock W row (mB 0))ᴴ := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                rw [hSuppA row hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2, Matrix.zero_mul, Matrix.zero_mul]
              rw [hS4, Finset.sum_insert (by simp [hr12, hr13, hr14]), Finset.sum_insert (by simp [hr23, hr24]),
                Finset.sum_insert (by simp [hr34]), Finset.sum_singleton]
              simpa [Fin.sum_univ_four, idx, r1, r2, r3, r4, add_assoc] using
                hSum4_eq (fun a b => mediatorBlock W (r a b) (mA 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mB 0))ᴴ)
            rw [hSub] at hAnn
            obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero hvAp; obtain ⟨d1', hd1'⟩ := unit_vec_ne_zero (hvBA 0)
            obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero (hvAB 0); obtain ⟨d2', hd2'⟩ := unit_vec_ne_zero hvBp
            have hAt := congrFun (congrFun hAnn (c1', d1')) (c2', d2')
            simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
            have hT : ∀ a b : Qubit, (mediatorBlock W (r a b) (mA 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mB 0))ᴴ) (c1', d1') (c2', d2') =
                (vAperp c1' * vBA 0 d1' * star (vAB 0 c2') * star (vBperp d2') * (4 : ℂ)⁻¹) * (ηA a b * star (ηB a b)) := fun a b => by
              have h1 : ∀ x y c d, W ((c, d), r a b) ((x, y), mA 0) = ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := fun x y c d => by
                rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d
              have h2 : ∀ x y c d, W ((c, d), r a b) ((x, y), mB 0) = ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) := fun x y c d => by
                rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d
              rw [ab4_rank1_matter_term (hP a b) h1 h2]; ring
            simp_rw [hT, ← Finset.mul_sum] at hAt
            exact (mul_eq_zero.mp hAt).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1' hd1')
              (star_ne_zero.mpr hc2')) (star_ne_zero.mpr hd2')) (by norm_num))
          have hStarSym : ∀ (f g : Qubit → Qubit → ℂ), (∑ a, ∑ b, f a b * star (g a b) = 0) →
              ∑ a, ∑ b, g a b * star (f a b) = 0 := fun f g h => by
            have hs := congrArg star h; simp only [star_sum, star_mul', star_star, star_zero] at hs
            rw [← hs]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
          exact ab4_closed_4x4_half_mono_both_false data hW hg
            (hmAne 0).symm (hmBne 0).symm hmAB_m.symm (hmBneA 0 0).symm hmAB_A.symm hmAB_B.symm
            hr12 hk0ne hl34 hk0_l3 hk0_l4 hk0'_l3 hk0'_l4
            hz00 hz01 hz10 hz11 hZorth hvA hvAp hvAorth (hvAB 0) hvA4 hvAB_orth4
            hvB (hvBA 0) hvBp hvB4
            (fun i => hη (idx i).1 (idx i).2) (fun i => hηA (idx i).1 (idx i).2)
            (fun i => hηB (idx i).1 (idx i).2) (fun i => hηAB (idx i).1 (idx i).2)
            (fun k1 k2 hk => by
              fin_cases k1 <;> fin_cases k2 <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
                first | exact (hk rfl).elim |
                  (rw [hSum4_eq (fun a b => _ * star _)]; first
                    | exact hOrth_m_A | exact hOrth_m_B | exact hOrthM | exact hOrth_A_B | exact hOrthA | exact hOrthB
                    | exact hStarSym _ _ hOrth_m_A | exact hStarSym _ _ hOrth_m_B | exact hStarSym _ _ hOrthM
                    | exact hStarSym _ _ hOrth_A_B | exact hStarSym _ _ hOrthA | exact hStarSym _ _ hOrthB))
            (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ a2 b2 a2 b2)
            (by simpa [show ¬(a1 = a2 ∧ b1 = b2) from fun ⟨h1, h2⟩ => hne12 (Prod.ext h1 h2)] using hψ a1 b1 a2 b2)
            (hP a1 b1) (hP a2 b2) (hP a3 b3) (hP a4 b4)
            hColG1 hColG2 hRowGk0 hRowGk0' hU3L hU3R hU4L hU4R hColG3 hColG4
            hSupp4 hSuppA hSuppB hSuppAB4
            ⟨hWm a1 b1, hWm a2 b2, hWm a3 b3, hWm a4 b4⟩
            ⟨fun x y c d => by rcases qubit_cases b1 with rfl | rfl; exact hWA a1 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a1 1 x y c d,
             fun x y c d => by rcases qubit_cases b2 with rfl | rfl; exact hWA a2 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a2 1 x y c d,
             fun x y c d => by rcases qubit_cases b3 with rfl | rfl; exact hWA a3 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a3 1 x y c d,
             fun x y c d => by rcases qubit_cases b4 with rfl | rfl; exact hWA a4 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a4 1 x y c d⟩
            ⟨fun x y c d => by rcases qubit_cases a1 with rfl | rfl; exact hWB 0 b1 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b1 x y c d,
             fun x y c d => by rcases qubit_cases a2 with rfl | rfl; exact hWB 0 b2 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b2 x y c d,
             fun x y c d => by rcases qubit_cases a3 with rfl | rfl; exact hWB 0 b3 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b3 x y c d,
             fun x y c d => by rcases qubit_cases a4 with rfl | rfl; exact hWB 0 b4 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b4 x y c d⟩
            ⟨hWAB a1 b1, hWAB a2 b2, hWAB a3 b3, hWAB a4 b4⟩
        · -- `r3` MonoA, `r4` ¬MonoA: `r4`'s partner `rExt` cannot be `r1, r2` (already paired) or `r3` (MonoA) → `hExtAlign`!
          obtain ⟨rExt, k1, k1', s1, w00, w10, w01, w11, hrE4, hk1ne, hw00, hw10, hw01, _, _, hG4, hGe, hR1, hR1'⟩ :=
            ab4_disj_pairA_norm data hg hM4 0
          have hE1 : rExt ≠ r1 := fun h => by
            subst h; have hnz : g (0, k1) (0, r1) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG1 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
            have h4nz : g (0, k1) (0, r4) ≠ 0 := by rw [hG4 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            rcases hk with rfl | rfl
            · rcases hRowGk0 0 0 r4 h4nz with hEq | hEq; exact hr14 hEq.symm; exact hr24 hEq.symm
            · rcases hRowGk0' 0 0 r4 h4nz with hEq | hEq; exact hr14 hEq.symm; exact hr24 hEq.symm
          have hE2 : rExt ≠ r2 := fun h => by
            subst h; have hnz : g (0, k1) (0, r2) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG2 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
            have h4nz : g (0, k1) (0, r4) ≠ 0 := by rw [hG4 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            rcases hk with rfl | rfl
            · rcases hRowGk0 0 0 r4 h4nz with hEq | hEq; exact hr14 hEq.symm; exact hr24 hEq.symm
            · rcases hRowGk0' 0 0 r4 h4nz with hEq | hEq; exact hr14 hEq.symm; exact hr24 hEq.symm
          have hE3 : rExt ≠ r3 := fun h => by
            subst h; obtain ⟨l3, U3, _, hU3R, hColG3⟩ := hM3
            have hnz : g (0, k1) (0, r3) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            have hk : k1 = l3 := by by_contra hc; exact hnz (by rw [hColG3 0 0 k1, if_neg hc])
            have h4nz : g (0, k1) (0, r4) ≠ 0 := by rw [hG4 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
            rw [hk] at h4nz; exact h4nz (isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r4 hr34.symm)
          exact hExtAlign a4 b4 rExt k1 k1' s1 w00 w10 w01 w11 hE1 hE2 hE3 hrE4 hk1ne hw00 hw10 hG4 hGe hR1 hR1'
      · -- `r3` ¬MonoA: check whether `r3` pairs with `r4` or an external `rExt ∉ {r1, r2, r3, r4}`!
        obtain ⟨rExt, k1, k1', s1, w00, w10, w01, w11, hrE3, hk1ne, hw00, hw10, hw01, hw11, _, hG3, hGe, hR1, hR1'⟩ :=
          ab4_disj_pairA_norm data hg hM3 0
        have hE1 : rExt ≠ r1 := fun h => by
          subst h; have hnz : g (0, k1) (0, r1) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
          have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG1 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
          have h3nz : g (0, k1) (0, r3) ≠ 0 := by rw [hG3 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
          rcases hk with rfl | rfl
          · rcases hRowGk0 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
          · rcases hRowGk0' 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
        have hE2 : rExt ≠ r2 := fun h => by
          subst h; have hnz : g (0, k1) (0, r2) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
          have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG2 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
          have h3nz : g (0, k1) (0, r3) ≠ 0 := by rw [hG3 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
          rcases hk with rfl | rfl
          · rcases hRowGk0 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
          · rcases hRowGk0' 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
        by_cases hE4 : rExt = r4
        · -- `{r3, r4}` paired into `{k1, k1'}` → invoke `closed_4x4_remerge_align`!
          subst hE4
          have hkDisj01 : k0 ≠ k1 ∧ k0 ≠ k1' ∧ k0' ≠ k1 ∧ k0' ≠ k1' := by
            have hDisj : ∀ k ∈ ({k0, k0'} : Finset Bus), k ≠ k1 ∧ k ≠ k1' := fun k hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              refine ⟨fun h => ?_, fun h => ?_⟩
              · subst h; have hnz : g (0, k1) (0, r3) ≠ 0 := by rw [hG3 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
                rcases hk with rfl | rfl
                · rcases hRowGk0 0 0 r3 hnz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
                · rcases hRowGk0' 0 0 r3 hnz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
              · subst h; have hnz : g (0, k1') (0, r3) ≠ 0 := by rw [hG3 0 0 k1', if_neg hk1ne.symm, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw10) (star_ne_zero.mpr (uY_ne_zero (1 - 0) 0)))
                rcases hk with rfl | rfl
                · rcases hRowGk0 0 0 r3 hnz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
                · rcases hRowGk0' 0 0 r3 hnz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
            exact ⟨(hDisj k0 (by simp)).1, (hDisj k0 (by simp)).2, (hDisj k0' (by simp)).1, (hDisj k0' (by simp)).2⟩
          obtain ⟨hGk1_pair, hGk1'_pair⟩ := localLiftA_mul_row_pair g W hk1ne hr34.symm hG3 hGe hR1 hR1'
          let kRow : Qubit → Qubit → Bus := fun a b => if (a, b) = (a1, b1) ∨ (a, b) = (a2, b2) then k0 else k1
          let kRow' : Qubit → Qubit → Bus := fun a b => if (a, b) = (a1, b1) ∨ (a, b) = (a2, b2) then k0' else k1'
          let sRow : Qubit → Qubit → Qubit := fun a b =>
            if (a, b) = (a1, b1) then s0 else if (a, b) = (a2, b2) then 1 - s0 else if (a, b) = (a3, b3) then s1 else 1 - s1
          let z0R : Qubit → Qubit → ℂ := fun a b =>
            if (a, b) = (a1, b1) then z00 else if (a, b) = (a2, b2) then z01 else if (a, b) = (a3, b3) then w00 else w01
          let z1R : Qubit → Qubit → ℂ := fun a b =>
            if (a, b) = (a1, b1) then z10 else if (a, b) = (a2, b2) then z11 else if (a, b) = (a3, b3) then w10 else w11
          have hAl := closed_4x4_remerge_align data hW hAuto hg (hmAne 0) (hmBne 0) hmAB_m (hmBneA 0 0) hmAB_B hmAB_A hrInj
            hvA hvAp hvAorth hvB hvBp hvBorth (hvAB 0) (hvBA 0) hvA4 hvB4
            hη hηA hηB hηAB hηBorth hηAorth hLamOrMu hOrthM hOrthB hOrthA
            hAB_orthM hAB_orthB hAB_orthA hψ hRow hWm
            (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d)
            (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d)
            hWAB (kRow := kRow) (kRow' := kRow') (sRow := sRow) (z0 := z0R) (z1 := z1R)
            (fun x1 y1 x2 y2 => by
              simp only [kRow, kRow']
              split_ifs <;> first | exact hk0ne | exact hkDisj01.2.1 | exact hkDisj01.2.2.1.symm | exact hk1ne)
            (fun a b => by simp only [z0R]; split_ifs <;> assumption)
            (fun a b => by simp only [z1R]; split_ifs <;> assumption)
            (fun a b c d x' y' q => by
              rcases hCov a b with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a1, b1) ∧ kRow a' b' = kRow a1 b1 then
                    z0R a' b' * (∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    z01 * (∑ a'', star (uY 0 a'') * W ((a'', d), r2) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a2, b2)]
                  · simp [kRow, z0R, hne12.symm, r2]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp
                    · exact (hne rfl).elim
                    · simp [kRow, hne31, hne32, hkDisj01.1.symm]
                    · simp [kRow, hne41, hne42, hkDisj01.1.symm]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow, sRow, z0R, ite_true, true_or, hSum]; exact hGk0_pair c d x' y' q
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a2, b2) ∧ kRow a' b' = kRow a2 b2 then
                    z0R a' b' * (∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    z00 * (∑ a'', star (uY 0 a'') * W ((a'', d), r1) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a1, b1)]
                  · simp [kRow, z0R, hne12, r1]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · exact (hne rfl).elim
                    · simp
                    · simp [kRow, hne31, hne32, hkDisj01.1.symm]
                    · simp [kRow, hne41, hne42, hkDisj01.1.symm]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow, sRow, z0R, ite_true, ite_false, or_true, hne12.symm, sub_sub_cancel, hSum]
                rw [hGk0_pair c d x' y' q]; ring
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a3, b3) ∧ kRow a' b' = kRow a3 b3 then
                    z0R a' b' * (∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    w01 * (∑ a'', star (uY 0 a'') * W ((a'', d), r4) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a4, b4)]
                  · simp [kRow, z0R, hne31, hne32, hne41, hne42, hne34.symm, r4]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp [kRow, hne31, hne32, hkDisj01.1]
                    · simp [kRow, hne31, hne32, hkDisj01.1]
                    · simp
                    · exact (hne rfl).elim
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow, sRow, z0R, ite_true, ite_false, hne31, hne32, or_self, hSum]; exact hGk1_pair c d x' y' q
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a4, b4) ∧ kRow a' b' = kRow a4 b4 then
                    z0R a' b' * (∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    w00 * (∑ a'', star (uY 0 a'') * W ((a'', d), r3) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a3, b3)]
                  · simp [kRow, z0R, hne31, hne32, hne41, hne42, hne34, r3]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp [kRow, hne41, hne42, hkDisj01.1]
                    · simp [kRow, hne41, hne42, hkDisj01.1]
                    · exact (hne rfl).elim
                    · simp
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow, sRow, z0R, ite_true, ite_false, hne41, hne42, hne34.symm, or_self, sub_sub_cancel, hSum]
                rw [hGk1_pair c d x' y' q]; ring)
            (fun a b c d x' y' q => by
              rcases hCov a b with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a1, b1) ∧ kRow' a' b' = kRow' a1 b1 then
                    z1R a' b' * (∑ a'', star (uY 1 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    z11 * (∑ a'', star (uY 1 a'') * W ((a'', d), r2) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a2, b2)]
                  · simp [kRow', z1R, hne12.symm, r2]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp
                    · exact (hne rfl).elim
                    · simp [kRow', hne31, hne32, hkDisj01.2.2.2.symm]
                    · simp [kRow', hne41, hne42, hkDisj01.2.2.2.symm]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow', sRow, z1R, ite_true, true_or, hSum]; simpa using hGk0'_pair c d x' y' q
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a2, b2) ∧ kRow' a' b' = kRow' a2 b2 then
                    z1R a' b' * (∑ a'', star (uY 1 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    z10 * (∑ a'', star (uY 1 a'') * W ((a'', d), r1) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a1, b1)]
                  · simp [kRow', z1R, hne12, r1]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · exact (hne rfl).elim
                    · simp
                    · simp [kRow', hne31, hne32, hkDisj01.2.2.2.symm]
                    · simp [kRow', hne41, hne42, hkDisj01.2.2.2.symm]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow', sRow, z1R, ite_true, ite_false, or_true, hne12.symm, sub_sub_cancel, hSum]
                have h0 := hGk0'_pair c d x' y' q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h0; rw [h0]; ring
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a3, b3) ∧ kRow' a' b' = kRow' a3 b3 then
                    z1R a' b' * (∑ a'', star (uY 1 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    w11 * (∑ a'', star (uY 1 a'') * W ((a'', d), r4) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a4, b4)]
                  · simp [kRow', z1R, hne31, hne32, hne41, hne42, hne34.symm, r4]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp [kRow', hne31, hne32, hkDisj01.2.2.2]
                    · simp [kRow', hne31, hne32, hkDisj01.2.2.2]
                    · simp
                    · exact (hne rfl).elim
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow', sRow, z1R, ite_true, ite_false, hne31, hne32, or_self, hSum]; simpa using hGk1'_pair c d x' y' q
              · have hSum : (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a4, b4) ∧ kRow' a' b' = kRow' a4 b4 then
                    z1R a' b' * (∑ a'', star (uY 1 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0) =
                    w10 * (∑ a'', star (uY 1 a'') * W ((a'', d), r3) ((x', y'), q)) := by
                  rw [← Fintype.sum_prod_type, Finset.sum_eq_single (a3, b3)]
                  · simp [kRow', z1R, hne31, hne32, hne41, hne42, hne34, r3]
                  · intro ⟨a', b'⟩ _ hne; rcases hCov a' b' with h0 | h0 | h0 | h0 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
                    · simp [kRow', hne41, hne42, hkDisj01.2.2.2]
                    · simp [kRow', hne41, hne42, hkDisj01.2.2.2]
                    · exact (hne rfl).elim
                    · simp
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                simp only [kRow', sRow, z1R, ite_true, ite_false, hne41, hne42, hne34.symm, or_self, sub_sub_cancel, hSum]
                have h0 := hGk1'_pair c d x' y' q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h0; rw [h0]; ring)
          exact hFinish hAl.1
            (by rcases qubit_cases a1 with rfl | rfl; exact hAl.2; rwa [hvABeq])
            (by rcases qubit_cases a2 with rfl | rfl; exact hAl.2; rwa [hvABeq])
        · exact hExtAlign a3 b3 rExt k1 k1' s1 w00 w10 w01 w11 hE1 hE2 hrE3 hE4 hk1ne hw00 hw10 hG3 hGe hR1 hR1'
    · -- **CASE B: `B-Ring` (`mB 0 = mB 1` AND `mA 0 ≠ mA 1`)!**
      have hLamEq := ab4_b_ring_lambda_eq_one data hW hrInj hSupp hvA hvB hη hψ hP hWm hvBp hmBne
        hvAB hηB hηBorth hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hDisjA hmBneA
      have hSuppB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mB 0) = 0 := by
        have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAB 0) (fun _ _ => hvBp) hηB
          (fun a b => by simpa using hψ a b a b)
          (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d)
        exact fun row h1 h2 h3 h4 => hS row (hOut4 row h1 h2 h3 h4)
      have hWB0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB 0) = ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) :=
        fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d
      -- Helper: `ηB a b * star (η a b)` depends ONLY on `b` (sign `+1` for `b = 0`, `-1` for `b = 1`)!
      have hLamB : ∀ a b : Qubit, ηB a b * star (η a b) = (if b = 0 then 1 else -1) * (ηB 0 0 * star (η 0 0)) := by
        intro a b
        have hEqA : ηB a 0 * star (η a 0) = ηB 0 0 * star (η 0 0) := by rcases qubit_cases a with rfl | rfl; rfl; exact hLamEq.symm
        rcases qubit_cases b with rfl | rfl
        · simpa using hEqA
        · have h := congrArg star (hηBorth a); simp only [star_add, star_mul', star_star, star_zero] at h
          simp only [ite_false, one_ne_zero]; linear_combination h - hEqA
      -- Helper: `star (ηB a1' b1') * ηB a2' b2' = ± (star (η a1' b1') * η a2' b2')` (`+` iff `b1' = b2'`)!
      have hBRatio : ∀ a1' b1' a2' b2' : Qubit,
          star (ηB a1' b1') * ηB a2' b2' = (if b1' = b2' then 1 else -1) * (star (η a1' b1') * η a2' b2') := by
        intro a1' b1' a2' b2'
        have h1 := hLamB a1' b1'; have h2 := hLamB a2' b2'
        have hNormL : (ηB 0 0 * star (η 0 0)) * star (ηB 0 0 * star (η 0 0)) = 1 :=
          norm_one_mul_star (by simp [hηB, hη])
        have hEq : star (ηB a1' b1') * ηB a2' b2' =
            (star (η a1' b1') * η a2' b2') * (star (ηB a1' b1' * star (η a1' b1')) * (ηB a2' b2' * star (η a2' b2'))) := by
          simp only [star_mul', star_star]
          calc _ = (η a1' b1' * star (η a1' b1')) * (η a2' b2' * star (η a2' b2')) * (star (ηB a1' b1') * ηB a2' b2') := by
                rw [norm_one_mul_star (hη a1' b1'), norm_one_mul_star (hη a2' b2')]; ring
            _ = _ := by ring
        rw [hEq, h1, h2]
        rcases qubit_cases b1' with rfl | rfl <;> rcases qubit_cases b2' with rfl | rfl <;>
          simp only [ite_true, ite_false, one_ne_zero, zero_ne_one, star_mul', star_one, star_neg] <;>
          linear_combination (if _ then 1 else -1) * 0 <;> -- cleaned cleanly:
          first
            | (calc _ = (star (η a1' 0) * η a2' 0) * ((ηB 0 0 * star (η 0 0)) * star (ηB 0 0 * star (η 0 0))) := by ring
                _ = _ := by rw [hNormL]; ring)
            | (calc _ = -(star (η a1' 0) * η a2' 1) * ((ηB 0 0 * star (η 0 0)) * star (ηB 0 0 * star (η 0 0))) := by ring
                _ = _ := by rw [hNormL]; ring)
            | (calc _ = -(star (η a1' 1) * η a2' 0) * ((ηB 0 0 * star (η 0 0)) * star (ηB 0 0 * star (η 0 0))) := by ring
                _ = _ := by rw [hNormL]; ring)
            | (calc _ = (star (η a1' 1) * η a2' 1) * ((ηB 0 0 * star (η 0 0)) * star (ηB 0 0 * star (η 0 0))) := by ring
                _ = _ := by rw [hNormL]; ring)
      -- Helper: for ANY 4th column `q4 ∉ {m, mB 0}` with constant ray `(uA4, uB4)` on `R`:
      -- `q4` CANNOT hit 3 rows of `R`; if it hits 2 rows `{rx, ry}` with `b_x = b_y` (or all 4 rows!), `η_x * star ζ_x + η_y * star ζ_y = 0`!
      have hQ4_phases : ∀ (q4 : Bus) (uA4 uB4 : Qubit → ℂ),
          q4 ≠ m → q4 ≠ mB 0 →
          (∑ c, star (uA4 c) * uA4 c = 1) → (∑ d, star (uB4 d) * uB4 d = 1) →
          (∀ a b : Qubit, mediatorBlock W (r a b) q4 = 0 ∨
            ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ * uA4 c * uB4 d * star (ψ a b (x, y))) →
          ∀ (i1 j1 i2 j2 : Qubit) (ζ1 ζ2 : ℂ), (i1, j1) ≠ (i2, j2) → ‖ζ1‖ = 1 → ‖ζ2‖ = 1 →
          (∀ x y c d, W ((c, d), r i1 j1) ((x, y), q4) = ζ1 * uA4 c * uB4 d * star (ψ i1 j1 (x, y))) →
          (∀ x y c d, W ((c, d), r i2 j2) ((x, y), q4) = ζ2 * uA4 c * uB4 d * star (ψ i2 j2 (x, y))) →
          (j1 = j2 → η i1 j1 * star ζ1 + η i2 j2 * star ζ2 = 0) ∧
          (j1 ≠ j2 → (∀ a b, (a, b) ≠ (i1, j1) → (a, b) ≠ (i2, j2) → mediatorBlock W (r a b) q4 = 0) ∨
            (∀ a b, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ * uA4 c * uB4 d * star (ψ a b (x, y)))) := by
        intro q4 uA4 uB4 hqm hqB huA4 huB4 hOn i1 j1 i2 j2 ζ1 ζ2 hne hζ1 hζ2 hWq1 hWq2
        -- Compute `fwd_W(m, q4)` and `fwd_W(mB 0, q4)` over `R`:
        have hFwdSum : ∀ (c0 : Bus) (η0 : Qubit → Qubit → ℂ) (vA0 vB0 : Qubit → ℂ),
            c0 ≠ q4 → (∑ c, star (vA0 c) * vA0 c = 1) → (∑ d, star (vB0 d) * vB0 d = 1) →
            (∀ row, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row c0 = 0) →
            (∀ a b x y c d, W ((c, d), r a b) ((x, y), c0) = η0 a b * vA0 c * vB0 d * star (ψ a b (x, y))) →
            ∀ (ζ : Qubit → Qubit → ℂ),
            (∀ a b, (ζ a b = 0 ∧ mediatorBlock W (r a b) q4 = 0) ∨
              (‖ζ a b‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ a b * uA4 c * uB4 d * star (ψ a b (x, y)))) →
            ∑ a : Qubit, ∑ b : Qubit, η0 a b * star (ζ a b) = 0 := by
          intro c0 η0 vA0 vB0 hc0 hvA0 hvB0 hSupp0 hW0 ζ hζAll
          have hAnn := (ctx.hAnn W hW (matUnit c0 q4) (data.hB1 c0 q4 hc0)).1
          rw [partialTraceRight_mul_matUnit] at hAnn
          have hSub : ∑ row : Bus, mediatorBlock W row c0 * ctx.ω.matrix * (mediatorBlock W row q4)ᴴ =
              ∑ a : Qubit, ∑ b : Qubit, mediatorBlock W (r a b) c0 * ctx.ω.matrix * (mediatorBlock W (r a b) q4)ᴴ := by
            have hS4 : ∑ row : Bus, mediatorBlock W row c0 * ctx.ω.matrix * (mediatorBlock W row q4)ᴴ =
                ∑ row ∈ ({r1, r2, r3, r4} : Finset Bus), mediatorBlock W row c0 * ctx.ω.matrix * (mediatorBlock W row q4)ᴴ := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
              rw [hSupp0 row hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2, Matrix.zero_mul, Matrix.zero_mul]
            rw [hS4, Finset.sum_insert (by simp [hr12, hr13, hr14]), Finset.sum_insert (by simp [hr23, hr24]),
              Finset.sum_insert (by simp [hr34]), Finset.sum_singleton]
            let idx : Fin 4 → Qubit × Qubit := ![ (a1, b1), (a2, b2), (a3, b3), (a4, b4) ]
            have hInj4 : Function.Injective idx := by
              intro i j h; fin_cases i <;> fin_cases j <;> simp [idx] at h <;>
                first | rfl | exact (hne12 h).elim | exact (hne12.symm h).elim |
                  exact (hne31 h).elim | exact (hne31.symm h).elim | exact (hne32 h).elim | exact (hne32.symm h).elim |
                  exact (hne41 h).elim | exact (hne41.symm h).elim | exact (hne42 h).elim | exact (hne42.symm h).elim |
                  exact (hne34 h).elim | exact (hne34.symm h).elim
            have hSurj4 : Function.Surjective idx := fun ⟨a, b⟩ => by
              rcases hCov a b with h | h | h | h
              · exact ⟨0, h.symm⟩
              · exact ⟨1, h.symm⟩
              · exact ⟨2, h.symm⟩
              · exact ⟨3, h.symm⟩
            have hEq := Equiv.sum_comp (Equiv.ofBijective idx ⟨hInj4, hSurj4⟩)
              (fun p : Qubit × Qubit => mediatorBlock W (r p.1 p.2) c0 * ctx.ω.matrix * (mediatorBlock W (r p.1 p.2) q4)ᴴ)
            rw [Fintype.sum_prod_type] at hEq
            simpa [Fin.sum_univ_four, idx, r1, r2, r3, r4, add_assoc] using hEq
          rw [hSub] at hAnn
          obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero hvA0; obtain ⟨d1', hd1'⟩ := unit_vec_ne_zero hvB0
          obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero huA4; obtain ⟨d2', hd2'⟩ := unit_vec_ne_zero huB4
          have hAt := congrFun (congrFun hAnn (c1', d1')) (c2', d2')
          simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
          have hT : ∀ a b : Qubit, (mediatorBlock W (r a b) c0 * ctx.ω.matrix * (mediatorBlock W (r a b) q4)ᴴ) (c1', d1') (c2', d2') =
              (vA0 c1' * vB0 d1' * star (uA4 c2') * star (uB4 d2') * (4 : ℂ)⁻¹) * (η0 a b * star (ζ a b)) := fun a b => by
            rcases hζAll a b with ⟨hZ, hBlock⟩ | ⟨_, hWq⟩
            · rw [hBlock, Matrix.conjTranspose_zero, Matrix.mul_zero, hZ, star_zero, mul_zero, mul_zero]; rfl
            · rw [ab4_rank1_matter_term (hP a b) (hW0 a b) hWq]; ring
          simp_rw [hT, ← Finset.mul_sum] at hAt
          exact (mul_eq_zero.mp hAt).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1' hd1')
            (star_ne_zero.mpr hc2')) (star_ne_zero.mpr hd2')) (by norm_num))
        -- Choose `ζ a b` for all `a, b` via `Classical.choose`:
        let ζ : Qubit → Qubit → ℂ := fun a b =>
          if h : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = z * uA4 c * uB4 d * star (ψ a b (x, y))
          then Classical.choose h else 0
        have hζAll : ∀ a b, (ζ a b = 0 ∧ mediatorBlock W (r a b) q4 = 0) ∨
            (‖ζ a b‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ a b * uA4 c * uB4 d * star (ψ a b (x, y))) := by
          intro a b; by_cases h : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = z * uA4 c * uB4 d * star (ψ a b (x, y))
          · right; simp only [ζ, dif_pos h]; exact Classical.choose_spec h
          · left; refine ⟨by simp [ζ, dif_neg h], (hOn a b).resolve_right h⟩
        have hζEq : ∀ (a b : Qubit) (z : ℂ), ‖z‖ = 1 →
            (∀ x y c d, W ((c, d), r a b) ((x, y), q4) = z * uA4 c * uB4 d * star (ψ a b (x, y))) → ζ a b = z := by
          intro a b z hz hWz
          have hEx : ∃ z' : ℂ, ‖z'‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = z' * uA4 c * uB4 d * star (ψ a b (x, y)) := ⟨z, hz, hWz⟩
          obtain ⟨_, hWch⟩ := Classical.choose_spec hEx
          obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA4; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB4
          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have h1 := (hWch x0 y0 c0 d0).symm.trans (hWz x0 y0 c0 d0)
          have hFac : (Classical.choose hEx - z) * (uA4 c0 * uB4 d0 * star (ψ a b (x0, y0))) = 0 := by linear_combination h1
          have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hxy0)))
          simpa [ζ, dif_pos hEx] using hEq
        have hS_m := hFwdSum m η vA vB hqm.symm hvA hvB hSupp4 hWm ζ hζAll
        have hS_B := hFwdSum (mB 0) ηB (vAB 0) vBperp hqB.symm (hvAB 0) hvBp hSuppB hWB0 ζ hζAll
        -- Express `ηB a b * star (ζ a b) = ± (ηB 0 0 * star (η 0 0)) * (η a b * star (ζ a b))`!
        have hRelB : ∀ a b, ηB a b * star (ζ a b) = (ηB 0 0 * star (η 0 0)) * ((if b = 0 then 1 else -1) * (η a b * star (ζ a b))) := by
          intro a b
          calc ηB a b * star (ζ a b) = (ηB a b * star (η a b)) * (η a b * star (ζ a b)) := by
                calc _ = (η a b * star (η a b)) * (ηB a b * star (ζ a b)) := by rw [norm_one_mul_star (hη a b), one_mul]
                  _ = _ := by ring
            _ = _ := by rw [hLamB a b]; ring
        simp_rw [hRelB, ← Finset.mul_sum] at hS_B
        have hS_B' : ∑ a : Qubit, ∑ b : Qubit, (if b = 0 then 1 else -1) * (η a b * star (ζ a b)) = 0 :=
          (mul_eq_zero.mp hS_B).resolve_left (mul_ne_zero (norm_one_ne_zero (hηB 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0))))
        simp only [Fin.sum_univ_two, ite_true, ite_false, one_ne_zero] at hS_m hS_B'
        have hSumB0 : η 0 0 * star (ζ 0 0) + η 1 0 * star (ζ 1 0) = 0 := by linear_combination (hS_m + hS_B') / 2
        have hSumB1 : η 0 1 * star (ζ 0 1) + η 1 1 * star (ζ 1 1) = 0 := by linear_combination (hS_m - hS_B') / 2
        have hζ1eq : ζ i1 j1 = ζ1 := hζEq i1 j1 ζ1 hζ1 hWq1
        have hζ2eq : ζ i2 j2 = ζ2 := hζEq i2 j2 ζ2 hζ2 hWq2
        refine ⟨fun hj => ?_, fun hj => ?_⟩
        · subst hj
          have hi : i1 ≠ i2 := fun h => hne (Prod.ext h rfl)
          rcases qubit_cases j1 with rfl | rfl <;> rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases i2 with rfl | rfl
          · exact (hi rfl).elim
          · rw [← hζ1eq, ← hζ2eq]; exact hSumB0
          · rw [← hζ1eq, ← hζ2eq]; linear_combination hSumB0
          · exact (hi rfl).elim
          · exact (hi rfl).elim
          · rw [← hζ1eq, ← hζ2eq]; exact hSumB1
          · rw [← hζ1eq, ← hζ2eq]; linear_combination hSumB1
          · exact (hi rfl).elim
        · -- `j1 ≠ j2`: in `hSumB0` (has 1 term from `{i1, i2}`!) and `hSumB1` (has the other!),
          -- Wait: since `ζ i1 j1 = ζ1 ≠ 0` (norm 1!) and `η 0 j1 * star (ζ 0 j1) + η 1 j1 * star (ζ 1 j1) = 0`,
          -- `ζ (1 - i1) j1` MUST ALSO BE NONZERO! Wait: that ALREADY kills the 2-row case too unless `q4` hits ALL 4 rows!!
          -- WAIT A SECOND!! `η 0 j1 * star (ζ 0 j1) + η 1 j1 * star (ζ 1 j1) = 0` AND `ζ i1 j1 ≠ 0` forces `ζ (1 - i1) j1 ≠ 0`,
          -- AND `η 0 j2 * star (ζ 0 j2) + η 1 j2 * star (ζ 1 j2) = 0` AND `ζ i2 j2 ≠ 0` forces `ζ (1 - i2) j2 ≠ 0`!
          -- SO `q4` MUST HIT ALL 4 ROWS WHENEVER `j1 ≠ j2`!! (Even better than `Or`!)
          right; intro a b
          have hNZ : ζ a b ≠ 0 := by
            intro hZ
            have h1 : ζ i1 j1 ≠ 0 := hζ1eq ▸ norm_one_ne_zero hζ1
            have h2 : ζ i2 j2 ≠ 0 := hζ2eq ▸ norm_one_ne_zero hζ2
            have hZeroSum : ∀ j : Qubit, ζ 0 j = 0 → ζ 1 j = 0 := fun j h0 => by
              have hS : η 0 j * star (ζ 0 j) + η 1 j * star (ζ 1 j) = 0 := by rcases qubit_cases j with rfl | rfl; exact hSumB0; exact hSumB1
              rw [h0, star_zero, mul_zero, zero_add] at hS
              exact star_eq_zero.mp ((mul_eq_zero.mp hS).resolve_left (norm_one_ne_zero (hη 1 j)))
            have hZeroSum' : ∀ j : Qubit, ζ 1 j = 0 → ζ 0 j = 0 := fun j h1' => by
              have hS : η 0 j * star (ζ 0 j) + η 1 j * star (ζ 1 j) = 0 := by rcases qubit_cases j with rfl | rfl; exact hSumB0; exact hSumB1
              rw [h1', star_zero, mul_zero, add_zero] at hS
              exact star_eq_zero.mp ((mul_eq_zero.mp hS).resolve_left (norm_one_ne_zero (hη 0 j)))
            have hBothZ : ζ 0 b = 0 ∧ ζ 1 b = 0 := by
              rcases qubit_cases a with rfl | rfl
              · exact ⟨hZ, hZeroSum b hZ⟩
              · exact ⟨hZeroSum' b hZ, hZ⟩
            rcases qubit_cases b with rfl | rfl <;> rcases qubit_cases j1 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl
            · exact (hj rfl).elim
            · rcases qubit_cases i1 with rfl | rfl; exact h1 hBothZ.1; exact h1 hBothZ.2
            · rcases qubit_cases i2 with rfl | rfl; exact h2 hBothZ.1; exact h2 hBothZ.2
            · exact (hj rfl).elim
            · exact (hj rfl).elim
            · rcases qubit_cases i2 with rfl | rfl; exact h2 hBothZ.1; exact h2 hBothZ.2
            · rcases qubit_cases i1 with rfl | rfl; exact h1 hBothZ.1; exact h1 hBothZ.2
            · exact (hj rfl).elim
          rcases hζAll a b with ⟨hZ, _⟩ | ⟨hN, hWq⟩
          · exact (hNZ hZ).elim
          · exact ⟨ζ a b, hN, hWq⟩
      -- Now split `B-Ring` on `b1 = b2` (`same-b`) vs `b1 ≠ b2` (`same-a` or `diag`)!
      by_cases hb12 : b1 = b2
      · -- **SUBCASE B1 (`B-Ring`, `same-b`):** `mA b1` hits `{r1, r2}` and misses `{r3, r4}`!
        have ha12 : a1 ≠ a2 := fun h => hne12 (Prod.ext h hb12)
        -- Step 1: `ab4_shared_pair_diagA_orth` on `(mB 0, mA b1)` gives `vAB 0 ⊥ vAp` → `vAB 0 ∥ vA`!
        have hvAB_orth_Ap : ∑ c, star (vAperp c) * vAB 0 c = 0 :=
          ab4_shared_pair_diagA_orth data hW hg (hmBneA 0 b1) hr12 hk0ne hz00 hz10
            hColG1 hColG2 hRowGk0 hRowGk0' hvBp (hvBA b1) (hηB a1 b1) (hηA a1 b1) (hP a1 b1)
            (hWB0 a1 b1) (hWB0 a2 b2) (hWA a1 b1) (by rw [← hb12]; exact hWA a2 b1)
            (fun row h1 h2 => by
              by_cases h3 : row = r3
              · right; have hb3 : b3 = 1 - b1 := by
                  by_contra hb; have hEq : b3 = b1 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b3 with rfl | rfl <;> first | rfl | exact (hb rfl).elim
                  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases a3 with rfl | rfl <;>
                    first | exact ha12 rfl | exact hne31 (Prod.ext rfl hEq) | exact hne32 (Prod.ext rfl (hEq.trans hb12))
                rw [h3, show r3 = r a3 (1 - b1) by simp [r3, hb3]]; exact hDisjA a3 b1
              by_cases h4 : row = r4
              · right; have hb4 : b4 = 1 - b1 := by
                  by_contra hb; have hEq : b4 = b1 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;> first | rfl | exact (hb rfl).elim
                  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;>
                    first | exact ha12 rfl | exact hne41 (Prod.ext rfl hEq) | exact hne42 (Prod.ext rfl (hEq.trans hb12))
                rw [h4, show r4 = r a4 (1 - b1) by simp [r4, hb4]]; exact hDisjA a4 b1
              exact Or.inl (hSuppB row h1 h2 h3 h4))
        obtain ⟨φAB, hφAB, hvAB_eq_vA⟩ := unit_orth_vec_eq_smul hvAp hvA (hvAB 0) (by
          have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _) hvAB_orth_Ap
        -- Step 2: Unpack `r1`: `m` (`vA, vB`), `mB 0` (`vA, vBp`), `mA b1` (`vAp, vBA b1`), and `q4` (`vAp, uB4`)!
        obtain ⟨c1', c2', c3', uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
          hSuppR1, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
          rowRayAB4_unpack_at_col (hRow a1 b1) (hη a1 b1) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a1 b1 a1 b1) (hWm a1 b1)
        -- Identify the 4th column `q4` on `r1` (the one in `{c1', c2', c3'} \ {mB 0, mA b1}`), with `uAq4 ∥ vAp`!
        have hExQ4 : ∃ (q4 : Bus) (uB4 : Qubit → ℂ) (ζ4_1 : ℂ),
            q4 ≠ m ∧ q4 ≠ mB 0 ∧ q4 ≠ mA b1 ∧ ‖ζ4_1‖ = 1 ∧ (∑ d, star (uB4 d) * uB4 d = 1) ∧
            (∀ q, q ≠ m → q ≠ mB 0 → q ≠ mA b1 → q ≠ q4 → mediatorBlock W r1 q = 0) ∧
            (∀ x y c d, W ((c, d), r1) ((x, y), q4) = ζ4_1 * vAperp c * uB4 d * star (ψ a1 b1 (x, y))) := by
          have hNZB : mediatorBlock W r1 (mB 0) ≠ 0 := by
            intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB 0); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), mB 0) = 0 at hAt
            rw [hWB0 a1 b1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
          have hNZA : mediatorBlock W r1 (mA b1) ≠ 0 := by
            intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero (hvBA b1)
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), mA b1) = 0 at hAt
            rw [hWA a1 b1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηA a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
          have hIn : ∀ q, q ≠ m → mediatorBlock W r1 q ≠ 0 → q = c1' ∨ q = c2' ∨ q = c3' := fun q hqm hnz => by
            by_contra h; push_neg at h; exact hnz (hSuppR1 q hqm h.1 h.2.1 h.2.2)
          have hDot0 : ∀ (q : Bus) (uA uB uA' uB' : Qubit → ℂ) (ξ1 ξ2 : ℂ), ‖ξ1‖ = 1 → ‖ξ2‖ = 1 →
              (∑ c, star (uA c) * uA c = 1) → (∑ d, star (uB d) * uB d = 1) →
              (∀ x y c d, ξ1 * uA c * uB d * star (ψ a1 b1 (x, y)) = ξ2 * uA' c * uB' d * star (ψ a1 b1 (x, y))) →
              ∀ v : Qubit → ℂ, (∑ c, star (v c) * uA' c = 0) → ∑ c, star (v c) * uA c = 0 := by
            intro q uA uB uA' uB' ξ1 ξ2 hξ1 _ huA huB hEq v hv
            obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hS : ∑ c, star (v c) * (ξ1 * uA c * uB d0 * star (ψ a1 b1 (x0, y0))) =
                ∑ c, star (v c) * (ξ2 * uA' c * uB' d0 * star (ψ a1 b1 (x0, y0))) := Finset.sum_congr rfl fun c _ => by rw [hEq x0 y0 c d0]
            have hL : ∑ c, star (v c) * (ξ1 * uA c * uB d0 * star (ψ a1 b1 (x0, y0))) = (ξ1 * uB d0 * star (ψ a1 b1 (x0, y0))) * ∑ c, star (v c) * uA c := by simp only [Fin.sum_univ_two]; ring
            have hR : ∑ c, star (v c) * (ξ2 * uA' c * uB' d0 * star (ψ a1 b1 (x0, y0))) = 0 := by
              calc _ = (ξ2 * uB' d0 * star (ψ a1 b1 (x0, y0))) * ∑ c, star (v c) * uA' c := by simp only [Fin.sum_univ_two]; ring
                _ = 0 := by rw [hv, mul_zero]
            rw [hL, hR] at hS; exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hξ1) hd0) (star_ne_zero.mpr hxy0))
          rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
          · -- `A`-split: `mB 0 = c1'` (since `vAB 0 ∥ vA`), `mA b1 ∈ {c2', c3'}`, `q4` is the other of `{c2', c3'}`!
            have hB1 : mB 0 = c1' := by
              rcases hIn (mB 0) (hmBne 0) hNZB with h | h | h
              · exact h
              · exfalso; have h0 := hDot0 (mB 0) vA vBperp vAperp uB2 (ηB a1 b1 * φAB) ζ2' (by simp [hηB, hφAB]) hζ2' hvA hvBp
                  (fun x y c d => by rw [← hW2, ← h, hWB0 a1 b1, hvAB_eq_vA c]; ring) vA hvAorth
                rw [hvA] at h0; exact one_ne_zero h0
              · exfalso; have h0 := hDot0 (mB 0) vA vBperp vAperp uB3 (ηB a1 b1 * φAB) ζ3' (by simp [hηB, hφAB]) hζ3' hvA hvBp
                  (fun x y c d => by rw [← hW3, ← h, hWB0 a1 b1, hvAB_eq_vA c]; ring) vA hvAorth
                rw [hvA] at h0; exact one_ne_zero h0
            rcases hIn (mA b1) (hmAne b1) hNZA with hA1 | hA2 | hA3
            · exact (hmBneA 0 b1 (hB1.trans hA1.symm)).elim
            · exact ⟨c3', uB3, ζ3', hc3m, hB1 ▸ hc13.symm, hA2 ▸ hc23.symm, hζ3', huB3,
                fun q hqm hqB hqA hq3 => hSuppR1 q hqm (hB1 ▸ hqB) (hA2 ▸ hqA) hq3, hW3⟩
            · exact ⟨c2', uB2, ζ2', hc2m, hB1 ▸ hc12.symm, hA3 ▸ hc23, hζ2', huB2,
                fun q hqm hqB hqA hq2 => hSuppR1 q hqm (hB1 ▸ hqB) hq2 (hA3 ▸ hqA), hW2⟩
          · -- `B`-split: `c1'` has `(vAp, vB)`, `c2', c3'` have `(uA2, vBp)` and `(uA3, vBp)`!
            -- Since `mB 0` has `(vA, vBp)`, `mB 0 ∈ {c2', c3'}` (so that `uA_i ∥ vA`, hence the OTHER has `uA_j ∥ vAp`!).
            -- Thus BOTH `c1'` and the other of `{c2', c3'}` have `uA ∥ vAp`! Whichever isn't `mA b1` is `q4`!
            have hBne1 : mB 0 ≠ c1' := fun h => by
              have h0 := hDot0 (mB 0) vA vBperp vAperp vB (ηB a1 b1 * φAB) ζ1' (by simp [hηB, hφAB]) hζ1' hvA hvBp
                (fun x y c d => by rw [← hW1, ← h, hWB0 a1 b1, hvAB_eq_vA c]; ring) vA hvAorth
              rw [hvA] at h0; exact one_ne_zero h0
            rcases hIn (mB 0) (hmBne 0) hNZB with hB1 | hB2 | hB3
            · exact (hBne1 hB1).elim
            · have hu2_orth : ∑ c, star (vAperp c) * uA2 c = 0 :=
                hDot0 (mB 0) uA2 vBperp vA vBperp ζ2' (ηB a1 b1 * φAB) hζ2' (by simp [hηB, hφAB]) huA2 hvBp
                  (fun x y c d => by rw [← hW2, ← hB2, hWB0 a1 b1, hvAB_eq_vA c]; ring) vAperp (by
                    have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                    rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _)
              obtain ⟨φ2, hφ2, hu2_eq⟩ := unit_orth_vec_eq_smul hvAp hvA huA2 (by
                have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _) hu2_orth
              have hu3_orth : ∑ c, star (vA c) * uA3 c = 0 := by
                have h1 : star φ2 * ∑ c, star (vA c) * uA3 c = 0 := by
                  calc _ = ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu2_eq c, star_mul']; ring
                    _ = 0 := h23orth
                exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ2))
              obtain ⟨φ3, hφ3, hu3_eq⟩ := unit_orth_vec_eq_smul hvA hvAp huA3 hvAorth hu3_orth
              rcases hIn (mA b1) (hmAne b1) hNZA with hA1 | hA2 | hA3
              · exact ⟨c3', vBperp, ζ3' * φ3, hc3m, hB2 ▸ hc23.symm, hA1 ▸ hc13.symm, by simp [hζ3', hφ3], hvBp,
                  fun q hqm hqB hqA hq3 => hSuppR1 q hqm (hA1 ▸ hqA) (hB2 ▸ hqB) hq3, fun x y c d => by rw [hW3, hu3_eq c]; ring⟩
              · exact (hmBneA 0 b1 (hB2.trans hA2.symm)).elim
              · exact ⟨c1', vB, ζ1', hc1m, hB2 ▸ hc12, hA3 ▸ hc13, hζ1', hvB,
                  fun q hqm hqB hqA hq1 => hSuppR1 q hqm hq1 (hB2 ▸ hqB) (hA3 ▸ hqA), hW1⟩
            · have hu3_orth : ∑ c, star (vAperp c) * uA3 c = 0 :=
                hDot0 (mB 0) uA3 vBperp vA vBperp ζ3' (ηB a1 b1 * φAB) hζ3' (by simp [hηB, hφAB]) huA3 hvBp
                  (fun x y c d => by rw [← hW3, ← hB3, hWB0 a1 b1, hvAB_eq_vA c]; ring) vAperp (by
                    have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                    rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _)
              obtain ⟨φ3, hφ3, hu3_eq⟩ := unit_orth_vec_eq_smul hvAp hvA huA3 (by
                have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _) hu3_orth
              have hu2_orth : ∑ c, star (vA c) * uA2 c = 0 := by
                have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                have h1 : star φ3 * ∑ c, star (vA c) * uA2 c = 0 := by
                  calc _ = ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu3_eq c, star_mul']; ring
                    _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
                exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ3))
              obtain ⟨φ2, hφ2, hu2_eq⟩ := unit_orth_vec_eq_smul hvA hvAp huA2 hvAorth hu2_orth
              rcases hIn (mA b1) (hmAne b1) hNZA with hA1 | hA2 | hA3
              · exact ⟨c2', vBperp, ζ2' * φ2, hc2m, hB3 ▸ hc23, hA1 ▸ hc12.symm, by simp [hζ2', hφ2], hvBp,
                  fun q hqm hqB hqA hq2 => hSuppR1 q hqm (hA1 ▸ hqA) hq2 (hB3 ▸ hqB), fun x y c d => by rw [hW2, hu2_eq c]; ring⟩
              · exact ⟨c1', vB, ζ1', hc1m, hB3 ▸ hc13, hA2 ▸ hc12, hζ1', hvB,
                  fun q hqm hqB hqA hq1 => hSuppR1 q hqm hq1 (hA2 ▸ hqA) (hB3 ▸ hqB), hW1⟩
              · exact (hmBneA 0 b1 (hB3.trans hA3.symm)).elim
        obtain ⟨q4, uB4, ζ4_1, hq4m, hq4B, hq4A, hζ4_1, huB4, hSuppR1_4, hWq4_1⟩ := hExQ4
        -- Check whether `q4` hits `r2`! Either way, `ab4_pair_adj_uY_general` yields `vA ∥ uY`!
        have hSig_ne : star (η a1 b1) * η a2 b2 ≠ 0 :=
          mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη a1 b1))) (norm_one_ne_zero (hη a2 b2))
        have hARatio : star (ηA a1 b1) * ηA a2 b2 = -(star (η a1 b1) * η a2 b2) := by
          have hO := hηAorth b1
          have hEq : η a1 b1 * star (ηA a1 b1) + η a2 b2 * star (ηA a2 b2) = 0 := by
            rw [← hb12]; rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
            · exact (ha12 rfl).elim
            · exact hO
            · linear_combination hO
            · exact (ha12 rfl).elim
          have h1 := congrArg (· * (star (η a1 b1) * ηA a2 b2)) hEq; simp only [zero_mul] at h1
          have hA : η a1 b1 * star (ηA a1 b1) * (star (η a1 b1) * ηA a2 b2) = star (ηA a1 b1) * ηA a2 b2 := by
            calc _ = (η a1 b1 * star (η a1 b1)) * (star (ηA a1 b1) * ηA a2 b2) := by ring
              _ = _ := by rw [norm_one_mul_star (hη a1 b1), one_mul]
          have hB : η a2 b2 * star (ηA a2 b2) * (star (η a1 b1) * ηA a2 b2) = star (η a1 b1) * η a2 b2 := by
            calc _ = (ηA a2 b2 * star (ηA a2 b2)) * (star (η a1 b1) * η a2 b2) := by ring
              _ = _ := by rw [norm_one_mul_star (hηA a2 b2), one_mul]
          linear_combination h1 - hA - hB
        have hBRatio12 : star (ηB a1 b1) * ηB a2 b2 = star (η a1 b1) * η a2 b2 := by
          simpa [hb12] using hBRatio a1 b1 a2 b2
        have hvA_al : ∃ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 ∧ ∀ c, vA c = φm * uY t0 c := by
          by_cases hq4_2z : mediatorBlock W r2 q4 = 0
          · -- `q4` misses `r2`: run `ab4_pair_adj_uY_general` with `C = {m, mB 0, mA b1}`!
            let C : Finset Bus := {m, mB 0, mA b1}
            let η1C : Bus → ℂ := fun q => if q = m then η a1 b1 else if q = mB 0 then ηB a1 b1 else ηA a1 b1
            let η2C : Bus → ℂ := fun q => if q = m then η a2 b2 else if q = mB 0 then ηB a2 b2 else ηA a2 b2
            let uAC : Bus → Qubit → ℂ := fun q => if q = m then vA else if q = mB 0 then vAB 0 else vAperp
            let uBC : Bus → Qubit → ℂ := fun q => if q = m then vB else if q = mB 0 then vBperp else vBA b1
            exact ab4_pair_adj_uY_general data hW hg hk0ne hz00 hz11 hvA (by simpa using hψ a1 b1 a1 b1)
              (by simpa using hψ a2 b2 a2 b2) (hRowKetZero a1 b1 a2 b2 hne12.symm) (hRowKetZero a2 b2 a1 b1 hne12)
              hGk0_pair (fun c d x y q => by
                have h := hGk0'_pair c d x y q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h; rw [h]; ring)
              C (by simp [C]) η1C η2C uAC uBC (star (η a1 b1) * η a2 b2) hSig_ne
              (fun q hNot => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                by_cases hq4 : q = q4
                · exact Or.inr (Or.inl (hq4 ▸ hq4_2z))
                · exact Or.inl (hSuppR1_4 q hNot.1 hNot.2.1 hNot.2.2 hq4))
              (fun q hq => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · simpa [uBC] using hvB
                · simpa [uBC, hmBne 0] using hvBp
                · simpa [uBC, hmAne b1, (hmBneA 0 b1).symm] using hvBA b1)
              (fun q hq x y c d => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · simpa [η1C, uAC, uBC] using hWm a1 b1 x y c d
                · simpa [η1C, uAC, uBC, hmBne 0] using hWB0 a1 b1 x y c d
                · simpa [η1C, uAC, uBC, hmAne b1, (hmBneA 0 b1).symm] using hWA a1 b1 x y c d)
              (fun q hq x y c d => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · simpa [η2C, uAC, uBC] using hWm a2 b2 x y c d
                · simpa [η2C, uAC, uBC, hmBne 0] using hWB0 a2 b2 x y c d
                · simpa [η2C, uAC, uBC, hmAne b1, (hmBneA 0 b1).symm, hb12] using hWA a2 b2 x y c d)
              (fun q hq => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl
                · simp [η1C, η2C, uAC]
                · simp only [η1C, η2C, uAC, if_neg (hmBne 0), if_pos rfl]
                  rw [hBRatio12]; exact congrArg ((star (η a1 b1) * η a2 b2) * ·) (hF_phase (vAB 0) vA φAB hφAB hvAB_eq_vA)
                · simp only [η1C, η2C, uAC, if_neg (hmAne b1), if_neg (hmBneA 0 b1).symm]
                  rw [hARatio, show star (∑ a, star (uY 0 a) * vAperp a) * ∑ a, star (uY 1 a) * vAperp a = -F vA from hF_orth vA vAperp hvA hvAp hvAorth]
                  dsimp only [F]; ring)
          · -- `q4` hits `r2`: get constant ray `(vAp, uB4)` on all `R` via `ab4_row_col_const_ray`, then `hQ4_phases` gives opposite ratio!
            have hNZ4_1 : mediatorBlock W r1 q4 ≠ 0 := by
              intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB4
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), q4) = 0 at hAt
              rw [hWq4_1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4_1) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
            obtain ⟨vA4', vB4', hvA4', hvB4', hConst4⟩ := ab4_row_col_const_ray hAuto (hRow a1 b1) hNZ4_1
            have hOn4 : ∀ a b : Qubit, mediatorBlock W (r a b) q4 = 0 ∨
                ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ * vAperp c * uB4 d * star (ψ a b (x, y)) := by
              -- Match `(vA4', vB4')` with `(vAperp, uB4)` on `r1`!
              obtain ⟨η1', ψ1', hη1', hψ1', hW1'⟩ := hConst4 r1 (hRow a1 b1) hNZ4_1
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB4
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hEq0 : ∀ x y c d, η1' * vA4' c * vB4' d * star (ψ1' (x, y)) = ζ4_1 * vAperp c * uB4 d * star (ψ a1 b1 (x, y)) :=
                fun x y c d => (hW1' x y c d).symm.trans (hWq4_1 x y c d)
              have hAt0 := hEq0 x0 y0 c0 d0
              have hRne : ζ4_1 * vAperp c0 * uB4 d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4_1) hc0) hd0) (star_ne_zero.mpr hxy0)
              have hLne : η1' * vA4' c0 * vB4' d0 * star (ψ1' (x0, y0)) ≠ 0 := hAt0.symm ▸ hRne
              have hvA40 : vA4' c0 ≠ 0 := fun h => hLne (by simp [h])
              have hvB40 : vB4' d0 ≠ 0 := fun h => hLne (by simp [h])
              have hψ'0 : ψ1' (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
              have hPA : ∀ c, vA4' c = (vA4' c0 / vAperp c0) * vAperp c := fun c => by
                have h1 := hEq0 x0 y0 c d0
                have hDen : η1' * vB4' d0 * star (ψ1' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1') hvB40) (star_ne_zero.mpr hψ'0)
                have hEq1 : (η1' * vB4' d0 * star (ψ1' (x0, y0))) * (vA4' c * vAperp c0 - vA4' c0 * vAperp c) = 0 := by linear_combination vAperp c0 * h1 - vAperp c * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
              have hPB : ∀ d, vB4' d = (vB4' d0 / uB4 d0) * uB4 d := fun d => by
                have h1 := hEq0 x0 y0 c0 d
                have hDen : η1' * vA4' c0 * star (ψ1' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1') hvA40) (star_ne_zero.mpr hψ'0)
                have hEq1 : (η1' * vA4' c0 * star (ψ1' (x0, y0))) * (vB4' d * uB4 d0 - vB4' d0 * uB4 d) = 0 := by linear_combination uB4 d0 * h1 - uB4 d * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hd0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
              have hNA : ‖vA4' c0 / vAperp c0‖ = 1 := by
                have h1 : ∑ c, star (vA4' c) * vA4' c = (star (vA4' c0 / vAperp c0) * (vA4' c0 / vAperp c0)) * ∑ c, star (vAperp c) * vAperp c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hPA c, star_mul']; ring
                rw [hvA4', hvAp, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vA4' c0 / vAperp c0)]
              have hNB : ‖vB4' d0 / uB4 d0‖ = 1 := by
                have h1 : ∑ d, star (vB4' d) * vB4' d = (star (vB4' d0 / uB4 d0) * (vB4' d0 / uB4 d0)) * ∑ d, star (uB4 d) * uB4 d := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hPB d, star_mul']; ring
                rw [hvB4', huB4, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vB4' d0 / uB4 d0)]
              intro a b
              by_cases hZ : mediatorBlock W (r a b) q4 = 0
              · exact Or.inl hZ
              · right; obtain ⟨ηab, ψab, hηab, hψab, hWab⟩ := hConst4 (r a b) (hRow a b) hZ
                obtain ⟨φψ, hφψ, hψEq⟩ := (ab4_row_two_cols_match (hRow a b) (hη a b) hηab hvA hvB (by simpa using hψ a b a b)
                  hvA4' hvB4' hψab (hWm a b) hWab).1
                refine ⟨ηab * (vA4' c0 / vAperp c0) * (vB4' d0 / uB4 d0) * star φψ,
                  by simp only [norm_mul, norm_star, hηab, hNA, hNB, hφψ, mul_one], fun x y c d => by
                    rw [hWab, hPA c, hPB d, hψEq (x, y), star_mul']; ring⟩
            obtain ⟨ζ4_2, hζ4_2, hWq4_2⟩ := (hOn4 a2 b2).resolve_left hq4_2z
            have hQ4_orth := (hQ4_phases q4 vAperp uB4 hq4m hq4B hvAp huB4 hOn4 a1 b1 a2 b2 ζ4_1 ζ4_2 hne12 hζ4_1 hζ4_2 hWq4_1 hWq4_2).1 hb12
            have hQ4_ratio : star ζ4_1 * ζ4_2 = -(star (η a1 b1) * η a2 b2) := by
              have h1 := congrArg (· * (star (η a1 b1) * ζ4_2)) hQ4_orth; simp only [zero_mul] at h1
              have hA : η a1 b1 * star ζ4_1 * (star (η a1 b1) * ζ4_2) = star ζ4_1 * ζ4_2 := by
                calc _ = (η a1 b1 * star (η a1 b1)) * (star ζ4_1 * ζ4_2) := by ring
                  _ = _ := by rw [norm_one_mul_star (hη a1 b1), one_mul]
              have hB : η a2 b2 * star ζ4_2 * (star (η a1 b1) * ζ4_2) = star (η a1 b1) * η a2 b2 := by
                calc _ = (ζ4_2 * star ζ4_2) * (star (η a1 b1) * η a2 b2) := by ring
                  _ = _ := by rw [norm_one_mul_star hζ4_2, one_mul]
              linear_combination h1 - hA - hB
            let C : Finset Bus := {m, mB 0, mA b1, q4}
            let η1C : Bus → ℂ := fun q => if q = m then η a1 b1 else if q = mB 0 then ηB a1 b1 else if q = mA b1 then ηA a1 b1 else ζ4_1
            let η2C : Bus → ℂ := fun q => if q = m then η a2 b2 else if q = mB 0 then ηB a2 b2 else if q = mA b1 then ηA a2 b2 else ζ4_2
            let uAC : Bus → Qubit → ℂ := fun q => if q = m then vA else if q = mB 0 then vAB 0 else vAperp
            let uBC : Bus → Qubit → ℂ := fun q => if q = m then vB else if q = mB 0 then vBperp else if q = mA b1 then vBA b1 else uB4
            exact ab4_pair_adj_uY_general data hW hg hk0ne hz00 hz11 hvA (by simpa using hψ a1 b1 a1 b1)
              (by simpa using hψ a2 b2 a2 b2) (hRowKetZero a1 b1 a2 b2 hne12.symm) (hRowKetZero a2 b2 a1 b1 hne12)
              hGk0_pair (fun c d x y q => by
                have h := hGk0'_pair c d x y q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h; rw [h]; ring)
              C (by simp [C]) η1C η2C uAC uBC (star (η a1 b1) * η a2 b2) hSig_ne
              (fun q hNot => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                exact Or.inl (hSuppR1_4 q hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2))
              (fun q hq => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · simpa [uBC] using hvB
                · simpa [uBC, hmBne 0] using hvBp
                · simpa [uBC, hmAne b1, (hmBneA 0 b1).symm] using hvBA b1
                · simpa [uBC, hq4m, hq4B, hq4A] using huB4)
              (fun q hq x y c d => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · simpa [η1C, uAC, uBC] using hWm a1 b1 x y c d
                · simpa [η1C, uAC, uBC, hmBne 0] using hWB0 a1 b1 x y c d
                · simpa [η1C, uAC, uBC, hmAne b1, (hmBneA 0 b1).symm] using hWA a1 b1 x y c d
                · simpa [η1C, uAC, uBC, hq4m, hq4B, hq4A] using hWq4_1 x y c d)
              (fun q hq x y c d => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · simpa [η2C, uAC, uBC] using hWm a2 b2 x y c d
                · simpa [η2C, uAC, uBC, hmBne 0] using hWB0 a2 b2 x y c d
                · simpa [η2C, uAC, uBC, hmAne b1, (hmBneA 0 b1).symm, hb12] using hWA a2 b2 x y c d
                · simpa [η2C, uAC, uBC, hq4m, hq4B, hq4A] using hWq4_2 x y c d)
              (fun q hq => by
                simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · simp [η1C, η2C, uAC]
                · simp only [η1C, η2C, uAC, if_neg (hmBne 0), if_pos rfl]
                  rw [hBRatio12]; exact congrArg ((star (η a1 b1) * η a2 b2) * ·) (hF_phase (vAB 0) vA φAB hφAB hvAB_eq_vA)
                · simp only [η1C, η2C, uAC, if_neg (hmAne b1), if_neg (hmBneA 0 b1).symm, if_pos rfl]
                  rw [hARatio, show star (∑ a, star (uY 0 a) * vAperp a) * ∑ a, star (uY 1 a) * vAperp a = -F vA from hF_orth vA vAperp hvA hvAp hvAorth]
                  dsimp only [F]; ring
                · simp only [η1C, η2C, uAC, if_neg hq4m, if_neg hq4B, if_neg hq4A]
                  rw [hQ4_ratio, show star (∑ a, star (uY 0 a) * vAperp a) * ∑ a, star (uY 1 a) * vAperp a = -F vA from hF_orth vA vAperp hvA hvAp hvAorth]
                  dsimp only [F]; ring)
        obtain ⟨t0, φm, hφm, hvA_eq⟩ := hvA_al
        have hvAB_al : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c :=
          ⟨t0, φAB * φm, by simp [hφAB, hφm], fun c => by rw [hvAB_eq_vA c, hvA_eq c]; ring⟩
        exact hFinish ⟨t0, φm, hφm, hvA_eq⟩
          (by rcases qubit_cases a1 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
          (by rcases qubit_cases a2 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
      · -- **SUBCASE B2 (`B-Ring`, `b1 ≠ b2`, i.e., `same-a` or `diag`):**
        -- `mA b1` hits `r1` and misses `r2` → `vAp ∥ uY` → `vA ∥ uY t0` immediately!
        have hMissA1 : mediatorBlock W r2 (mA b1) = 0 := by
          have hb2 : b2 = 1 - b1 := qubit_eq_one_sub_of_ne (Ne.symm hb12)
          rw [show r2 = r a2 (1 - b1) by simp [r2, hb2]]; exact hDisjA a2 b1
        have hvAp_al := hAlignVec vAperp hvAp (ab4_disjoint_pairA_align data hW hg hr12.symm hk0ne hz00 hz10
          (hηA a1 b1) (hvBA b1) (by simpa using hψ a1 b1 a1 b1) (hWA a1 b1) hMissA1 hColG1 hColG2 hRowGk0 hRowGk0')
        obtain ⟨t0, φm, hφm, hvA_eq⟩ := hvA_of_vAp hvAp_al
        obtain ⟨t0p, φp', hφp', hvAp_eq'⟩ := hvAp_al
        have hvAp_orth : ∑ c, star (uY t0 c) * vAperp c = 0 := by
          have h1 : star φm * ∑ c, star (uY t0 c) * vAperp c = 0 := by
            calc _ = ∑ c, star (vA c) * vAperp c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvA_eq c, star_mul']; ring
              _ = 0 := hvAorth
          exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφm))
        obtain ⟨φp, hφp, hvAp_eq⟩ := unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) hvAp (huY_orth t0) hvAp_orth
        -- Now prove `vAB 0 ∥ uY` (or close directly via `False` if `{r3, r4}` has MonoA!)
        -- Unpack `r1` at `m`:
        obtain ⟨c1', c2', c3', uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
          hSuppR1, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
          rowRayAB4_unpack_at_col (hRow a1 b1) (hη a1 b1) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a1 b1 a1 b1) (hWm a1 b1)
        have hNZB : mediatorBlock W r1 (mB 0) ≠ 0 := by
          intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB 0); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), mB 0) = 0 at hAt
          rw [hWB0 a1 b1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
        have hIn1 : ∀ q, q ≠ m → mediatorBlock W r1 q ≠ 0 → q = c1' ∨ q = c2' ∨ q = c3' := fun q hqm hnz => by
          by_contra h; push_neg at h; exact hnz (hSuppR1 q hqm h.1 h.2.1 h.2.2)
        rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
        · -- `A`-split on `r1`: `mB 0 ∈ {c1', c2', c3'}` has `vAB 0 ∥ vA ∨ vAB 0 ∥ vAp`, hence `vAB 0 ∥ uY` immediately!
          have hvAB_al : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c := by
            have hMatchA : ∀ (v : Qubit → ℂ) (uB : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (v c) * v c = 1) →
                (∀ x y c d, ηB a1 b1 * vAB 0 c * vBperp d * star (ψ a1 b1 (x, y)) = ζ * v c * uB d * star (ψ a1 b1 (x, y))) →
                ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, vAB 0 c = φ * v c := by
              intro v uB ζ hζ hv hEq
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hv; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hAt0 := hEq x0 y0 c0 d0
              have hDen : ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hd0) (star_ne_zero.mpr hxy0)
              have hP0 : ∀ c, vAB 0 c = (vAB 0 c0 / v c0) * v c := fun c => by
                have h1 := hEq x0 y0 c d0
                have hSub : (ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0))) * (vAB 0 c * v c0 - vAB 0 c0 * v c) = 0 := by
                  linear_combination v c0 * h1 - v c * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
              have hN0 : ‖vAB 0 c0 / v c0‖ = 1 := by
                have h1 : ∑ c, star (vAB 0 c) * vAB 0 c = (star (vAB 0 c0 / v c0) * (vAB 0 c0 / v c0)) * ∑ c, star (v c) * v c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hP0 c, star_mul']; ring
                rw [hvAB 0, hv, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vAB 0 c0 / v c0)]
              exact ⟨vAB 0 c0 / v c0, hN0, hP0⟩
            rcases hIn1 (mB 0) (hmBne 0) hNZB with h | h | h
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vA vBperp ζ1' hζ1' hvA (fun x y c d => by rw [← hW1, ← h, hWB0 a1 b1])
              exact ⟨t0, φ * φm, by simp [hφ, hφm], fun c => by rw [hEq c, hvA_eq c]; ring⟩
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vAperp uB2 ζ2' hζ2' hvAp (fun x y c d => by rw [← hW2, ← h, hWB0 a1 b1])
              exact ⟨1 - t0, φ * φp, by simp [hφ, hφp], fun c => by rw [hEq c, hvAp_eq c]; ring⟩
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vAperp uB3 ζ3' hζ3' hvAp (fun x y c d => by rw [← hW3, ← h, hWB0 a1 b1])
              exact ⟨1 - t0, φ * φp, by simp [hφ, hφp], fun c => by rw [hEq c, hvAp_eq c]; ring⟩
          exact hFinish ⟨t0, φm, hφm, hvA_eq⟩
            (by rcases qubit_cases a1 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
            (by rcases qubit_cases a2 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
        · -- `B`-split on `r1`: `c1'` has `(vAp, vB)`, `c2', c3'` have `(uA2, vBp)` and `(uA3, vBp)`!
          -- Note `mB 0 ∈ {c2', c3'}`, and let `q4` be the OTHER of `{c2', c3'}` (so `uA4 ⊥ vAB 0`, `uB4 = vBp`, `q4 ≠ m, mB 0, c1'`)!
          have hExQ4 : ∃ (q4 : Bus) (uA4 : Qubit → ℂ) (ζ4_1 : ℂ),
              q4 ≠ m ∧ q4 ≠ mB 0 ∧ q4 ≠ c1' ∧ ‖ζ4_1‖ = 1 ∧ (∑ c, star (uA4 c) * uA4 c = 1) ∧
              (∑ c, star (vAB 0 c) * uA4 c = 0) ∧
              (∀ q, q ≠ m → q ≠ mB 0 → q ≠ c1' → q ≠ q4 → mediatorBlock W r1 q = 0) ∧
              (∀ x y c d, W ((c, d), r1) ((x, y), q4) = ζ4_1 * uA4 c * vBperp d * star (ψ a1 b1 (x, y))) := by
            have hBne1 : mB 0 ≠ c1' := fun h => by
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB 0)
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hS : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), mB 0) = ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), c1') :=
                Finset.sum_congr rfl fun d _ => by rw [h]
              have hL : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), mB 0) = ηB a1 b1 * vAB 0 c0 * star (ψ a1 b1 (x0, y0)) := by
                simp_rw [hWB0 a1 b1]; calc _ = (∑ d, star (vBperp d) * vBperp d) * (ηB a1 b1 * vAB 0 c0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [hvBp, one_mul]
              have hR : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), c1') = 0 := by
                have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simp_rw [hW1]; calc _ = (ζ1' * vAperp c0 * star (ψ a1 b1 (x0, y0))) * ∑ d, star (vBperp d) * vB d := by simp only [Fin.sum_univ_two]; ring
                  _ = 0 := by rw [show ∑ d, star (vBperp d) * vB d = 0 from by rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _, mul_zero]
              rw [hL, hR] at hS; exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) (star_ne_zero.mpr hxy0) hS
            have hMatchU : ∀ (uA : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (uA c) * uA c = 1) →
                (∀ x y c d, ηB a1 b1 * vAB 0 c * vBperp d * star (ψ a1 b1 (x, y)) = ζ * uA c * vBperp d * star (ψ a1 b1 (x, y))) →
                ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, vAB 0 c = φ * uA c := by
              intro uA ζ hζ huA hEq
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hAt0 := hEq x0 y0 c0 d0
              have hDen : ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hd0) (star_ne_zero.mpr hxy0)
              have hP0 : ∀ c, vAB 0 c = (vAB 0 c0 / uA c0) * uA c := fun c => by
                have h1 := hEq x0 y0 c d0
                have hSub : (ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0))) * (vAB 0 c * uA c0 - vAB 0 c0 * uA c) = 0 := by
                  linear_combination uA c0 * h1 - uA c * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
              have hN0 : ‖vAB 0 c0 / uA c0‖ = 1 := by
                have h1 : ∑ c, star (vAB 0 c) * vAB 0 c = (star (vAB 0 c0 / uA c0) * (vAB 0 c0 / uA c0)) * ∑ c, star (uA c) * uA c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hP0 c, star_mul']; ring
                rw [hvAB 0, huA, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vAB 0 c0 / uA c0)]
              exact ⟨vAB 0 c0 / uA c0, hN0, hP0⟩
            rcases hIn1 (mB 0) (hmBne 0) hNZB with h | h | h
            · exact (hBne1 h).elim
            · obtain ⟨φ, _, hEq⟩ := hMatchU uA2 ζ2' hζ2' huA2 (fun x y c d => by rw [← hW2, ← h, hWB0 a1 b1])
              exact ⟨c3', uA3, ζ3', hc3m, h ▸ hc23.symm, hc13.symm, hζ3', huA3,
                by calc _ = star φ * ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq c, star_mul']; ring
                  _ = 0 := by rw [h23orth, mul_zero],
                fun q hqm hqB hq1 hq3 => hSuppR1 q hqm hq1 (h ▸ hqB) hq3, hW3⟩
            · obtain ⟨φ, _, hEq⟩ := hMatchU uA3 ζ3' hζ3' huA3 (fun x y c d => by rw [← hW3, ← h, hWB0 a1 b1])
              have h32 : ∑ c, star (uA3 c) * uA2 c = 0 := by
                have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
              exact ⟨c2', uA2, ζ2', hc2m, h ▸ hc23, hc12.symm, hζ2', huA2,
                by calc _ = star φ * ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq c, star_mul']; ring
                  _ = 0 := by rw [h32, mul_zero],
                fun q hqm hqB hq1 hq2 => hSuppR1 q hqm hq1 hq2 (h ▸ hqB), hW2⟩
          obtain ⟨q4, uA4, ζ4_1, hq4m, hq4B, hq4c1, hζ4_1, huA4, huA4_orth, hSuppR1_4, hWq4_1⟩ := hExQ4
          -- Helper: on `r1`, `m` has `uY t0` and `c1'` has `uY (1 - t0)`, so BOTH drop out of `ab4_pair_adj_uY_general` on ANY pair `(r1, r_target)`!
          -- Check if `q4` misses `r2`: then `mB 0` is ALONE on `{r1, r2}` → `vAB 0 ∥ uY`!
          by_cases hq4_2z : mediatorBlock W r2 q4 = 0
          · have hvAB_al : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c := by
              exact ab4_pair_adj_uY_general data hW hg hk0ne hz00 hz11 (hvAB 0) (by simpa using hψ a1 b1 a1 b1)
                (by simpa using hψ a2 b2 a2 b2) (hRowKetZero a1 b1 a2 b2 hne12.symm) (hRowKetZero a2 b2 a1 b1 hne12)
                hGk0_pair (fun c d x y q => by
                  have h := hGk0'_pair c d x y q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h; rw [h]; ring)
                {mB 0} (by simp) (fun _ => ηB a1 b1) (fun _ => ηB a2 b2) (fun _ => vAB 0) (fun _ => vBperp)
                (star (ηB a1 b1) * ηB a2 b2) (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hηB a1 b1))) (norm_one_ne_zero (hηB a2 b2)))
                (fun q hNot => by
                  simp only [Finset.mem_singleton] at hNot
                  by_cases hqm : q = m
                  · subst hqm
                    rcases qubit_cases t0 with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inr ⟨η a2 b2 * φm, vB, fun x y c d => by rw [hWm a2 b2, hvA_eq c]; ring⟩))
                    · exact Or.inr (Or.inr (Or.inl ⟨η a1 b1 * φm, vB, fun x y c d => by rw [hWm a1 b1, hvA_eq c]; ring⟩))
                  by_cases hq1 : q = c1'
                  · subst hq1
                    rcases qubit_cases t0 with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl ⟨ζ1' * φp, vB, fun x y c d => by rw [hW1, hvAp_eq c]; simp; ring⟩))
                    · -- `c1'` has `uY 0` on `r1`, Wait: `c1'` is `mA b1` (misses `r2`!) OR has `vAp`! Wait: check `c1' = mA b1`!
                      -- Wait: on `r1`, `m` (`vA, vB`), `c1'` (`vAp, vB`), `mB 0` (`vAB 0, vBp`), `q4` (`uA4, vBp`):
                      -- `mA b1` hits `r1` with `vAp`! If `c1' = mA b1`, `c1'` misses `r2`!
                      -- What if `mA b1 = q4`? Then `vAp ∥ uA4 ⊥ vAB 0`, so `vAB 0 ∥ vA ∥ uY t0` ALREADY!!
                      -- Even simpler: if `c1'` hits `r2`, by `ab4_row_col_const_ray` it has `vAp = φp • uY 0` on `r2` TOO!!
                      by_cases hc1z : mediatorBlock W r2 c1' = 0
                      · exact Or.inr (Or.inl hc1z)
                      · have hNZc1 : mediatorBlock W r1 c1' ≠ 0 := by
                          intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
                          have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                          have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), c1') = 0 at hAt
                          rw [hW1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1') hc0) hd0) (star_ne_zero.mpr hxy0) hAt
                        obtain ⟨vAc, vBc, hvAc, hvBc, hCc⟩ := ab4_row_col_const_ray hAuto (hRow a1 b1) hNZc1
                        obtain ⟨ηc1, ψc1, hηc1, hψc1, hWc1⟩ := hCc r1 (hRow a1 b1) hNZc1
                        obtain ⟨ηc2, ψc2, hηc2, hψc2, hWc2⟩ := hCc r2 (hRow a2 b2) hc1z
                        -- Match `vAc` to `uY 0` via `hW1` on `r1` and `ψc2` to `ψ a2 b2` via `ab4_row_two_cols_match` on `r2`!
                        obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
                        have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                        have hEq0 : ∀ x y c d, ηc1 * vAc c * vBc d * star (ψc1 (x, y)) = (ζ1' * φp) * uY 0 c * vB d * star (ψ a1 b1 (x, y)) :=
                          fun x y c d => by rw [← hWc1, hW1, hvAp_eq c]; simp; ring
                        have hAt0 := hEq0 x0 y0 0 d0
                        have hLne : ηc1 * vAc 0 * vBc d0 * star (ψc1 (x0, y0)) ≠ 0 := hAt0.symm ▸
                          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1') (norm_one_ne_zero hφp)) (uY_ne_zero 0 0)) hd0) (star_ne_zero.mpr hxy0)
                        have hvBc0 : vBc d0 ≠ 0 := fun h => hLne (by simp [h])
                        have hψc10 : ψc1 (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
                        have hPAc : ∀ c, vAc c = (vAc 0 / uY 0 0) * uY 0 c := fun c => by
                          have h1 := hEq0 x0 y0 c d0
                          have hDen : ηc1 * vBc d0 * star (ψc1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηc1) hvBc0) (star_ne_zero.mpr hψc10)
                          have hSub : (ηc1 * vBc d0 * star (ψc1 (x0, y0))) * (vAc c * uY 0 0 - vAc 0 * uY 0 c) = 0 := by linear_combination uY 0 0 * h1 - uY 0 c * hAt0
                          rw [div_mul_eq_mul_div, eq_div_iff (uY_ne_zero 0 0)]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
                        obtain ⟨φψ, _, hψEq⟩ := (ab4_row_two_cols_match (hRow a2 b2) (hη a2 b2) hηc2 hvA hvB (by simpa using hψ a2 b2 a2 b2)
                          hvAc hvBc hψc2 (hWm a2 b2) hWc2).1
                        exact Or.inr (Or.inr (Or.inr ⟨ηc2 * (vAc 0 / uY 0 0) * star φψ, vBc, fun x y c d => by
                          rw [hWc2, hPAc c, hψEq (x, y), star_mul']; ring⟩))
                  by_cases hq4 : q = q4
                  · exact Or.inr (Or.inl (hq4 ▸ hq4_2z))
                  · exact Or.inl (hSuppR1_4 q hqm hNot hq1 hq4))
                (fun _ _ => hvBp)
                (fun _ _ x y c d => hWB0 a1 b1 x y c d)
                (fun _ _ x y c d => hWB0 a2 b2 x y c d)
                (fun _ _ => rfl)
            exact hFinish ⟨t0, φm, hφm, hvA_eq⟩
              (by rcases qubit_cases a1 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
              (by rcases qubit_cases a2 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
          · -- `q4` hits `r2`! By `hQ4_phases` (`b1 ≠ b2`), `q4` hits ALL 4 rows `{r1, r2, r3, r4}` with `η 0 b * star ζ 0 b + η 1 b * star ζ 1 b = 0`!
            have hNZ4_1 : mediatorBlock W r1 q4 ≠ 0 := by
              intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA4; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), q4) = 0 at hAt
              rw [hWq4_1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4_1) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
            obtain ⟨vA4', vB4', hvA4', hvB4', hConst4⟩ := ab4_row_col_const_ray hAuto (hRow a1 b1) hNZ4_1
            have hOn4 : ∀ a b : Qubit, mediatorBlock W (r a b) q4 = 0 ∨
                ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ * uA4 c * vBperp d * star (ψ a b (x, y)) := by
              obtain ⟨η1', ψ1', hη1', hψ1', hW1'⟩ := hConst4 r1 (hRow a1 b1) hNZ4_1
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA4; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hEq0 : ∀ x y c d, η1' * vA4' c * vB4' d * star (ψ1' (x, y)) = ζ4_1 * uA4 c * vBperp d * star (ψ a1 b1 (x, y)) :=
                fun x y c d => (hW1' x y c d).symm.trans (hWq4_1 x y c d)
              have hAt0 := hEq0 x0 y0 c0 d0
              have hLne : η1' * vA4' c0 * vB4' d0 * star (ψ1' (x0, y0)) ≠ 0 := hAt0.symm ▸
                mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4_1) hc0) hd0) (star_ne_zero.mpr hxy0)
              have hvA40 : vA4' c0 ≠ 0 := fun h => hLne (by simp [h])
              have hvB40 : vB4' d0 ≠ 0 := fun h => hLne (by simp [h])
              have hψ'0 : ψ1' (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
              have hPA : ∀ c, vA4' c = (vA4' c0 / uA4 c0) * uA4 c := fun c => by
                have h1 := hEq0 x0 y0 c d0
                have hDen : η1' * vB4' d0 * star (ψ1' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1') hvB40) (star_ne_zero.mpr hψ'0)
                have hEq1 : (η1' * vB4' d0 * star (ψ1' (x0, y0))) * (vA4' c * uA4 c0 - vA4' c0 * uA4 c) = 0 := by linear_combination uA4 c0 * h1 - uA4 c * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
              have hPB : ∀ d, vB4' d = (vB4' d0 / vBperp d0) * vBperp d := fun d => by
                have h1 := hEq0 x0 y0 c0 d
                have hDen : η1' * vA4' c0 * star (ψ1' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1') hvA40) (star_ne_zero.mpr hψ'0)
                have hEq1 : (η1' * vA4' c0 * star (ψ1' (x0, y0))) * (vB4' d * vBperp d0 - vB4' d0 * vBperp d) = 0 := by linear_combination vBperp d0 * h1 - vBperp d * hAt0
                rw [div_mul_eq_mul_div, eq_div_iff hd0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
              have hNA : ‖vA4' c0 / uA4 c0‖ = 1 := by
                have h1 : ∑ c, star (vA4' c) * vA4' c = (star (vA4' c0 / uA4 c0) * (vA4' c0 / uA4 c0)) * ∑ c, star (uA4 c) * uA4 c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hPA c, star_mul']; ring
                rw [hvA4', huA4, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vA4' c0 / uA4 c0)]
              have hNB : ‖vB4' d0 / vBperp d0‖ = 1 := by
                have h1 : ∑ d, star (vB4' d) * vB4' d = (star (vB4' d0 / vBperp d0) * (vB4' d0 / vBperp d0)) * ∑ d, star (vBperp d) * vBperp d := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hPB d, star_mul']; ring
                rw [hvB4', hvBp, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
                have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (vB4' d0 / vBperp d0)]
              intro a b
              by_cases hZ : mediatorBlock W (r a b) q4 = 0
              · exact Or.inl hZ
              · right; obtain ⟨ηab, ψab, hηab, hψab, hWab⟩ := hConst4 (r a b) (hRow a b) hZ
                obtain ⟨φψ, hφψ, hψEq⟩ := (ab4_row_two_cols_match (hRow a b) (hη a b) hηab hvA hvB (by simpa using hψ a b a b)
                  hvA4' hvB4' hψab (hWm a b) hWab).1
                refine ⟨ηab * (vA4' c0 / uA4 c0) * (vB4' d0 / vBperp d0) * star φψ,
                  by simp only [norm_mul, norm_star, hηab, hNA, hNB, hφψ, mul_one], fun x y c d => by
                    rw [hWab, hPA c, hPB d, hψEq (x, y), star_mul']; ring⟩
            obtain ⟨ζ4_2, hζ4_2, hWq4_2⟩ := (hOn4 a2 b2).resolve_left hq4_2z
            have hQ4_full : ∀ a b : Qubit, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
                ∀ x y c d, W ((c, d), r a b) ((x, y), q4) = ζ * uA4 c * vBperp d * star (ψ a b (x, y)) := by
              rcases (hQ4_phases q4 uA4 vBperp hq4m hq4B huA4 hvBp hOn4 a1 b1 a2 b2 ζ4_1 ζ4_2 hne12 hζ4_1 hζ4_2 hWq4_1 hWq4_2).2 hb12 with hZero | hFull
              · -- Wait: `hZero` says `q4` misses `r3, r4`, which actually ALSO gives `vAB 0 ∥ uY`? No, `hQ4_phases` ALREADY proved `Or.inr` (so `hZero` never happens, wait — `hQ4_phases` returns `Or.inr` directly, we can handle `hZero` via `ab4_two_row_W_overlap_phase_orth` on `(mB 0, q4)` just in case!)
                exfalso
                -- In fact `hQ4_phases` proved `hFull`, wait: `hZero` gives `ηB1 * star ζ4_1 + ηB2 * star ζ4_2 = 0` AND `η1 * star ζ4_1 + η2 * star ζ4_2 = 0` with `ηB1/η1 = -ηB2/η2` → `2 η1 * star ζ4_1 = 0`, `False`!
                have hO1 := ab4_two_row_W_overlap_phase_orth data hW hq4m.symm hr12 hvA hvB huA4 hvBp (hP a1 b1) (hP a2 b2)
                  (hWm a1 b1) (hWm a2 b2) hWq4_1 hWq4_2 (fun row h1 h2 => by
                    by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hZero a3 b3 hne31 hne32)
                    by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hZero a4 b4 hne41 hne42)
                    exact Or.inl (hSupp4 row h1 h2 h3 h4))
                have hO2 := ab4_two_row_W_overlap_phase_orth data hW hq4B.symm hr12 (hvAB 0) hvBp huA4 hvBp (hP a1 b1) (hP a2 b2)
                  (hWB0 a1 b1) (hWB0 a2 b2) hWq4_1 hWq4_2 (fun row h1 h2 => by
                    by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hZero a3 b3 hne31 hne32)
                    by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hZero a4 b4 hne41 hne42)
                    exact Or.inl (hSuppB row h1 h2 h3 h4))
                have hR1 : ηB a1 b1 * star ζ4_1 = (if b1 = 0 then 1 else -1) * (ηB 0 0 * star (η 0 0)) * (η a1 b1 * star ζ4_1) := by
                  calc _ = (ηB a1 b1 * star (η a1 b1)) * (η a1 b1 * star ζ4_1) := by
                        calc _ = (η a1 b1 * star (η a1 b1)) * (ηB a1 b1 * star ζ4_1) := by rw [norm_one_mul_star (hη a1 b1), one_mul]
                          _ = _ := by ring
                    _ = _ := by rw [hLamB a1 b1]; ring
                have hR2 : ηB a2 b2 * star ζ4_2 = -(if b1 = 0 then 1 else -1) * (ηB 0 0 * star (η 0 0)) * (η a2 b2 * star ζ4_2) := by
                  have hb2 : b2 = 1 - b1 := qubit_eq_one_sub_of_ne (Ne.symm hb12)
                  calc _ = (ηB a2 b2 * star (η a2 b2)) * (η a2 b2 * star ζ4_2) := by
                        calc _ = (η a2 b2 * star (η a2 b2)) * (ηB a2 b2 * star ζ4_2) := by rw [norm_one_mul_star (hη a2 b2), one_mul]
                          _ = _ := by ring
                    _ = _ := by rw [hLamB a2 b2, hb2]; rcases qubit_cases b1 with rfl | rfl <;> simp <;> ring
                rw [hR1, hR2] at hO2
                have hFac : ((if b1 = 0 then 1 else -1) * (ηB 0 0 * star (η 0 0))) * (η a1 b1 * star ζ4_1 - η a2 b2 * star ζ4_2) = 0 := by linear_combination hO2
                have hDiff : η a1 b1 * star ζ4_1 - η a2 b2 * star ζ4_2 = 0 := (mul_eq_zero.mp hFac).resolve_left
                  (mul_ne_zero (by rcases qubit_cases b1 with rfl | rfl <;> norm_num) (mul_ne_zero (norm_one_ne_zero (hηB 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0)))))
                have hZ1 : (2 : ℂ) * (η a1 b1 * star ζ4_1) = 0 := by linear_combination hO1 + hDiff
                exact mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero (hη a1 b1)) (star_ne_zero.mpr (norm_one_ne_zero hζ4_1))) hZ1
              · exact hFull
            -- Check `g` on `r3` and `r4`!
            have hmA_on : ∀ (b0 a b : Qubit), mediatorBlock W (r a b) (mA b0) = 0 ∨
                ∃ (ηA' : ℂ) (vBA' : Qubit → ℂ),
                  ∀ x y c d, W ((c, d), r a b) ((x, y), mA b0) = ηA' * (φp * uY (1 - t0) c) * vBA' d * star (ψ a b (x, y)) := by
              intro b0 a b; by_cases hb : b = b0
              · subst hb; exact Or.inr ⟨ηA a b, vBA b, fun x y c d => by rw [hWA a b, hvAp_eq c]⟩
              · rw [qubit_eq_one_sub_of_ne hb]; exact Or.inl (hDisjA a b0)
            have hColG1_t : ∀ (kA kB : Bus) (za0 zb0 za1 zb1 : ℂ),
                kA ≠ kB → ‖za0‖ = 1 →
                (∀ a c m', g (c, m') (a, r1) = uY s0 c * (if m' = kA then za0 * star (uY t0 a) else if m' = kB then zb0 * star (uY (1 - t0) a) else 0)) →
                (∀ a c m', g (c, m') (a, r2) = uY (1 - s0) c * (if m' = kA then za1 * star (uY t0 a) else if m' = kB then zb1 * star (uY (1 - t0) a) else 0)) →
                (∀ a c i', g (c, kA) (a, i') ≠ 0 → i' = r1 ∨ i' = r2) →
                (∀ a c i', g (c, kB) (a, i') ≠ 0 → i' = r1 ∨ i' = r2) →
                (IsMonomialCol g r3 ∧ ¬ IsMonomialCol g r4 → False) ∧
                (¬ IsMonomialCol g r3 ∧ IsMonomialCol g r4 → False) ∧
                (IsMonomialCol g r3 ∧ IsMonomialCol g r4 → False) := by
              intro kA kB za0 zb0 za1 zb1 hkAB hza0 hG1t hG2t hRA hRB
              refine ⟨fun ⟨hM3, hNM4⟩ => ab4_shared_pair_no_one_mono data hW hAuto hg (hmAne b3) hr12 hr34 hr13 hr14 hr23 hr24 hkAB hza0
                  hφm hφp hvB (hvBA b3) (hη a3 b3) (hηA a3 b3) (by simpa using hψ a3 b3 a3 b3) (hP a3 b3) (hRow a3 b3)
                  hG1t hG2t hRA hRB hSupp4
                  (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
                  (fun x y c d => by rw [hWm a3 b3, hvA_eq c]) (fun x y c d => by rw [hWm a4 b4, hvA_eq c])
                  (fun x y c d => by rw [hWA a3 b3, hvAp_eq c])
                  (hmA_on b3 a1 b1) (hmA_on b3 a2 b2) (hmA_on b3 a4 b4) hM3 hNM4,
                fun ⟨hNM3, hM4⟩ => ab4_shared_pair_no_one_mono data hW hAuto hg (hmAne b4) hr12 hr34.symm hr14 hr13 hr24 hr23 hkAB hza0
                  hφm hφp hvB (hvBA b4) (hη a4 b4) (hηA a4 b4) (by simpa using hψ a4 b4 a4 b4) (hP a4 b4) (hRow a4 b4)
                  hG1t hG2t hRA hRB (fun row h1 h2 h4 h3 => hSupp4 row h1 h2 h3 h4)
                  (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
                  (fun x y c d => by rw [hWm a4 b4, hvA_eq c]) (fun x y c d => by rw [hWm a3 b3, hvA_eq c])
                  (fun x y c d => by rw [hWA a4 b4, hvAp_eq c])
                  (hmA_on b4 a1 b1) (hmA_on b4 a2 b2) (hmA_on b4 a3 b3) hM4 hNM3,
                fun ⟨hM3, hM4⟩ => by
                  -- Both `r3, r4` `MonoA`, and `b3 ≠ b4` (since `b1 ≠ b2`!), so `fwd_{W'}(m, mA b3)` leaves ONLY `l3` → `False`!
                  have hb34 : b3 ≠ b4 := by
                    intro hEq
                    -- `b1 ≠ b2` implies `{b1, b2} = {0, 1}`, so `{b3, b4}` MUST ALSO be `{0, 1}`!
                    have hSumB : (if b1 = 0 then (1 : ℕ) else 0) + (if b2 = 0 then 1 else 0) +
                        (if b3 = 0 then 1 else 0) + (if b4 = 0 then 1 else 0) = 2 := by
                      let idx : Fin 4 → Qubit × Qubit := ![ (a1, b1), (a2, b2), (a3, b3), (a4, b4) ]
                      have hInj4 : Function.Injective idx := by
                        intro i j h; fin_cases i <;> fin_cases j <;> simp [idx] at h <;>
                          first | rfl | exact (hne12 h).elim | exact (hne12.symm h).elim |
                            exact (hne31 h).elim | exact (hne31.symm h).elim | exact (hne32 h).elim | exact (hne32.symm h).elim |
                            exact (hne41 h).elim | exact (hne41.symm h).elim | exact (hne42 h).elim | exact (hne42.symm h).elim |
                            exact (hne34 h).elim | exact (hne34.symm h).elim
                      have hSurj4 : Function.Surjective idx := fun ⟨a, b⟩ => by
                        rcases hCov a b with h | h | h | h
                        · exact ⟨0, h.symm⟩
                        · exact ⟨1, h.symm⟩
                        · exact ⟨2, h.symm⟩
                        · exact ⟨3, h.symm⟩
                      have hS := Equiv.sum_comp (Equiv.ofBijective idx ⟨hInj4, hSurj4⟩) (fun p : Qubit × Qubit => if p.2 = 0 then (1 : ℕ) else 0)
                      simp only [Fin.sum_univ_four, idx, Fintype.sum_prod_type, Fin.sum_univ_two, ite_true, ite_false, one_ne_zero] at hS
                      omega
                    rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;>
                      rcases qubit_cases b3 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
                      simp_all
                  obtain ⟨l3, U3, hU3L, hU3R, hColG3⟩ := hM3
                  obtain ⟨l4, U4, hU4L, hU4R, hColG4⟩ := hM4
                  have hU4_nz : ∃ c a, U4 c a ≠ 0 := by
                    by_contra h; push_neg at h; have h1 := congrFun (congrFun hU4L 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
                  obtain ⟨c4, a4', hc4a4⟩ := hU4_nz
                  have hl34 : l3 ≠ l4 := fun h => by
                    have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 a4' c4 r4 hr34.symm
                    exact hc4a4 (by rw [← hColG4 a4' c4 l4, if_pos rfl, ← h]; exact h0)
                  have hkA_l3 : kA ≠ l3 := fun h => by
                    have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r1 hr13
                    exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hza0) (star_ne_zero.mpr (uY_ne_zero t0 0)))
                      (by rw [← hG1t 0 0 kA, if_pos rfl] at *; exact h ▸ h0)
                  have hkA_l4 : kA ≠ l4 := fun h => by
                    have h0 := isMonomialCol_row_zero hgUnitR hU4R hColG4 0 0 r1 hr14
                    exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hza0) (star_ne_zero.mpr (uY_ne_zero t0 0)))
                      (by rw [← hG1t 0 0 kA, if_pos rfl] at *; exact h ▸ h0)
                  set W' : JointMat := localLiftA g * W
                  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
                  have hWr4_mA3 : mediatorBlock W r4 (mA b3) = 0 := by
                    rw [show r4 = r a4 (1 - b3) by simp [r4, qubit_eq_one_sub_of_ne hb34.symm]]; exact hDisjA a4 b3
                  have hKA_A3 : mediatorBlock W' kA (mA b3) = 0 := by
                    obtain ⟨hKA, _⟩ := localLiftA_mul_row_pair g W hkAB hr12.symm hG1t hG2t hRA hRB
                    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kA) ((x, y), mA b3) = 0; rw [hKA]
                    have hZ : ∀ a b, ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), mA b3) = 0 := fun a b => by
                      rcases hmA_on b3 a b with hZ0 | ⟨ηA', vBA', hW0⟩
                      · apply Finset.sum_eq_zero; intro a' _; rw [show W ((a', d), r a b) ((x, y), mA b3) = 0 from congrFun (congrFun hZ0 (a', d)) (x, y), mul_zero]
                      · simp_rw [hW0]
                        calc _ = (ηA' * φp * vBA' d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [huY_orth t0, mul_zero]
                    rw [hZ a1 b1, hZ a2 b2]; ring
                  have hL4_A3 : mediatorBlock W' l4 (mA b3) = 0 := by
                    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l4) ((x, y), mA b3) = 0
                    rw [localLiftA_mul_apply, Finset.sum_eq_single r4]
                    · apply Finset.sum_eq_zero; intro a' _
                      rw [show W ((a', d), r4) ((x, y), mA b3) = 0 from congrFun (congrFun hWr4_mA3 (a', d)) (x, y), mul_zero]
                    · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                      rw [isMonomialCol_row_zero hgUnitR hU4R hColG4 a' c r0 hr0, zero_mul]
                    · intro h0; exact (h0 (Finset.mem_univ _)).elim
                  have hSuppW'm3 : ∀ row : Bus, row ≠ kA → row ≠ l3 → row ≠ l4 → mediatorBlock W' row m = 0 := by
                    intro row hkA hl3 hl4
                    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
                    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
                    by_cases h1 : r0 = r1
                    · subst h1; by_cases hkB : row = kB
                      · subst hkB
                        have hT : ∀ a', g (c, row) (a', r1) * W ((a', d), r1) ((x, y), m) =
                            (uY s0 c * zb0 * η a1 b1 * φm * vB d * star (ψ a1 b1 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                          rw [hG1t a' c row, if_neg hkA, if_pos rfl, hWm a1 b1, hvA_eq a']; ring
                        simp_rw [hT]; rw [← Finset.mul_sum, show ∑ a', star (uY (1 - t0) a') * uY t0 a' = 0 from by simpa [sub_sub_cancel] using huY_orth (1 - t0), mul_zero]
                      · apply Finset.sum_eq_zero; intro a' _; rw [hG1t a' c row, if_neg hkA, if_neg hkB, mul_zero, zero_mul]
                    by_cases h2 : r0 = r2
                    · subst h2; by_cases hkB : row = kB
                      · subst hkB
                        have hT : ∀ a', g (c, row) (a', r2) * W ((a', d), r2) ((x, y), m) =
                            (uY (1 - s0) c * zb1 * η a2 b2 * φm * vB d * star (ψ a2 b2 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                          rw [hG2t a' c row, if_neg hkA, if_pos rfl, hWm a2 b2, hvA_eq a']; ring
                        simp_rw [hT]; rw [← Finset.mul_sum, show ∑ a', star (uY (1 - t0) a') * uY t0 a' = 0 from by simpa [sub_sub_cancel] using huY_orth (1 - t0), mul_zero]
                      · apply Finset.sum_eq_zero; intro a' _; rw [hG2t a' c row, if_neg hkA, if_neg hkB, mul_zero, zero_mul]
                    by_cases h3 : r0 = r3
                    · subst h3; apply Finset.sum_eq_zero; intro a' _; rw [hColG3 a' c row, if_neg hl3, zero_mul]
                    by_cases h4 : r0 = r4
                    · subst h4; apply Finset.sum_eq_zero; intro a' _; rw [hColG4 a' c row, if_neg hl4, zero_mul]
                    apply Finset.sum_eq_zero; intro a' _
                    rw [show W ((a', d), r0) ((x, y), m) = 0 from congrFun (congrFun (hSupp4 r0 h1 h2 h3 h4) (a', d)) (x, y), mul_zero]
                  have hAnn := (ctx.hAnn W' hW'mem (matUnit m (mA b3)) (data.hB1 m (mA b3) (hmAne b3).symm)).1
                  rw [partialTraceRight_mul_matUnit] at hAnn
                  have hSingle : mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mA b3))ᴴ = 0 := by
                    have hSub : ∑ row : Bus, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mA b3))ᴴ =
                        ∑ row ∈ ({kA, l3, l4} : Finset Bus), mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mA b3))ᴴ := by
                      refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                      rw [hSuppW'm3 row hNot.1 hNot.2.1 hNot.2.2, Matrix.zero_mul, Matrix.zero_mul]
                    rw [hSub, Finset.sum_insert (by simp [hkA_l3, hkA_l4]), Finset.sum_insert (by simp [hl34]),
                      Finset.sum_singleton, hKA_A3, Matrix.conjTranspose_zero, Matrix.mul_zero,
                      hL4_A3, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add, add_zero] at hAnn
                    exact hAnn
                  have hX0 : (η a3 b3 * star (ηA a3 b3)) • Matrix.vecMulVec (U3.mulVec vA) (star (U3.mulVec vAperp)) = 0 := by
                    ext i1 i2
                    have hCon : ∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mA b3))ᴴ) (i1, d1) (i2, d2) * vBA b3 d2 = 0 := by
                      rw [hSingle]; simp
                    rw [ab4_disj_mono_fwd_term hgUnitR hU3R hColG3 hvB (hvBA b3) (hP a3 b3) (hWm a3 b3) (hWA a3 b3) i1 i2] at hCon
                    exact (mul_eq_zero.mp (by simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon)).resolve_left (by norm_num)
                  exact outer_unit_smul_ne_zero (by simp [hη a3 b3, hηA a3 b3]) (unit_mulVec_unit hU3L hvA) (unit_mulVec_unit hU3L hvAp) hX0⟩
            have hNoMono34 : ¬ IsMonomialCol g r3 ∧ ¬ IsMonomialCol g r4 := by
              have hKills : (IsMonomialCol g r3 ∧ ¬ IsMonomialCol g r4 → False) ∧
                  (¬ IsMonomialCol g r3 ∧ IsMonomialCol g r4 → False) ∧
                  (IsMonomialCol g r3 ∧ IsMonomialCol g r4 → False) := by
                rcases qubit_cases t0 with rfl | rfl
                · exact hColG1_t k0 k0' z00 z10 z01 z11 hk0ne hz00 hColG1 hColG2 hRowGk0 hRowGk0'
                · have h10 : (1 : Qubit) - 1 = 0 := by decide
                  exact hColG1_t k0' k0 z10 z00 z11 z01 hk0ne.symm hz10
                    (fun a c m' => by rw [hColG1 a c m', h10]; by_cases h1 : m' = k0 <;> by_cases h2 : m' = k0' <;> simp_all)
                    (fun a c m' => by rw [hColG2 a c m', h10]; by_cases h1 : m' = k0 <;> by_cases h2 : m' = k0' <;> simp_all)
                    hRowGk0' hRowGk0
              by_contra h; push_neg at h
              by_cases hM3 : IsMonomialCol g r3
              · by_cases hM4 : IsMonomialCol g r4
                · exact hKills.2.2 ⟨hM3, hM4⟩
                · exact hKills.1 ⟨hM3, hM4⟩
              · exact hKills.2.1 ⟨hM3, h hM3⟩
            -- Now NEITHER `r3` NOR `r4` is `MonoA`! Inspect `r3`'s partner `rExt`!
            obtain ⟨rExt, k1, k1', s1, w00, w10, w01, w11, hrE3, hk1ne, hw00, hw10, hw01, hw11, _, hG3, hGe, hR1, hR1'⟩ :=
              ab4_disj_pairA_norm data hg hNoMono34.1 0
            have hE1 : rExt ≠ r1 := fun h => by
              subst h; have hnz : g (0, k1) (0, r1) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG1 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
              have h3nz : g (0, k1) (0, r3) ≠ 0 := by rw [hG3 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              rcases hk with rfl | rfl
              · rcases hRowGk0 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
              · rcases hRowGk0' 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
            have hE2 : rExt ≠ r2 := fun h => by
              subst h; have hnz : g (0, k1) (0, r2) ≠ 0 := by rw [hGe 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero (1 - s1) 0) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              have hk : k1 = k0 ∨ k1 = k0' := by by_contra hc; push_neg at hc; exact hnz (by rw [hColG2 0 0 k1, if_neg hc.1, if_neg hc.2, mul_zero])
              have h3nz : g (0, k1) (0, r3) ≠ 0 := by rw [hG3 0 0 k1, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero 0 0)))
              rcases hk with rfl | rfl
              · rcases hRowGk0 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
              · rcases hRowGk0' 0 0 r3 h3nz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
            have hvAB_al : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c := by
              by_cases hE4 : rExt = r4
              · -- `{r3, r4}` paired into `{k1, k1'}`! Pick `j ∈ {3, 4}` with `b_j = b1` (`same-b` with `r1`!)
                -- and apply `ab4_pair_adj_uY_general` to `(k0, k1')` on `(r1, r_j)`!
                subst hE4
                have hk0_ne_k1' : k0 ≠ k1' := fun h => by
                  subst h; have hnz : g (0, k0) (0, r3) ≠ 0 := by rw [hG3 0 0 k0, if_neg hk1ne.symm, if_pos rfl]; exact mul_ne_zero (uY_ne_zero s1 0) (mul_ne_zero (norm_one_ne_zero hw10) (star_ne_zero.mpr (uY_ne_zero (1 - 0) 0)))
                  rcases hRowGk0 0 0 r3 hnz with hEq | hEq; exact hr13 hEq.symm; exact hr23 hEq.symm
                obtain ⟨_, hGk1'_pair⟩ := localLiftA_mul_row_pair g W hk1ne hr34.symm hG3 hGe hR1 hR1'
                -- Either `b3 = b1` or `b4 = b1` (since `b1 ≠ b2`, `{r3, r4}` has one row with `b = b1`!):
                have hSameB : ∀ (aj bj aO bO : Qubit) (sj : Qubit) (wj1 wO1 : ℂ),
                    bj = b1 → (aj, bj) ≠ (a1, b1) → (aO, bO) ≠ (aj, bj) → ‖wj1‖ = 1 →
                    (∀ c d x y q, (localLiftA g * W) ((c, d), k1') ((x, y), q) =
                      uY sj c * wj1 * (∑ a, star (uY 1 a) * W ((a, d), r aj bj) ((x, y), q)) +
                      uY (1 - sj) c * wO1 * (∑ a, star (uY 1 a) * W ((a, d), r aO bO) ((x, y), q))) →
                    ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c := by
                  intro aj bj aO bO sj wj1 wO1 hbj hnej1 hneOj hwj1 hGk1'_j
                  obtain ⟨ζ4_j, hζ4_j, hWq4_j⟩ := hQ4_full aj bj
                  have hQ4_orth := (hQ4_phases q4 uA4 vBperp hq4m hq4B huA4 hvBp hOn4 a1 b1 aj bj ζ4_1 ζ4_j hnej1.symm hζ4_1 hζ4_j hWq4_1 hWq4_j).1 hbj.symm
                  have hQ4_ratio : star ζ4_1 * ζ4_j = -(star (η a1 b1) * η aj bj) := by
                    have h1 := congrArg (· * (star (η a1 b1) * ζ4_j)) hQ4_orth; simp only [zero_mul] at h1
                    have hA : η a1 b1 * star ζ4_1 * (star (η a1 b1) * ζ4_j) = star ζ4_1 * ζ4_j := by
                      calc _ = (η a1 b1 * star (η a1 b1)) * (star ζ4_1 * ζ4_j) := by ring
                        _ = _ := by rw [norm_one_mul_star (hη a1 b1), one_mul]
                    have hB : η aj bj * star ζ4_j * (star (η a1 b1) * ζ4_j) = star (η a1 b1) * η aj bj := by
                      calc _ = (ζ4_j * star ζ4_j) * (star (η a1 b1) * η aj bj) := by ring
                        _ = _ := by rw [norm_one_mul_star hζ4_j, one_mul]
                    linear_combination h1 - hA - hB
                  have hBRatio1j : star (ηB a1 b1) * ηB aj bj = star (η a1 b1) * η aj bj := by
                    simpa [hbj] using hBRatio a1 b1 aj bj
                  let C : Finset Bus := {mB 0, q4}
                  let η1C : Bus → ℂ := fun q => if q = mB 0 then ηB a1 b1 else ζ4_1
                  let η2C : Bus → ℂ := fun q => if q = mB 0 then ηB aj bj else ζ4_j
                  let uAC : Bus → Qubit → ℂ := fun q => if q = mB 0 then vAB 0 else uA4
                  exact ab4_pair_adj_uY_general data hW hg hk0_ne_k1' hz00 hwj1 (hvAB 0)
                    (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ aj bj aj bj)
                    (hRowKetZero a1 b1 a2 b2 hne12.symm) (hRowKetZero aj bj aO bO hneOj)
                    hGk0_pair hGk1'_j C (by simp [C]) η1C η2C uAC (fun _ => vBperp)
                    (star (η a1 b1) * η aj bj)
                    (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη a1 b1))) (norm_one_ne_zero (hη aj bj)))
                    (fun q hNot => by
                      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                      by_cases hqm : q = m
                      · subst hqm; rcases qubit_cases t0 with rfl | rfl
                        · exact Or.inr (Or.inr (Or.inr ⟨η aj bj * φm, vB, fun x y c d => by rw [hWm aj bj, hvA_eq c]; ring⟩))
                        · exact Or.inr (Or.inr (Or.inl ⟨η a1 b1 * φm, vB, fun x y c d => by rw [hWm a1 b1, hvA_eq c]; ring⟩))
                      by_cases hq1 : q = c1'
                      · subst hq1; rcases qubit_cases t0 with rfl | rfl
                        · exact Or.inr (Or.inr (Or.inl ⟨ζ1' * φp, vB, fun x y c d => by rw [hW1, hvAp_eq c]; simp; ring⟩))
                        · by_cases hc1z : mediatorBlock W (r aj bj) c1' = 0
                          · exact Or.inr (Or.inl hc1z)
                          · have hNZc1 : mediatorBlock W r1 c1' ≠ 0 := by
                              intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
                              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                              have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), c1') = 0 at hAt
                              rw [hW1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1') hc0) hd0) (star_ne_zero.mpr hxy0) hAt
                            obtain ⟨vAc, vBc, hvAc, hvBc, hCc⟩ := ab4_row_col_const_ray hAuto (hRow a1 b1) hNZc1
                            obtain ⟨ηc1, ψc1, hηc1, hψc1, hWc1⟩ := hCc r1 (hRow a1 b1) hNZc1
                            obtain ⟨ηc2, ψc2, hηc2, hψc2, hWc2⟩ := hCc (r aj bj) (hRow aj bj) hc1z
                            obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
                            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                            have hEq0 : ∀ x y c d, ηc1 * vAc c * vBc d * star (ψc1 (x, y)) = (ζ1' * φp) * uY 0 c * vB d * star (ψ a1 b1 (x, y)) :=
                              fun x y c d => by rw [← hWc1, hW1, hvAp_eq c]; simp; ring
                            have hAt0 := hEq0 x0 y0 0 d0
                            have hLne : ηc1 * vAc 0 * vBc d0 * star (ψc1 (x0, y0)) ≠ 0 := hAt0.symm ▸
                              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1') (norm_one_ne_zero hφp)) (uY_ne_zero 0 0)) hd0) (star_ne_zero.mpr hxy0)
                            have hvBc0 : vBc d0 ≠ 0 := fun h => hLne (by simp [h])
                            have hψc10 : ψc1 (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
                            have hPAc : ∀ c, vAc c = (vAc 0 / uY 0 0) * uY 0 c := fun c => by
                              have h1 := hEq0 x0 y0 c d0
                              have hDen : ηc1 * vBc d0 * star (ψc1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηc1) hvBc0) (star_ne_zero.mpr hψc10)
                              have hSub : (ηc1 * vBc d0 * star (ψc1 (x0, y0))) * (vAc c * uY 0 0 - vAc 0 * uY 0 c) = 0 := by linear_combination uY 0 0 * h1 - uY 0 c * hAt0
                              rw [div_mul_eq_mul_div, eq_div_iff (uY_ne_zero 0 0)]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
                            obtain ⟨φψ, _, hψEq⟩ := (ab4_row_two_cols_match (hRow aj bj) (hη aj bj) hηc2 hvA hvB (by simpa using hψ aj bj aj bj)
                              hvAc hvBc hψc2 (hWm aj bj) hWc2).1
                            exact Or.inr (Or.inr (Or.inr ⟨ηc2 * (vAc 0 / uY 0 0) * star φψ, vBc, fun x y c d => by
                              rw [hWc2, hPAc c, hψEq (x, y), star_mul']; ring⟩))
                      exact Or.inl (hSuppR1_4 q hqm hNot.1 hq1 hNot.2))
                    (fun _ _ => hvBp)
                    (fun q hq x y c d => by
                      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl
                      · simpa [η1C, uAC] using hWB0 a1 b1 x y c d
                      · simpa [η1C, uAC, hq4B] using hWq4_1 x y c d)
                    (fun q hq x y c d => by
                      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl
                      · simpa [η2C, uAC] using hWB0 aj bj x y c d
                      · simpa [η2C, uAC, hq4B] using hWq4_j x y c d)
                    (fun q hq => by
                      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with rfl | rfl
                      · simp only [η1C, η2C, uAC, if_pos rfl]; rw [hBRatio1j]
                      · simp only [η1C, η2C, uAC, if_neg hq4B]
                        rw [hQ4_ratio, show star (∑ a, star (uY 0 a) * uA4 a) * ∑ a, star (uY 1 a) * uA4 a = -F (vAB 0) from hF_orth (vAB 0) uA4 (hvAB 0) huA4 huA4_orth]
                        dsimp only [F]; ring)
                by_cases hb31 : b3 = b1
                · exact hSameB a3 b3 a4 b4 s1 w10 w11 hb31 hne31 hne34.symm hw10 (fun c d x y q => by
                    simpa only [show (1 : Qubit) - 0 = 1 by decide] using hGk1'_pair c d x y q)
                · have hb41 : b4 = b1 := by
                    rcases hCov (1 - a1) b1 with h | h | h | h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h
                    · exfalso; rcases qubit_cases a1 with rfl | rfl <;> simp at ha
                    · exfalso; exact hb12 hb
                    · exfalso; exact hb31 hb.symm
                    · exact hb.symm
                  exact hSameB a4 b4 a3 b3 (1 - s1) w11 w10 hb41 hne41 hne34 hw11 (fun c d x y q => by
                    have h := hGk1'_pair c d x y q; simp only [show (1 : Qubit) - 0 = 1 by decide, sub_sub_cancel] at h ⊢; rw [h]; ring)
              · -- `r3` pairs with external `rExt ∉ {r1, r2, r3, r4}`: `mB 0` misses `rExt` → `ab4_disjoint_pairA_align` gives `vAB 0 ∥ uY`!
                exact hAlignVec (vAB 0) (hvAB 0) (ab4_disjoint_pairA_align data hW hg hrE3 hk1ne hw00 hw10
                  (hηB a3 b3) hvBp (by simpa using hψ a3 b3 a3 b3) (hWB0 a3 b3) (hSuppB rExt hE1 hE2 hrE3 hE4) hG3 hGe hR1 hR1')
            exact hFinish ⟨t0, φm, hφm, hvA_eq⟩
              (by rcases qubit_cases a1 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
              (by rcases qubit_cases a2 with rfl | rfl; exact hvAB_al; rwa [hvABeq])
  · -- **CASE A: `mB 0 ≠ mB 1` (`Open-Open` or `A-Ring`)!**
    by_cases ha12 : a1 = a2
    · -- **SUBCASE A1 (`same-a`, `a1 = a2`, `b1 ≠ b2`):**
      have hb12 : b1 ≠ b2 := fun h => hne12 (Prod.ext ha12 h)
      have ha3 : a3 = 1 - a1 := by
        by_contra h; have hEq : a3 = a1 := by rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a3 with rfl | rfl <;> first | rfl | exact (h rfl).elim
        rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> rcases qubit_cases b3 with rfl | rfl <;>
          first | exact hb12 rfl | exact hne31 (Prod.ext hEq rfl) | exact hne32 (Prod.ext (hEq.trans ha12) rfl)
      have ha4 : a4 = 1 - a1 := by
        by_contra h; have hEq : a4 = a1 := by rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;> first | rfl | exact (h rfl).elim
        rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
          first | exact hb12 rfl | exact hne41 (Prod.ext hEq rfl) | exact hne42 (Prod.ext (hEq.trans ha12) rfl)
      -- `ab4_shared_pair_diagA_orth` on `(m, mB a1)` gives `vAB a1 ⊥ vA`!
      have hvAB_orth_A : ∑ c, star (vAB a1 c) * vA c = 0 :=
        ab4_shared_pair_diagA_orth data hW hg (hmBne a1).symm hr12 hk0ne hz00 hz10
          hColG1 hColG2 hRowGk0 hRowGk0' hvB hvBp (hη a1 b1) (hηB a1 b1) (hP a1 b1)
          (hWm a1 b1) (hWm a2 b2) (hWB a1 b1) (by rw [← ha12]; exact hWB a1 b2)
          (fun row h1 h2 => by
            by_cases h3 : row = r3; · right; rw [h3, show r3 = r (1 - a1) b3 by simp [r3, ha3]]; exact hDisjB a1 b3
            by_cases h4 : row = r4; · right; rw [h4, show r4 = r (1 - a1) b4 by simp [r4, ha4]]; exact hDisjB a1 b4
            exact Or.inl (hSupp4 row h1 h2 h3 h4))
      rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
      · -- `A-Ring` + `same-a`: second `ab4_shared_pair_diagA_orth` on `(mA 0, mB a1)` gives `vAB a1 ⊥ vAp` → `False`!
        exfalso
        have hSuppA : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mA 0) = 0 := by
          have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ _ => hvBA 0) hηA
            (fun a b => by simpa using hψ a b a b)
            (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d)
          exact fun row h1 h2 h3 h4 => hS row (hOut4 row h1 h2 h3 h4)
        have hvAB_orth_Ap : ∑ c, star (vAB a1 c) * vAperp c = 0 :=
          ab4_shared_pair_diagA_orth data hW hg (hmBneA a1 0).symm hr12 hk0ne hz00 hz10
            hColG1 hColG2 hRowGk0 hRowGk0' (hvBA 0) hvBp (hηA a1 b1) (hηB a1 b1) (hP a1 b1)
            (fun x y c d => by rcases qubit_cases b1 with rfl | rfl; exact hWA a1 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a1 1 x y c d)
            (fun x y c d => by rcases qubit_cases b2 with rfl | rfl; exact hWA a2 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a2 1 x y c d)
            (hWB a1 b1) (by rw [← ha12]; exact hWB a1 b2)
            (fun row h1 h2 => by
              by_cases h3 : row = r3; · right; rw [h3, show r3 = r (1 - a1) b3 by simp [r3, ha3]]; exact hDisjB a1 b3
              by_cases h4 : row = r4; · right; rw [h4, show r4 = r (1 - a1) b4 by simp [r4, ha4]]; exact hDisjB a1 b4
              exact Or.inl (hSuppA row h1 h2 h3 h4))
        obtain ⟨φ1, hφ1, hEq1⟩ := unit_orth_vec_eq_smul hvA hvAp (hvAB a1) hvAorth (by
          have hs := congrArg star hvAB_orth_A; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _)
        have h0 : star φ1 * ∑ c, star (vAperp c) * vAperp c = 0 := by
          calc _ = ∑ c, star (vAB a1 c) * vAperp c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq1 c, star_mul']; ring
            _ = 0 := hvAB_orth_Ap
        rw [hvAp, mul_one] at h0; exact norm_one_ne_zero hφ1 (star_eq_zero.mp h0)
      · -- `Open-Open` + `same-a`: `mA b1` hits `r1`, misses `r2` → `vAp ∥ uY` → `vA ∥ uY` AND `vAB a1 ∥ vAp ∥ uY`!
        have hMissA1 : mediatorBlock W r2 (mA b1) = 0 := by
          rw [show r2 = r a2 (1 - b1) by simp [r2, qubit_eq_one_sub_of_ne hb12.symm]]; exact hDisjA a2 b1
        have hvAp_al := hAlignVec vAperp hvAp (ab4_disjoint_pairA_align data hW hg hr12.symm hk0ne hz00 hz10
          (hηA a1 b1) (hvBA b1) (by simpa using hψ a1 b1 a1 b1) (hWA a1 b1) hMissA1 hColG1 hColG2 hRowGk0 hRowGk0')
        have hvA_al := hvA_of_vAp hvAp_al
        obtain ⟨tAp, φAp, hφAp, hvAp_eq⟩ := hvAp_al
        obtain ⟨φ1, hφ1, hEq1⟩ := unit_orth_vec_eq_smul hvA hvAp (hvAB a1) hvAorth (by
          have hs := congrArg star hvAB_orth_A; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _)
        have hvAB1_al : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB a1 c = φB * uY tB c :=
          ⟨tAp, φ1 * φAp, by simp [hφ1, hφAp], fun c => by rw [hEq1 c, hvAp_eq c]; ring⟩
        exact hFinish hvA_al hvAB1_al (ha12 ▸ hvAB1_al)
    · -- **SUBCASE A2 (`a1 ≠ a2`, i.e., `same-b` or `diag` in `Open-Open` or `A-Ring`):**
      -- `mB a1` hits `r1`, misses `r2` → `vAB a1 ∥ uY`! `mB a2` hits `r2`, misses `r1` → `vAB a2 ∥ uY`!
      have hMissB1 : mediatorBlock W r2 (mB a1) = 0 := by
        rw [show r2 = r (1 - a1) b2 by simp [r2, qubit_eq_one_sub_of_ne (Ne.symm ha12)]]; exact hDisjB a1 b2
      have hMissB2 : mediatorBlock W r1 (mB a2) = 0 := by
        rw [show r1 = r (1 - a2) b1 by simp [r1, qubit_eq_one_sub_of_ne ha12]]; exact hDisjB a2 b1
      have hvAB1_al := hAlignVec (vAB a1) (hvAB a1) (ab4_disjoint_pairA_align data hW hg hr12.symm hk0ne hz00 hz10
        (hηB a1 b1) hvBp (by simpa using hψ a1 b1 a1 b1) (hWB a1 b1) hMissB1 hColG1 hColG2 hRowGk0 hRowGk0')
      have hvAB2_al := hAlignVec (vAB a2) (hvAB a2) (ab4_disjoint_pairA_align data hW hg hr12 hk0ne hz01 hz11
        (hηB a2 b2) hvBp (by simpa using hψ a2 b2 a2 b2) (hWB a2 b2) hMissB2 hColG2
        (by simpa [sub_sub_cancel] using hColG1) (fun a c i' h => (hRowGk0 a c i' h).symm)
        (fun a c i' h => (hRowGk0' a c i' h).symm))
      -- Now get `vA ∥ uY`:
      have hvA_al : ∃ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 ∧ ∀ c, vA c = φm * uY t0 c := by
        -- Check whether `mA b1` misses `r2` (only when `Open-Open` AND `b1 ≠ b2`):
        by_cases hMissA1 : mediatorBlock W r2 (mA b1) = 0
        · exact hvA_of_vAp (hAlignVec vAperp hvAp (ab4_disjoint_pairA_align data hW hg hr12.symm hk0ne hz00 hz10
            (hηA a1 b1) (hvBA b1) (by simpa using hψ a1 b1 a1 b1) (hWA a1 b1) hMissA1 hColG1 hColG2 hRowGk0 hRowGk0'))
        · -- `mA b1` hits BOTH `r1` and `r2` (`b1 = b2` OR `A-Ring`), with OPPOSITE phase ratio `star ηA1 * ηA2 = -(star η1 * η2)`!
          have hWA2 : ∀ x y c d, W ((c, d), r2) ((x, y), mA b1) = ηA a2 b2 * vAperp c * vBA b1 d * star (ψ a2 b2 (x, y)) := by
            rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
            · have hmEq : mA b1 = mA b2 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> first | rfl | exact hmAeq | exact hmAeq.symm
              have hvEq : vBA b1 = vBA b2 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> first | rfl | exact hvBAeq.symm | exact hvBAeq
              intro x y c d; rw [hmEq, hvEq]; exact hWA a2 b2 x y c d
            · have hb12 : b1 = b2 := by
                by_contra hne; exact hMissA1 (by rw [show r2 = r a2 (1 - b1) by simp [r2, qubit_eq_one_sub_of_ne (Ne.symm hne)]]; exact hDisjA a2 b1)
              intro x y c d; rw [hb12]; exact hWA a2 b2 x y c d
          have hARatio : star (ηA a1 b1) * ηA a2 b2 = -(star (η a1 b1) * η a2 b2) := by
            have hOrth12 : η a1 b1 * star (ηA a1 b1) + η a2 b2 * star (ηA a2 b2) = 0 := by
              by_cases hb12 : b1 = b2
              · rw [← hb12]; have hO := hηAorth b1
                rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
                · exact (ha12 rfl).elim
                · exact hO
                · linear_combination hO
                · exact (ha12 rfl).elim
              · rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
                · have hMuEq := ab4_a_ring_mu_eq_one data hW hrInj hSupp hvA hvB hη hψ hP hWm hvBp hmBne
                    hvAB hηB hηBorth hWB hDisjB hvAp hmAne hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
                  have hMuS : ∀ b, η 0 b * star (ηA 0 b) = η 0 0 * star (ηA 0 0) := fun b => by
                    rcases qubit_cases b with rfl | rfl; rfl
                    have h := congrArg star hMuEq; simpa [star_mul', star_star, mul_comm] using h.symm
                  have h1 : ∀ a b, η a b * star (ηA a b) = (if a = 0 then 1 else -1) * (η 0 0 * star (ηA 0 0)) := fun a b => by
                    rcases qubit_cases a with rfl | rfl
                    · simpa using hMuS b
                    · have hO := hηAorth b; simp only [ite_false, one_ne_zero]; linear_combination hO - hMuS b
                  rw [h1 a1 b1, h1 a2 b2]
                  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;> first | exact (ha12 rfl).elim | simp
                · exact (hMissA1 (by rw [show r2 = r a2 (1 - b1) by simp [r2, qubit_eq_one_sub_of_ne (Ne.symm hb12)]]; exact hDisjA a2 b1)).elim
            have h1 := congrArg (· * (star (η a1 b1) * ηA a2 b2)) hOrth12; simp only [zero_mul] at h1
            have hA : η a1 b1 * star (ηA a1 b1) * (star (η a1 b1) * ηA a2 b2) = star (ηA a1 b1) * ηA a2 b2 := by
              calc _ = (η a1 b1 * star (η a1 b1)) * (star (ηA a1 b1) * ηA a2 b2) := by ring
                _ = _ := by rw [norm_one_mul_star (hη a1 b1), one_mul]
            have hB : η a2 b2 * star (ηA a2 b2) * (star (η a1 b1) * ηA a2 b2) = star (η a1 b1) * η a2 b2 := by
              calc _ = (ηA a2 b2 * star (ηA a2 b2)) * (star (η a1 b1) * η a2 b2) := by ring
                _ = _ := by rw [norm_one_mul_star (hηA a2 b2), one_mul]
            linear_combination h1 - hA - hB
          -- Unpack `r1` at `m`: if `A`-split, `mB a1` forces `vA ∥ vAB a1 ∥ uY` (or `vAp ∥ vAB a1 ∥ uY`)!
          -- If `B`-split, `q4` has `uA4 ⊥ vAB a1 ∥ uY tB1`, so `uA4 ∥ uY (1 - tB1)` drops out of `ab4_pair_adj_uY_general`!
          obtain ⟨tB1, φB1, hφB1, hvAB1_eq⟩ := hvAB1_al
          obtain ⟨c1', c2', c3', uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
            hSuppR1, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
            rowRayAB4_unpack_at_col (hRow a1 b1) (hη a1 b1) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a1 b1 a1 b1) (hWm a1 b1)
          have hNZB1 : mediatorBlock W r1 (mB a1) ≠ 0 := by
            intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a1); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), mB a1) = 0 at hAt
            rw [hWB a1 b1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
          have hNZA1 : mediatorBlock W r1 (mA b1) ≠ 0 := by
            intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero (hvBA b1)
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r1) ((x0, y0), mA b1) = 0 at hAt
            rw [hWA a1 b1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηA a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
          have hIn1 : ∀ q, q ≠ m → mediatorBlock W r1 q ≠ 0 → q = c1' ∨ q = c2' ∨ q = c3' := fun q hqm hnz => by
            by_contra h; push_neg at h; exact hnz (hSuppR1 q hqm h.1 h.2.1 h.2.2)
          have hMatchA : ∀ (v uB : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (v c) * v c = 1) →
              (∀ x y c d, ηB a1 b1 * vAB a1 c * vBperp d * star (ψ a1 b1 (x, y)) = ζ * v c * uB d * star (ψ a1 b1 (x, y))) →
              ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, v c = φ * vAB a1 c := by
            intro v uB ζ hζ hv hEq
            obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a1); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
            have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
            have hAt0 := hEq x0 y0 c0 d0
            have hLne : ηB a1 b1 * vAB a1 c0 * vBperp d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0)
            have hRne : ζ * v c0 * uB d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 := hAt0 ▸ hLne
            have huB0 : uB d0 ≠ 0 := fun h => hRne (by simp [h])
            have hDen : ζ * uB d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) huB0) (star_ne_zero.mpr hxy0)
            have hP0 : ∀ c, v c = (v c0 / vAB a1 c0) * vAB a1 c := fun c => by
              have h1 := hEq x0 y0 c d0
              have hSub : (ζ * uB d0 * star (ψ a1 b1 (x0, y0))) * (v c * vAB a1 c0 - v c0 * vAB a1 c) = 0 := by
                linear_combination v c0 * h1 - v c * hAt0
              rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
            have hN0 : ‖v c0 / vAB a1 c0‖ = 1 := by
              have h1 : ∑ c, star (v c) * v c = (star (v c0 / vAB a1 c0) * (v c0 / vAB a1 c0)) * ∑ c, star (vAB a1 c) * vAB a1 c := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hP0 c, star_mul']; ring
              rw [hv, hvAB a1, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
              have hRe := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.one_re] at hRe; nlinarith [norm_nonneg (v c0 / vAB a1 c0)]
            exact ⟨v c0 / vAB a1 c0, hN0, hP0⟩
          rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
          · rcases hIn1 (mB a1) (hmBne a1) hNZB1 with h | h | h
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vA vBperp ζ1' hζ1' hvA (fun x y c d => by rw [← hW1, ← h, hWB a1 b1])
              exact ⟨tB1, φ * φB1, by simp [hφ, hφB1], fun c => by rw [hEq c, hvAB1_eq c]; ring⟩
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vAperp uB2 ζ2' hζ2' hvAp (fun x y c d => by rw [← hW2, ← h, hWB a1 b1])
              exact hvA_of_vAp ⟨tB1, φ * φB1, by simp [hφ, hφB1], fun c => by rw [hEq c, hvAB1_eq c]; ring⟩
            · obtain ⟨φ, hφ, hEq⟩ := hMatchA vAperp uB3 ζ3' hζ3' hvAp (fun x y c d => by rw [← hW3, ← h, hWB a1 b1])
              exact hvA_of_vAp ⟨tB1, φ * φB1, by simp [hφ, hφB1], fun c => by rw [hEq c, hvAB1_eq c]; ring⟩
          · -- `B`-split on `r1`: `mB a1 ∈ {c2', c3'}`, and the OTHER `q4 ∈ {c2', c3'}` has `uA4 ⊥ vAB a1 ∥ uY tB1`, so `uA4 ∥ uY (1 - tB1)`!
            have hBne1 : mB a1 ≠ c1' := fun h => by
              obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a1)
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hS : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), mB a1) = ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), c1') :=
                Finset.sum_congr rfl fun d _ => by rw [h]
              have hL : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), mB a1) = ηB a1 b1 * vAB a1 c0 * star (ψ a1 b1 (x0, y0)) := by
                simp_rw [hWB a1 b1]; calc _ = (∑ d, star (vBperp d) * vBperp d) * (ηB a1 b1 * vAB a1 c0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [hvBp, one_mul]
              have hR : ∑ d, star (vBperp d) * W ((c0, d), r1) ((x0, y0), c1') = 0 := by
                have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simp_rw [hW1]; calc _ = (ζ1' * vAperp c0 * star (ψ a1 b1 (x0, y0))) * ∑ d, star (vBperp d) * vB d := by simp only [Fin.sum_univ_two]; ring
                  _ = 0 := by rw [show ∑ d, star (vBperp d) * vB d = 0 from by rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _, mul_zero]
              rw [hL, hR] at hS; exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hc0) (star_ne_zero.mpr hxy0) hS
            have hExQ4 : ∃ (q4 : Bus) (ζ4 : ℂ), q4 ≠ m ∧ q4 ≠ mB a1 ∧ q4 ≠ c1' ∧ ‖ζ4‖ = 1 ∧
                (∀ q, q ≠ m → q ≠ mB a1 → q ≠ c1' → q ≠ q4 → mediatorBlock W r1 q = 0) ∧
                (∀ x y c d, W ((c, d), r1) ((x, y), q4) = ζ4 * uY (1 - tB1) c * vBperp d * star (ψ a1 b1 (x, y))) := by
              rcases hIn1 (mB a1) (hmBne a1) hNZB1 with h | h | h
              · exact (hBne1 h).elim
              · obtain ⟨φ2, hφ2, hEq2⟩ := hMatchA uA2 vBperp ζ2' hζ2' huA2 (fun x y c d => by rw [← hW2, ← h, hWB a1 b1])
                have hu3_orth : ∑ c, star (uY tB1 c) * uA3 c = 0 := by
                  have h1 : star (φ2 * φB1) * ∑ c, star (uY tB1 c) * uA3 c = 0 := by
                    calc _ = ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq2 c, hvAB1_eq c, star_mul', star_mul']; ring
                      _ = 0 := h23orth
                  exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hφ2) (norm_one_ne_zero hφB1)))
                obtain ⟨φ3, hφ3, hEq3⟩ := unit_orth_vec_eq_smul (huY_self tB1) (huY_self (1 - tB1)) huA3 (huY_orth tB1) hu3_orth
                exact ⟨c3', ζ3' * φ3, hc3m, h ▸ hc23.symm, hc13.symm, by simp [hζ3', hφ3],
                  fun q hqm hqB hq1 hq3 => hSuppR1 q hqm hq1 (h ▸ hqB) hq3, fun x y c d => by rw [hW3, hEq3 c]; ring⟩
              · obtain ⟨φ3, hφ3, hEq3⟩ := hMatchA uA3 vBperp ζ3' hζ3' huA3 (fun x y c d => by rw [← hW3, ← h, hWB a1 b1])
                have hu2_orth : ∑ c, star (uY tB1 c) * uA2 c = 0 := by
                  have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  have h1 : star (φ3 * φB1) * ∑ c, star (uY tB1 c) * uA2 c = 0 := by
                    calc _ = ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq3 c, hvAB1_eq c, star_mul', star_mul']; ring
                      _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
                  exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hφ3) (norm_one_ne_zero hφB1)))
                obtain ⟨φ2, hφ2, hEq2⟩ := unit_orth_vec_eq_smul (huY_self tB1) (huY_self (1 - tB1)) huA2 (huY_orth tB1) hu2_orth
                exact ⟨c2', ζ2' * φ2, hc2m, h ▸ hc23, hc12.symm, by simp [hζ2', hφ2],
                  fun q hqm hqB hq1 hq2 => hSuppR1 q hqm hq1 hq2 (h ▸ hqB), fun x y c d => by rw [hW2, hEq2 c]; ring⟩
            obtain ⟨q4, ζ4, hq4m, hq4B, hq4c1, hζ4, hSuppR1_4, hWq4_1⟩ := hExQ4
            -- Check whether `mA b1 = q4` (then `vAp ∥ uY (1 - tB1)` immediately!) OR `mA b1 = c1'` (then `q4` drops out of `ab4_pair_adj_uY_general`!)
            by_cases hAq4 : mA b1 = q4
            · have hOrth : ∑ c, star (uY tB1 c) * vAperp c = 0 := by
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a1 b1 a1 b1; simp [h] at this
                obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                have hS : ∑ c, star (uY tB1 c) * W ((c, d0), r1) ((x0, y0), q4) =
                    ∑ c, star (uY tB1 c) * W ((c, d0), r1) ((x0, y0), mA b1) := Finset.sum_congr rfl fun c _ => by rw [hAq4]
                have hL : ∑ c, star (uY tB1 c) * W ((c, d0), r1) ((x0, y0), q4) = 0 := by
                  simp_rw [hWq4_1]; calc _ = (ζ4 * vBperp d0 * star (ψ a1 b1 (x0, y0))) * ∑ c, star (uY tB1 c) * uY (1 - tB1) c := by simp only [Fin.sum_univ_two]; ring
                    _ = 0 := by rw [huY_orth tB1, mul_zero]
                have hR : ∑ c, star (uY tB1 c) * W ((c, d0), r1) ((x0, y0), mA b1) =
                    (ηA a1 b1 * vBA b1 d0 * star (ψ a1 b1 (x0, y0))) * ∑ c, star (uY tB1 c) * vAperp c := by
                  simp_rw [hWA a1 b1]; simp only [Fin.sum_univ_two]; ring
                -- Note `vBA b1 d0 ≠ 0` since `mA b1 = q4` has `vBp`!
                have hvBA_d0 : vBA b1 d0 ≠ 0 := fun hz => by
                  have hAt := (hWq4_1 x0 y0 0 d0).symm.trans (hAq4 ▸ hWA a1 b1 x0 y0 0 d0)
                  rw [hz] at hAt; simp only [mul_zero, zero_mul] at hAt
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4) (uY_ne_zero (1 - tB1) 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                rw [hL, hR] at hS
                exact (mul_eq_zero.mp hS.symm).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηA a1 b1)) hvBA_d0) (star_ne_zero.mpr hxy0))
              obtain ⟨φp, hφp, hvAp_eq⟩ := unit_orth_vec_eq_smul (huY_self tB1) (huY_self (1 - tB1)) hvAp (huY_orth tB1) hOrth
              exact hvA_of_vAp ⟨1 - tB1, φp, hφp, hvAp_eq⟩
            · have hAc1 : mA b1 = c1' := by
                by_contra hne; exact hNZA1 (hSuppR1_4 (mA b1) (hmAne b1) (hmBneA a1 b1).symm hne hAq4)
              -- Run `ab4_pair_adj_uY_general` with `C = {m, mA b1}`! `mB a1` misses `r2`, and `q4` has `uY (1 - tB1)`!
              let C : Finset Bus := {m, mA b1}
              let η1C : Bus → ℂ := fun q => if q = m then η a1 b1 else ηA a1 b1
              let η2C : Bus → ℂ := fun q => if q = m then η a2 b2 else ηA a2 b2
              let uAC : Bus → Qubit → ℂ := fun q => if q = m then vA else vAperp
              let uBC : Bus → Qubit → ℂ := fun q => if q = m then vB else vBA b1
              exact ab4_pair_adj_uY_general data hW hg hk0ne hz00 hz11 hvA (by simpa using hψ a1 b1 a1 b1)
                (by simpa using hψ a2 b2 a2 b2) (hRowKetZero a1 b1 a2 b2 hne12.symm) (hRowKetZero a2 b2 a1 b1 hne12)
                hGk0_pair (fun c d x y q => by
                  have h := hGk0'_pair c d x y q; simp only [show (1 : Qubit) - 0 = 1 by decide] at h; rw [h]; ring)
                C (by simp [C]) η1C η2C uAC uBC (star (η a1 b1) * η a2 b2)
                (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη a1 b1))) (norm_one_ne_zero (hη a2 b2)))
                (fun q hNot => by
                  simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                  by_cases hqB : q = mB a1
                  · exact Or.inr (Or.inl (hqB ▸ hMissB1))
                  by_cases hqq4 : q = q4
                  · subst hqq4
                    rcases qubit_cases tB1 with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl ⟨ζ4, vBperp, fun x y c d => by simpa [show (1 : Qubit) - 0 = 1 by decide] using hWq4_1 x y c d⟩))
                    · by_cases hq4z : mediatorBlock W r2 q4 = 0
                      · exact Or.inr (Or.inl hq4z)
                      · have hNZq4 : mediatorBlock W r1 q4 ≠ 0 := by
                          intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                          have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                          have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r1) ((x0, y0), q4) = 0 at hAt
                          rw [hWq4_1] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4) (uY_ne_zero (1 - 1) 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                        obtain ⟨vAq, vBq, hvAq, hvBq, hCq⟩ := ab4_row_col_const_ray hAuto (hRow a1 b1) hNZq4
                        obtain ⟨ηq1, ψq1, hηq1, hψq1, hWq1⟩ := hCq r1 (hRow a1 b1) hNZq4
                        obtain ⟨ηq2, ψq2, hηq2, hψq2, hWq2⟩ := hCq r2 (hRow a2 b2) hq4z
                        obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                        have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                        have hEq0 : ∀ x y c d, ηq1 * vAq c * vBq d * star (ψq1 (x, y)) = ζ4 * uY 0 c * vBperp d * star (ψ a1 b1 (x, y)) :=
                          fun x y c d => by simpa [show (1 : Qubit) - 1 = 0 by decide] using (hWq1 x y c d).symm.trans (hWq4_1 x y c d)
                        have hAt0 := hEq0 x0 y0 0 d0
                        have hLne : ηq1 * vAq 0 * vBq d0 * star (ψq1 (x0, y0)) ≠ 0 := hAt0.symm ▸
                          mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4) (uY_ne_zero 0 0)) hd0) (star_ne_zero.mpr hxy0)
                        have hvBq0 : vBq d0 ≠ 0 := fun h => hLne (by simp [h])
                        have hψq10 : ψq1 (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
                        have hPAq : ∀ c, vAq c = (vAq 0 / uY 0 0) * uY 0 c := fun c => by
                          have h1 := hEq0 x0 y0 c d0
                          have hDen : ηq1 * vBq d0 * star (ψq1 (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηq1) hvBq0) (star_ne_zero.mpr hψq10)
                          have hSub : (ηq1 * vBq d0 * star (ψq1 (x0, y0))) * (vAq c * uY 0 0 - vAq 0 * uY 0 c) = 0 := by linear_combination uY 0 0 * h1 - uY 0 c * hAt0
                          rw [div_mul_eq_mul_div, eq_div_iff (uY_ne_zero 0 0)]; exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
                        obtain ⟨φψ, _, hψEq⟩ := (ab4_row_two_cols_match (hRow a2 b2) (hη a2 b2) hηq2 hvA hvB (by simpa using hψ a2 b2 a2 b2)
                          hvAq hvBq hψq2 (hWm a2 b2) hWq2).1
                        exact Or.inr (Or.inr (Or.inr ⟨ηq2 * (vAq 0 / uY 0 0) * star φψ, vBq, fun x y c d => by
                          rw [hWq2, hPAq c, hψEq (x, y), star_mul']; ring⟩))
                  exact Or.inl (hSuppR1_4 q hNot.1 hqB (hAc1 ▸ hNot.2) hqq4))
                (fun q hq => by
                  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · simpa [uBC] using hvB
                  · simpa [uBC, hmAne b1] using hvBA b1)
                (fun q hq x y c d => by
                  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · simpa [η1C, uAC, uBC] using hWm a1 b1 x y c d
                  · simpa [η1C, uAC, uBC, hmAne b1] using hWA a1 b1 x y c d)
                (fun q hq x y c d => by
                  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · simpa [η2C, uAC, uBC] using hWm a2 b2 x y c d
                  · simpa [η2C, uAC, uBC, hmAne b1] using hWA2 x y c d)
                (fun q hq => by
                  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · simp [η1C, η2C, uAC]
                  · simp only [η1C, η2C, uAC, if_neg (hmAne b1)]
                    rw [hARatio, show star (∑ a, star (uY 0 a) * vAperp a) * ∑ a, star (uY 1 a) * vAperp a = -F vA from hF_orth vA vAperp hvA hvAp hvAorth]
                    dsimp only [F]; ring)
      exact hFinish hvA_al hvAB1_al hvAB2_al

end B1TypeIIRankGe3RayAB4SharedStepTop

end SixBirdsQGGR.Verdict
