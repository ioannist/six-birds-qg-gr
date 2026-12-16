import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Disj

/-!
# Diagonal B1 Type II — `ColRayAB4` Disjoint-Pair Subset Classification (`ab4_disj_classify_subsets`)

Under `ColRayAB4 W m` with NO shared pair among `{r 0 0, r 1 0, r 0 1, r 1 1}` (`hNoShared`),
if at least one row `r a0 b0` is `Disjoint PairA` (`¬ IsMonomialCol g (r a0 b0)`), then:
1. `vA = φ • uY t0` and `vAperp = φp • uY (1 - t0)`, AND
2. ALL 12 invalid `Disjoint PairA` subsets `S_P` are impossible (`False`), leaving ONLY the 3 valid
   subsets: `S_P = {(0, 0), (1, 0)}`, `S_P = {(0, 1), (1, 1)}`, or `S_P = Qubit × Qubit`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3RayAB4Disj2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: Normalization of `PairA` to a Fixed `t0` & `MonoA` Forward-Matrix Formula -/

/-- Normalize a non-monomial (`PairA`) column `r0` of `g` to a fixed `t0 : Qubit` so that `k0`
always carries `star (uY t0 a)` and `k1` always carries `star (uY (1 - t0) a)`. -/
lemma ab4_disj_pairA_norm
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r0 : Bus} (hNotMono : ¬ IsMonomialCol g r0) (t0 : Qubit) :
    ∃ (r' k0 k1 : Bus) (s : Qubit) (z00 z10 z01 z11 : ℂ),
      r' ≠ r0 ∧ k0 ≠ k1 ∧
      ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
      z00 * star z01 + z10 * star z11 = 0 ∧
      (∀ a c m', g (c, m') (a, r0) =
        uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0)) ∧
      (∀ a c m', g (c, m') (a, r') =
        uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0)) ∧
      (∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r') ∧
      (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r') := by
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  rcases hgDich r0 with hMono |
      ⟨r', k0, k1, s, t, z00, z10, z01, z11, hr', hk01, hz00, hz10, hz01, hz11, hZorth, hG0, hG', hR0, hR1⟩
  · exact (hNotMono hMono).elim
  · by_cases ht : t = t0
    · subst ht
      exact ⟨r', k0, k1, s, z00, z10, z01, z11, hr', hk01, hz00, hz10, hz01, hz11, hZorth, hG0, hG', hR0, hR1⟩
    · have ht' : t = 1 - t0 := qubit_eq_one_sub_of_ne ht
      have h1t : 1 - t = t0 := by rw [ht']; rcases qubit_cases t0 with rfl | rfl <;> decide
      refine ⟨r', k1, k0, s, z10, z00, z11, z01, hr', hk01.symm, hz10, hz00, hz11, hz01,
        by linear_combination hZorth, ?_, ?_, hR1, hR0⟩
      · intro a c m'
        rw [hG0 a c m', h1t, ht']
        by_cases h1 : m' = k1
        · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
        · by_cases h0 : m' = k0
          · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]
      · intro a c m'
        rw [hG' a c m', h1t, ht']
        by_cases h1 : m' = k1
        · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
        · by_cases h0 : m' = k0
          · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]

/-- On a `MonoA` row `r0 ↦ l0` of `g` (`W'_{l0, q} = (U ⊗ I) W_{r0, q}`), compute the exact
Bob-contracted Alice `2×2` matrix of `W'_{l0, q1} * ω * (W'_{l0, q2})ᴴ`. -/
lemma ab4_disj_mono_fwd_term
    {ctx : QuantumContext B} {W : JointMat} {g : SiteMat}
    (hgUnitR : g * gᴴ = 1)
    {r0 l0 q1 q2 : Bus} {U : CMatrix Qubit Qubit}
    (hUR : U * Uᴴ = 1)
    (hColG : ∀ a c m', g (c, m') (a, r0) = if m' = l0 then U c a else 0)
    {η1 η2 : ℂ} {vA1 vB1 vA2 vB2 : Qubit → ℂ} {ψ : Path → ℂ}
    (hvB1 : ∑ d : Qubit, star (vB1 d) * vB1 d = 1)
    (hvB2 : ∑ d : Qubit, star (vB2 d) * vB2 d = 1)
    (hP : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 = (4 : ℂ)⁻¹)
    (hW1 : ∀ x y c d, W ((c, d), r0) ((x, y), q1) = η1 * vA1 c * vB1 d * star (ψ (x, y)))
    (hW2 : ∀ x y c d, W ((c, d), r0) ((x, y), q2) = η2 * vA2 c * vB2 d * star (ψ (x, y)))
    (a1 a2 : Qubit) :
    ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB1 d1) *
      (mediatorBlock (localLiftA g * W) l0 q1 * ctx.ω.matrix *
        (mediatorBlock (localLiftA g * W) l0 q2)ᴴ) (a1, d1) (a2, d2) * vB2 d2 =
    (4 : ℂ)⁻¹ * (η1 * star η2) * (U.mulVec vA1 a1 * star (U.mulVec vA2 a2)) := by
  have hL0 : ∀ c d x y q, (localLiftA g * W) ((c, d), l0) ((x, y), q) =
      ∑ a' : Qubit, U c a' * W ((a', d), r0) ((x, y), q) := by
    intro c d x y q
    rw [localLiftA_mul_apply, Finset.sum_eq_single r0]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a' c l0, if_pos rfl]
    · intro k _ hk; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hUR hColG a' c k hk, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ r0)).elim
  have hE1 : ∀ c d x y, (localLiftA g * W) ((c, d), l0) ((x, y), q1) =
      η1 * U.mulVec vA1 c * vB1 d * star (ψ (x, y)) := by
    intro c d x y; rw [hL0]; simp_rw [hW1]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hE2 : ∀ c d x y, (localLiftA g * W) ((c, d), l0) ((x, y), q2) =
      η2 * U.mulVec vA2 c * vB2 d * star (ψ (x, y)) := by
    intro c d x y; rw [hL0]; simp_rw [hW2]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hHerm : ∀ x1 x2 : Path, star (ctx.ω.matrix x2 x1) = ctx.ω.matrix x1 x2 := fun x1 x2 => by
    have h := congrFun (congrFun ctx.ω.positive.1.eq x1) x2
    simpa [Matrix.conjTranspose_apply] using h
  have hP' : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 = (4 : ℂ)⁻¹ := hP
  have hPconj : ∑ x1 : Path, ∑ x2 : Path, ψ x2 * ctx.ω.matrix x1 x2 * star (ψ x1) = (4 : ℂ)⁻¹ := by
    rw [← hP']
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  have hPswap : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 =
      ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 := rfl
  -- Note `(W'_{l0, q1} * ω * (W'_{l0, q2})ᴴ)_{(a1,d1),(a2,d2)}` has `star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2`!
  have hCalc :
      ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB1 d1) *
        (mediatorBlock (localLiftA g * W) l0 q1 * ctx.ω.matrix *
          (mediatorBlock (localLiftA g * W) l0 q2)ᴴ) (a1, d1) (a2, d2) * vB2 d2 =
      (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) *
      (η1 * star η2) * (U.mulVec vA1 a1 * star (U.mulVec vA2 a2)) *
      (∑ d1 : Qubit, star (vB1 d1) * vB1 d1) * (∑ d2 : Qubit, star (vB2 d2) * vB2 d2) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type,
      hE1, hE2, Fin.sum_univ_two, star_mul', star_star]; ring
  rw [hCalc, hP', hvB1, hvB2, mul_one, mul_one]

/-- On a `PairA` row `r0` (normalized to `t0`, paired with `r'` into `{k0, k1}` where `r'` misses `q1`),
if `W_{r0, q1}` has Alice ray `φ1 • uY t0` and `W_{r0, q2}` has Alice ray `vA2`, then `W'_{k1, q1} = 0`,
and on `k0` the `uY`-diagonal of `W'_{k0, q1} * ω * (W'_{k0, q2})ᴴ` (contracted with `vB1, vB2`) equals
`(if u = s then (1/4) * η1 * star η2 * φ1 * star ⟨uY t0 | vA2⟩ else 0)`! -/
lemma ab4_disj_pairA_fwd_uY_diag
    {ctx : QuantumContext B} {W : JointMat} {g : SiteMat}
    {r0 r' k0 k1 q1 q2 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φ1 η1 η2 : ℂ}
    {vB1 vA2 vB2 : Qubit → ℂ} {ψ : Path → ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1) (hz00 : ‖z00‖ = 1)
    (hvB1 : ∑ d : Qubit, star (vB1 d) * vB1 d = 1)
    (hvB2 : ∑ d : Qubit, star (vB2 d) * vB2 d = 1)
    (hP : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 = (4 : ℂ)⁻¹)
    (hW1 : ∀ x y c d, W ((c, d), r0) ((x, y), q1) = η1 * (φ1 * uY t0 c) * vB1 d * star (ψ (x, y)))
    (hWr'1 : mediatorBlock W r' q1 = 0)
    (hW2 : ∀ x y c d, W ((c, d), r0) ((x, y), q2) = η2 * vA2 c * vB2 d * star (ψ (x, y)))
    (hColG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (u : Qubit) :
    ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB1 d1) *
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY u c1) *
        (mediatorBlock (localLiftA g * W) k0 q1 * ctx.ω.matrix *
          (mediatorBlock (localLiftA g * W) k0 q2)ᴴ) (c1, d1) (c2, d2) * uY u c2) * vB2 d2 =
    (if u = s then (4 : ℂ)⁻¹ * (η1 * star η2) * φ1 * star (∑ a : Qubit, star (uY t0 a) * vA2 a) else 0) := by
  have huY_self : ∑ a : Qubit, star (uY t0 a) * uY t0 a = 1 := by simpa using uY_orth t0 t0
  simp_rw [pairA_col_uY_diag_r'_zero hr' hk01 hColG0 hColG0' hRowG0 hRowG1 hWr'1 u]
  have hA1 : ∀ d1 p1, ∑ a1 : Qubit, star (uY t0 a1) * W ((a1, d1), r0) (p1, q1) =
      η1 * φ1 * vB1 d1 * star (ψ p1) := by
    intro d1 ⟨x1, y1⟩
    simp_rw [hW1]
    calc ∑ a1 : Qubit, star (uY t0 a1) * (η1 * (φ1 * uY t0 a1) * vB1 d1 * star (ψ (x1, y1)))
        = (∑ a1 : Qubit, star (uY t0 a1) * uY t0 a1) * (η1 * φ1 * vB1 d1 * star (ψ (x1, y1))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => by ring
      _ = η1 * φ1 * vB1 d1 * star (ψ (x1, y1)) := by rw [huY_self, one_mul]
  have hA2 : ∀ d2 p2, ∑ a2 : Qubit, star (uY t0 a2) * W ((a2, d2), r0) (p2, q2) =
      (∑ a2 : Qubit, star (uY t0 a2) * vA2 a2) * (η2 * vB2 d2 * star (ψ p2)) := by
    intro d2 ⟨x2, y2⟩
    simp_rw [hW2]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a2 _ => by ring
  simp_rw [hA1, hA2]
  by_cases hus : u = s
  · rw [if_pos hus, if_pos hus, hz00]
    have hCalc :
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB1 d1) *
          (((1 : ℝ) ^ 2 : ℝ) * ∑ p1 : Path, ∑ p2 : Path,
            (η1 * φ1 * vB1 d1 * star (ψ p1)) * ctx.ω.matrix p1 p2 *
              star ((∑ a2 : Qubit, star (uY t0 a2) * vA2 a2) * (η2 * vB2 d2 * star (ψ p2)))) * vB2 d2 =
        (∑ p1 : Path, ∑ p2 : Path, star (ψ p1) * ctx.ω.matrix p1 p2 * ψ p2) *
          (η1 * star η2) * φ1 * star (∑ a2 : Qubit, star (uY t0 a2) * vA2 a2) *
          (∑ d1 : Qubit, star (vB1 d1) * vB1 d1) * (∑ d2 : Qubit, star (vB2 d2) * vB2 d2) := by
      simp only [one_pow, Complex.ofReal_one, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
        star_mul', star_star]; ring
    rw [hCalc, hP, hvB1, hvB2, mul_one, mul_one]
  · rw [if_neg hus, if_neg hus]
    simp

/-- Helper: if `W_{r0, q2} = 0` on a `PairA` row `r0` (paired with `r'` into `{k0, k1}` where
`W_{r', q1} = 0`), then the `uY`-diagonal of `W'_{k0, q1} * ω * (W'_{k0, q2})ᴴ` is ZERO! -/
lemma ab4_disj_pairA_fwd_uY_diag_zero
    {ctx : QuantumContext B} {W : JointMat} {g : SiteMat}
    {r0 r' k0 k1 q1 q2 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hWr'1 : mediatorBlock W r' q1 = 0)
    (hWr02 : mediatorBlock W r0 q2 = 0)
    (hColG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (u d1 d2 : Qubit) :
    ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY u c1) *
      (mediatorBlock (localLiftA g * W) k0 q1 * ctx.ω.matrix *
        (mediatorBlock (localLiftA g * W) k0 q2)ᴴ) (c1, d1) (c2, d2) * uY u c2 = 0 := by
  rw [pairA_col_uY_diag_r'_zero hr' hk01 hColG0 hColG0' hRowG0 hRowG1 hWr'1 u d1 d2]
  have hZ : ∀ p2, ∑ a2 : Qubit, star (uY t0 a2) * W ((a2, d2), r0) (p2, q2) = 0 := fun ⟨x2, y2⟩ =>
    Finset.sum_eq_zero fun a2 _ => by
      have hz : W ((a2, d2), r0) ((x2, y2), q2) = 0 := congrFun (congrFun hWr02 (a2, d2)) (x2, y2)
      rw [hz, mul_zero]
  simp_rw [hZ]; simp

/-! ### Section 2: Elimination of All 12 Invalid `Disjoint PairA` Subsets `S_P` -/

/-- Helper: a single nonzero rank-1 outer product `c • |u⟩⟨v|` (`‖c‖ = 1`, `u, v` unit) cannot be zero. -/
lemma outer_unit_smul_ne_zero {c : ℂ} {u v : Qubit → ℂ}
    (hc : ‖c‖ = 1) (hu : ∑ i : Qubit, star (u i) * u i = 1) (hv : ∑ j : Qubit, star (v j) * v j = 1) :
    c • Matrix.vecMulVec u (star v) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := unit_vec_ne_zero hu
  obtain ⟨j, hj⟩ := unit_vec_ne_zero hv
  have hAt := congrFun (congrFun h0 i) j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, smul_eq_mul] at hAt
  exact mul_ne_zero (norm_one_ne_zero hc) (mul_ne_zero hi (star_ne_zero.mpr hj)) hAt

/-- Helper: if `c0 • |u0⟩⟨v0| + c1 • |u1⟩⟨v1| = 0` with `‖c0‖ = ‖c1‖ = 1` and unit `u0, v0, u1, v1`,
and `d0 • |u0⟩⟨v0| + d1 • |u1⟩⟨v1| = 0`, then `c0 * d1 = c1 * d0`. -/
lemma outer_two_ratio_eq {c0 c1 d0 d1 : ℂ} {u0 v0 u1 v1 : Qubit → ℂ}
    (hu0 : ∑ i : Qubit, star (u0 i) * u0 i = 1) (hv0 : ∑ j : Qubit, star (v0 j) * v0 j = 1)
    (h1 : c0 • Matrix.vecMulVec u0 (star v0) + c1 • Matrix.vecMulVec u1 (star v1) = 0)
    (h2 : d0 • Matrix.vecMulVec u0 (star v0) + d1 • Matrix.vecMulVec u1 (star v1) = 0) :
    c0 * d1 = c1 * d0 := by
  obtain ⟨i, hi⟩ := unit_vec_ne_zero hu0
  obtain ⟨j, hj⟩ := unit_vec_ne_zero hv0
  have h1ij := congrFun (congrFun h1 i) j
  have h2ij := congrFun (congrFun h2 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.zero_apply, smul_eq_mul] at h1ij h2ij
  have hMul : (c0 * d1 - c1 * d0) * (u0 i * star (v0 j)) = 0 := by
    linear_combination d1 * h1ij - c1 * h2ij
  have hSub := (mul_eq_zero.mp hMul).resolve_right (mul_ne_zero hi (star_ne_zero.mpr hj))
  linear_combination hSub

/-- Helper: on a Closed `4×4` phase table `vA, vB, vAB : Qubit → Qubit → ℂ` (relative to `m`)
satisfying `vA 0 b + vA 1 b = 0`, `vB a 0 + vB a 1 = 0`, and pairwise orthogonality of
`1, vA, vB, vAB`, we ALWAYS have `vA a 0 * star (vAB a 0) + vA a 1 * star (vAB a 1) = 0`! -/
lemma closed_4x4_wAB_same_a_opp
    {vA vB vAB : Qubit → Qubit → ℂ}
    (hvA : ∀ a b, ‖vA a b‖ = 1) (hvB : ∀ a b, ‖vB a b‖ = 1) (_hvAB : ∀ a b, ‖vAB a b‖ = 1)
    (hA : ∀ b, vA 0 b + vA 1 b = 0) (hB : ∀ a, vB a 0 + vB a 1 = 0)
    (hOrth1AB : ∑ a : Qubit, ∑ b : Qubit, vAB a b = 0)
    (hOrthAAB : ∑ a : Qubit, ∑ b : Qubit, vA a b * star (vAB a b) = 0)
    (hOrthBAB : ∑ a : Qubit, ∑ b : Qubit, vB a b * star (vAB a b) = 0)
    (hOrthAB : ∑ a : Qubit, ∑ b : Qubit, vA a b * star (vB a b) = 0)
    (a0 : Qubit) :
    vA a0 0 * star (vAB a0 0) + vA a0 1 * star (vAB a0 1) = 0 := by
  have hA0 : vA 1 0 = -vA 0 0 := by linear_combination hA 0
  have hA1 : vA 1 1 = -vA 0 1 := by linear_combination hA 1
  have hB0 : vB 0 1 = -vB 0 0 := by linear_combination hB 0
  have hB1 : vB 1 1 = -vB 1 0 := by linear_combination hB 1
  simp only [Fin.sum_univ_two, hA0, hA1, hB0, hB1] at hOrth1AB hOrthAAB hOrthBAB hOrthAB
  have hFac : (vA 0 0 - vA 0 1) * (star (vB 0 0) - star (vB 1 0)) = 0 := by
    have : (vA 0 0 - vA 0 1) * (star (vB 0 0) - star (vB 1 0)) =
        vA 0 0 * star (vB 0 0) + vA 0 1 * star (-vB 0 0) + (-vA 0 0 * star (vB 1 0) + -vA 0 1 * star (-vB 1 0)) := by
      simp only [star_neg]; ring
    rw [this, hOrthAB]
  rcases mul_eq_zero.mp hFac with hEqA | hEqB
  · -- `vA 0 0 = vA 0 1`
    have hAeq : vA 0 1 = vA 0 0 := by linear_combination -hEqA
    have hSum0 : vAB 0 0 + vAB 0 1 = 0 := by
      have h1 : vA 0 0 * (star (vAB 0 0) + star (vAB 0 1) - star (vAB 1 0) - star (vAB 1 1)) = 0 := by
        rw [hAeq] at hOrthAAB; linear_combination hOrthAAB
      have h2 := (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero (hvA 0 0))
      have h3 : star (vAB 0 0) + star (vAB 0 1) + star (vAB 1 0) + star (vAB 1 1) = 0 := by
        have := congrArg star hOrth1AB; simp only [star_add, star_zero] at this; linear_combination this
      have h4 : (2 : ℂ) * (star (vAB 0 0) + star (vAB 0 1)) = 0 := by linear_combination h2 + h3
      have h5 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have h6 := congrArg star h5; simp only [star_add, star_star, star_zero] at h6; exact h6
    have hSum1 : vAB 1 0 + vAB 1 1 = 0 := by linear_combination hOrth1AB - hSum0
    rcases qubit_cases a0 with rfl | rfl
    · rw [hAeq]
      have : star (vAB 0 0) + star (vAB 0 1) = 0 := by
        have := congrArg star hSum0; simp only [star_add, star_zero] at this; exact this
      linear_combination vA 0 0 * this
    · rw [hA0, hA1, hAeq]
      have : star (vAB 1 0) + star (vAB 1 1) = 0 := by
        have := congrArg star hSum1; simp only [star_add, star_zero] at this; exact this
      linear_combination -vA 0 0 * this
  · -- `vB 0 0 = vB 1 0`
    have hBeq : vB 1 0 = vB 0 0 := by
      have := congrArg star hEqB; simp only [star_sub, star_star, star_zero] at this; linear_combination -this
    have hSumB : vAB 0 0 + vAB 1 0 = 0 ∧ vAB 0 1 + vAB 1 1 = 0 := by
      have h1 : vB 0 0 * (star (vAB 0 0) - star (vAB 0 1) + star (vAB 1 0) - star (vAB 1 1)) = 0 := by
        rw [hBeq] at hOrthBAB; linear_combination hOrthBAB
      have h2 := (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero (hvB 0 0))
      have h3 : star (vAB 0 0) + star (vAB 0 1) + star (vAB 1 0) + star (vAB 1 1) = 0 := by
        have := congrArg star hOrth1AB; simp only [star_add, star_zero] at this; linear_combination this
      have h4 : (2 : ℂ) * (star (vAB 0 0) + star (vAB 1 0)) = 0 := by linear_combination h2 + h3
      have h5 : star (vAB 0 0) + star (vAB 1 0) = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have h6 : star (vAB 0 1) + star (vAB 1 1) = 0 := by linear_combination h3 - h5
      exact ⟨by have := congrArg star h5; simp only [star_add, star_star, star_zero] at this; exact this,
             by have := congrArg star h6; simp only [star_add, star_star, star_zero] at this; exact this⟩
    have hS0 : star (vAB 1 0) = -star (vAB 0 0) := by
      have := congrArg star hSumB.1; simp only [star_add, star_zero] at this; linear_combination this
    have hS1 : star (vAB 1 1) = -star (vAB 0 1) := by
      have := congrArg star hSumB.2; simp only [star_add, star_zero] at this; linear_combination this
    rw [hS0, hS1] at hOrthAAB
    have h2 : (2 : ℂ) * (vA 0 0 * star (vAB 0 0) + vA 0 1 * star (vAB 0 1)) = 0 := by
      linear_combination hOrthAAB
    have h0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rcases qubit_cases a0 with rfl | rfl
    · exact h0
    · rw [hA0, hA1, hS0, hS1]; linear_combination h0

/-- **Main Subset Classification Theorem (`ab4_disj_classify_subsets`):**
Under `ColRayAB4 W m` with `hNoShared` and at least one non-monomial row `r a0 b0`:
1. `vA = φ • uY t0` and `vAperp = φp • uY (1 - t0)`, AND
2. ALL 12 invalid `Disjoint PairA` subsets are impossible, so ONLY the 3 valid patterns remain:
   - `MonoA` on `{r 0 0, r 1 0}` and `PairA` on `{r 0 1, r 1 1}`, OR
   - `PairA` on `{r 0 0, r 1 0}` and `MonoA` on `{r 0 1, r 1 1}`, OR
   - `PairA` on all 4 rows `{r 0 0, r 1 0, r 0 1, r 1 1}`. -/
private theorem ab4_disj_classify_A1
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hAuto : AutoStateRankGe3 W) {g : SiteMat} (hg : localLiftA g ∈ ctx.G) {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (_hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmBneA : ∀ a b, mB a ≠ mA b)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k : Bus, ∀ c1 c2 x1 x2 : Qubit, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hExPair : ∃ a0 b0, ¬ IsMonomialCol g (r a0 b0))
    (hgUnitR : g * gᴴ = 1)
    (hP : ∀ a b : Qubit, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    {t0 : Qubit} {φ φp : ℂ} (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1)
    (hvA_eq : ∀ c : Qubit, vA c = φ * uY t0 c)
    (hvAp_eq : ∀ c : Qubit, vAperp c = φp * uY (1 - t0) c)
    (huYne0 : ∀ q : Qubit, uY q 0 ≠ 0)
    (huY_self : ∀ q : Qubit, ∑ c : Qubit, star (uY q c) * uY q c = 1)
    (huY_orth01 : ∑ c : Qubit, star (uY t0 c) * uY (1 - t0) c = 0)
    (huY_orth10 : ∑ c : Qubit, star (uY (1 - t0) c) * uY t0 c = 0)
    (hPairData : ∀ a b : Qubit, ¬ IsMonomialCol g (r a b) →
      ∃ (r' k k' : Bus) (s : Qubit) (z00 z10 z01 z11 : ℂ),
        r' ≠ r a b ∧ k ≠ k' ∧ (∀ a' b', r' ≠ r a' b') ∧
        ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
        z00 * star z01 + z10 * star z11 = 0 ∧
        (∀ x c m', g (c, m') (x, r a b) =
          uY s c * (if m' = k then z00 * star (uY t0 x) else if m' = k' then z10 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c m', g (c, m') (x, r') =
          uY (1 - s) c * (if m' = k then z01 * star (uY t0 x) else if m' = k' then z11 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c i', g (c, k) (x, i') ≠ 0 → i' = r a b ∨ i' = r') ∧
        (∀ x c i', g (c, k') (x, i') ≠ 0 → i' = r a b ∨ i' = r'))
    {kOut : Qubit → Qubit → Bus}
    (hkOut_zero : ∀ a b row, row ≠ kOut a b → ∀ c d x y,
      ∑ a' : Qubit, g (c, row) (a', r a b) * W ((a', d), r a b) ((x, y), m) = 0)
    (hkOut_nz : ∀ a b, ∃ c x, g (c, kOut a b) (x, r a b) ≠ 0)
    (hkOut_inj : ∀ a1 b1 a2 b2 : Qubit, kOut a1 b1 = kOut a2 b2 → a1 = a2 ∧ b1 = b2)
    {Umono : Qubit → Qubit → CMatrix Qubit Qubit}
    (hUmonoL : ∀ a b, (Umono a b)ᴴ * Umono a b = 1)
    (hUmonoR : ∀ a b, Umono a b * (Umono a b)ᴴ = 1)
    (hUmonoG : ∀ a b, IsMonomialCol g (r a b) →
      ∀ x c m', g (c, m') (x, r a b) = if m' = kOut a b then Umono a b c x else 0)
    (hFwdSum4 : ∀ (q : Bus), q ≠ m →
      ∑ a : Qubit, ∑ b : Qubit,
        mediatorBlock (localLiftA g * W) (kOut a b) m * ctx.ω.matrix *
          (mediatorBlock (localLiftA g * W) (kOut a b) q)ᴴ = 0)
    (hFwd_mA0 : ∑ a : Qubit, ∑ b : Qubit,
      (if IsMonomialCol g (r a b) then
        (η a b * star (ηA a b)) • Matrix.vecMulVec ((Umono a b).mulVec vA) (star ((Umono a b).mulVec vAperp))
      else 0) = 0)
    (hKill1 : ∀ a1 b1 : Qubit, IsMonomialCol g (r a1 b1) →
      (∀ a b, (a, b) ≠ (a1, b1) → ¬ IsMonomialCol g (r a b)) → False)
    (hmAeq : mA 0 = mA 1) (hvBAeq : vBA 1 = vBA 0)
    (hmBeq : mB 0 = mB 1) (hvABeq : vAB 1 = vAB 0) :
    (IsMonomialCol g (r 0 0) ∧ IsMonomialCol g (r 1 0) ∧ ¬ IsMonomialCol g (r 0 1) ∧ ¬ IsMonomialCol g (r 1 1)) ∨
    (¬ IsMonomialCol g (r 0 0) ∧ ¬ IsMonomialCol g (r 1 0) ∧ IsMonomialCol g (r 0 1) ∧ IsMonomialCol g (r 1 1)) ∨
    (∀ a b : Qubit, ¬ IsMonomialCol g (r a b)) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  let X : Qubit → Qubit → CMatrix Qubit Qubit := fun a b =>
    Matrix.vecMulVec ((Umono a b).mulVec vA) (star ((Umono a b).mulVec vAperp))
  have hX_frob : ∀ a b, ∑ i : Qubit, ∑ j : Qubit, ‖X a b i j‖ ^ 2 = 1 := fun a b =>
    outer_unit_frob_one (unit_mulVec_unit (hUmonoL a b) hvA) (unit_mulVec_unit (hUmonoL a b) hvAp)
  obtain ⟨hPhaseRel, mAB, vA4, vB4, ηAB, hmAB_m, hmAB_B, hmAB_A, hSuppAB, hvA4, hvB4, hηAB, hWAB,
    _, _, _, hP_m_AB_raw, hP_B_AB_raw, hP_A_AB_raw⟩ :=
    ab4_closed_4x4_phases data hW hAuto hrInj hSupp hvA hvB hη hψ hP hWm hRow
      hvBp hmBne hvAB hηB hηBorth hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
  have hψN : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1 := fun a b => by simpa using hψ a b a b
  have hSuppB0 : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mB 0) = 0 :=
    ab4_col_supp_eq_four_of_full (ctx.hG_unit W hW).1 hrInj (fun a _ => hvAB a) (fun _ _ => hvBp) hηB hψN
      (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq]; exact hWB 1 b x y c d)
  have hSuppA0 : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 :=
    ab4_col_supp_eq_four_of_full (ctx.hG_unit W hW).1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψN
      (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
  -- Wait: align `vAB 0` and `vA4` to `{uY t0, uY (1 - t0)}` via `ab4_disjoint_pairA_align` on `hExPair`!
  have ⟨a0, b0, hNM0⟩ := hExPair
  obtain ⟨r', k, k', s, z00, z10, z01, z11, hr', hkk', hr'_miss, hz00, hz10, _, _, _, hG0, hG', hR0, hR1⟩ :=
    hPairData a0 b0 hNM0
  have hWr'_B : mediatorBlock W r' (mB 0) = 0 := hSuppB0 r' hr'_miss
  have hWr'_AB : mediatorBlock W r' mAB = 0 := hSuppAB r' hr'_miss
  have hWB0_eq : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB 0) =
      ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) := fun a b x y c d => by
    rcases qubit_cases a with rfl | rfl
    · exact hWB 0 b x y c d
    · rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d
  have hAlignB : ∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY tB c :=
    uY_align_of_orth (hvAB 0) (ab4_disjoint_pairA_align data hW hg hr' hkk' hz00 hz10 (hηB a0 b0) hvBp
      (by simpa using hψ a0 b0 a0 b0) (hWB0_eq a0 b0) hWr'_B hG0 hG' hR0 hR1)
  have hAlignAB : ∃ (tAB : Qubit) (φAB : ℂ), ‖φAB‖ = 1 ∧ ∀ c, vA4 c = φAB * uY tAB c :=
    uY_align_of_orth hvA4 (ab4_disjoint_pairA_align data hW hg hr' hkk' hz00 hz10 (hηAB a0 b0) hvB4
      (by simpa using hψ a0 b0 a0 b0) (hWAB a0 b0) hWr'_AB hG0 hG' hR0 hR1)
  obtain ⟨tB, φB, hφB, hvAB0_eq⟩ := hAlignB
  obtain ⟨tAB, φAB, hφAB, hvA4_eq⟩ := hAlignAB
  -- Moreover, `tB ≠ tAB`! Why? Because on `RowRayAB4 W (r 0 0)`, `{m, mA 0, mB 0, mAB}` form an ONB!
  -- `m` has `uY t0 ⊗ vB`, `mA 0` has `uY (1-t0) ⊗ vBA 0`, `mB 0` has `uY tB ⊗ vBp`, `mAB` has `uY tAB ⊗ vB4`!
  -- Wait: if `tB = t0` and `tAB = t0`, then `m, mB 0, mAB` are 3 orthogonal vectors in the 2D subspace `uY t0 ⊗ ℂ²`, IMPOSSIBLE!
  -- If `tB = 1 - t0` and `tAB = 1 - t0`, then `mA 0, mB 0, mAB` are 3 orthogonal vectors in the 2D subspace `uY (1-t0) ⊗ ℂ²`, IMPOSSIBLE!
  have htB_ne_tAB : tB ≠ tAB := by
    intro hEq; subst hEq
    -- On `r 0 0`, the 4 columns `{m, mA 0, mB 0, mAB}` satisfy `∑_q |⟨uY tB, d | ket(q)⟩|² ≤ ...` — even simpler:
    -- by `W * Wᴴ = 1` at `((uY tB, 0), r 0 0)`? No, `RowRayAB4 W (r 0 0)` has `∑_q W_{r00, q} W_{r00, q}ᴴ = I_4`,
    -- so `Tr((|uY tB⟩⟨uY tB| ⊗ I_B) * ∑_q |ket_q⟩⟨ket_q|) = 2`!
    -- Each column with Alice ray `uY tB` contributes `1`, each with `uY (1 - tB)` contributes `0`!
    -- So 3 columns with `uY tB` would give `3 ≤ 2`, contradiction!
    have hUnit := (ctx.hG_unit W hW).2
    -- Compute `∑ q ∈ {m, mA 0, mB 0, mAB}, ∑ c1 c2 d, star (uY tB c1) * (∑ p, W((c1,d),r00)(p,q) * star (W((c2,d),r00)(p,q))) * uY tB c2`
    have hSumDiag : ∀ c1 c2 d : Qubit,
        ∑ q : Bus, ∑ p : Path, W ((c1, d), r 0 0) (p, q) * star (W ((c2, d), r 0 0) (p, q)) =
          if c1 = c2 then 1 else 0 := by
      intro c1 c2 d
      have h := congrFun (congrFun hUnit ((c1, d), r 0 0)) ((c2, d), r 0 0)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using h
    -- Compute the trace over `(uY tB, d)` of `I` = 2:
    have hTr2 : ∑ q : Bus, ∑ d : Qubit, ∑ p : Path,
        ‖∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) (p, q)‖ ^ 2 = 2 := by
      have hC : ∑ q : Bus, ∑ d : Qubit, ∑ p : Path,
          (∑ c1 : Qubit, star (uY tB c1) * W ((c1, d), r 0 0) (p, q)) *
          star (∑ c2 : Qubit, star (uY tB c2) * W ((c2, d), r 0 0) (p, q)) = (2 : ℂ) := by
        have hSwap :
            ∑ q : Bus, ∑ d : Qubit, ∑ p : Path,
              (∑ c1 : Qubit, star (uY tB c1) * W ((c1, d), r 0 0) (p, q)) *
              star (∑ c2 : Qubit, star (uY tB c2) * W ((c2, d), r 0 0) (p, q)) =
            ∑ d : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY tB c1) * uY tB c2 *
              (∑ q : Bus, ∑ p : Path, W ((c1, d), r 0 0) (p, q) * star (W ((c2, d), r 0 0) (p, q))) := by
          have h1 : ∀ q : Bus, ∑ d : Qubit, ∑ p : Path,
              (∑ c1 : Qubit, star (uY tB c1) * W ((c1, d), r 0 0) (p, q)) *
              star (∑ c2 : Qubit, star (uY tB c2) * W ((c2, d), r 0 0) (p, q)) =
              ∑ d : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY tB c1) * uY tB c2 *
                ∑ p : Path, W ((c1, d), r 0 0) (p, q) * star (W ((c2, d), r 0 0) (p, q)) := fun q => by
            simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c2 _ => ?_
          rw [← Finset.mul_sum]
        rw [hSwap]
        simp_rw [hSumDiag]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          huY_self tB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
      have hRe := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.re_ofNat] at hRe
      rw [← hRe]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    -- Helper: any column `q` with `W_{r00, q} = η' * (φ' • uY tB) ⊗ vB' ⊗ ⟨ψ 0 0|` contributes `1` to the sum!
    have hCol1 : ∀ (q : Bus) (η' φ' : ℂ) (vB' : Qubit → ℂ),
        ‖η'‖ = 1 → ‖φ'‖ = 1 → (∑ d, star (vB' d) * vB' d = 1) →
        (∀ x y c d, W ((c, d), r 0 0) ((x, y), q) = η' * (φ' * uY tB c) * vB' d * star (ψ 0 0 (x, y))) →
        ∑ d : Qubit, ∑ p : Path, ‖∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) (p, q)‖ ^ 2 = 1 := by
      intro q η' φ' vB' hη' hφ' hvB' hWq
      have hIn : ∀ d x y, ∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) ((x, y), q) =
          η' * φ' * vB' d * star (ψ 0 0 (x, y)) := by
        intro d x y; simp_rw [hWq]
        calc ∑ c, star (uY tB c) * (η' * (φ' * uY tB c) * vB' d * star (ψ 0 0 (x, y)))
            = (∑ c, star (uY tB c) * uY tB c) * (η' * φ' * vB' d * star (ψ 0 0 (x, y))) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = _ := by rw [huY_self tB, one_mul]
      have hN : ∀ d p, ‖∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) (p, q)‖ ^ 2 =
          ‖vB' d‖ ^ 2 * ‖ψ 0 0 p‖ ^ 2 := fun d ⟨x, y⟩ => by
        rw [hIn d x y, norm_mul, norm_mul, norm_mul, hη', hφ', norm_star]; ring
      simp_rw [hN, ← Finset.mul_sum, ← Finset.sum_mul]
      have hNorm1 : ∀ (n : Type) [Fintype n] (v : n → ℂ), (∑ i, star (v i) * v i = 1) → ∑ i, ‖v i‖ ^ 2 = 1 := by
        intro n _ v hv; have hRe := congrArg Complex.re hv; simp only [Complex.re_sum, Complex.one_re] at hRe
        rw [← hRe]; refine Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hNorm1 Qubit vB' hvB', hNorm1 Path (ψ 0 0) (by simpa using hψ 0 0 0 0), mul_one]
    have hGe3 : ∀ (q0 : Bus) (η' φ' : ℂ) (vB' : Qubit → ℂ),
        q0 ≠ mB 0 → q0 ≠ mAB → ‖η'‖ = 1 → ‖φ'‖ = 1 → (∑ d, star (vB' d) * vB' d = 1) →
        (∀ x y c d, W ((c, d), r 0 0) ((x, y), q0) = η' * (φ' * uY tB c) * vB' d * star (ψ 0 0 (x, y))) → False := by
      intro q0 η' φ' vB' hq0B hq0AB hη' hφ' hvB' hWq0
      let S3 : Finset Bus := {q0, mB 0, mAB}
      have hLe : ∑ q ∈ S3, ∑ d : Qubit, ∑ p : Path,
          ‖∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) (p, q)‖ ^ 2 ≤ 2 := by
        rw [← hTr2]
        exact Finset.sum_le_univ_sum_of_nonneg fun q =>
          Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun p _ => sq_nonneg _
      have hSum3 : ∑ q ∈ S3, ∑ d : Qubit, ∑ p : Path,
          ‖∑ c : Qubit, star (uY tB c) * W ((c, d), r 0 0) (p, q)‖ ^ 2 = 3 := by
        simp only [S3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          hq0B, hq0AB, hmAB_B.symm, or_self, not_false_eq_true, Finset.sum_singleton]
        rw [hCol1 q0 η' φ' vB' hη' hφ' hvB' hWq0,
            hCol1 (mB 0) (ηB 0 0) φB vBperp (hηB 0 0) hφB hvBp (fun x y c d => by rw [hWB 0 0, hvAB0_eq c]),
            hCol1 mAB (ηAB 0 0) φAB vB4 (hηAB 0 0) hφAB hvB4 (fun x y c d => by rw [hWAB 0 0, hvA4_eq c])]
        norm_num
      linarith
    by_cases ht : tB = t0
    · subst ht
      exact hGe3 m (η 0 0) φ vB (hmBne 0).symm hmAB_m.symm (hη 0 0) hφ hvB (fun x y c d => by rw [hWm 0 0, hvA_eq c])
    · have ht' : tB = 1 - t0 := qubit_eq_one_sub_of_ne ht
      subst ht'
      exact hGe3 (mA 0) (ηA 0 0) φp (vBA 0) (hmBneA 0 0).symm hmAB_A.symm (hηA 0 0) hφp (hvBA 0)
        (fun x y c d => by rw [hWA 0 0, hvAp_eq c])
  -- Now unify the TWO orientations (`tB = t0 ∧ tAB = 1 - t0` vs `tB = 1 - t0 ∧ tAB = t0`)!
  -- Define `(qPerp, vBPerp, φPerp, ηPerp)` carrying `uY (1 - t0)` and `(qPar, vBPar, φPar, ηPar)` carrying `uY t0`:
  have hClosedSplit :
      ∃ (qPerp qPar : Bus) (vBPerp vBPar : Qubit → ℂ) (φPerp φPar : ℂ) (ηPerp ηPar : Qubit → Qubit → ℂ),
        qPerp ≠ m ∧ qPar ≠ m ∧ qPerp ≠ mA 0 ∧
        ‖φPerp‖ = 1 ∧ ‖φPar‖ = 1 ∧
        (∑ d, star (vBPerp d) * vBPerp d = 1) ∧ (∑ d, star (vBPar d) * vBPar d = 1) ∧
        (∀ a b, ‖ηPerp a b‖ = 1) ∧ (∀ a b, ‖ηPar a b‖ = 1) ∧
        (∀ row, (∀ a b, row ≠ r a b) → mediatorBlock W row qPerp = 0) ∧
        (∀ row, (∀ a b, row ≠ r a b) → mediatorBlock W row qPar = 0) ∧
        (∀ a b x y c d, W ((c, d), r a b) ((x, y), qPerp) = ηPerp a b * (φPerp * uY (1 - t0) c) * vBPerp d * star (ψ a b (x, y))) ∧
        (∀ a b x y c d, W ((c, d), r a b) ((x, y), qPar) = ηPar a b * (φPar * uY t0 c) * vBPar d * star (ψ a b (x, y))) ∧
        (∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηPerp a b)) = 0) ∧
        (∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηPar a b)) = 0) ∧
        (((∀ a, (η a 0 * star (ηA a 0)) * star (η a 0 * star (ηPerp a 0)) +
                (η a 1 * star (ηA a 1)) * star (η a 1 * star (ηPerp a 1)) = 0) ∧
          (∀ a b, η a b * star (ηPar a b) = η a b * star (ηB a b) ∧ η a b * star (ηPerp a b) = η a b * star (ηAB a b))) ∨
          (∀ a b, η a b * star (ηPar a b) = η a b * star (ηAB a b) ∧ η a b * star (ηPerp a b) = η a b * star (ηB a b))) ∧
        (∑ a : Qubit, ∑ b : Qubit, η a b * star (ηAB a b) = 0) ∧
        (∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηAB a b)) = 0) ∧
        (∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηB a b)) * star (η a b * star (ηAB a b)) = 0) ∧
        (∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηB a b)) = 0) := by
    -- Extract the 4 pairwise phase orthogonalities from `ab4_closed_4x4_phases`:
    have hP_m_AB : ∑ a : Qubit, ∑ b : Qubit, η a b * star (ηAB a b) = 0 := hP_m_AB_raw
    have hP_A_AB : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηAB a b)) = 0 := by
      have hEq : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηAB a b)) =
          star (∑ a : Qubit, ∑ b : Qubit, ηA a b * star (ηAB a b)) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]
        have h00 := norm_one_mul_star (hη 0 0); have h01 := norm_one_mul_star (hη 0 1)
        have h10 := norm_one_mul_star (hη 1 0); have h11 := norm_one_mul_star (hη 1 1)
        calc _ = (η 0 0 * star (η 0 0)) * (star (ηA 0 0) * ηAB 0 0) +
                 (η 0 1 * star (η 0 1)) * (star (ηA 0 1) * ηAB 0 1) +
                 (η 1 0 * star (η 1 0)) * (star (ηA 1 0) * ηAB 1 0) +
                 (η 1 1 * star (η 1 1)) * (star (ηA 1 1) * ηAB 1 1) := by ring
          _ = _ := by rw [h00, h01, h10, h11]; ring
      rw [hEq, hP_A_AB_raw, star_zero]
    have hP_B_AB : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηB a b)) * star (η a b * star (ηAB a b)) = 0 := by
      have hEq : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηB a b)) * star (η a b * star (ηAB a b)) =
          star (∑ a : Qubit, ∑ b : Qubit, ηB a b * star (ηAB a b)) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]
        have h00 := norm_one_mul_star (hη 0 0); have h01 := norm_one_mul_star (hη 0 1)
        have h10 := norm_one_mul_star (hη 1 0); have h11 := norm_one_mul_star (hη 1 1)
        calc _ = (η 0 0 * star (η 0 0)) * (star (ηB 0 0) * ηAB 0 0) +
                 (η 0 1 * star (η 0 1)) * (star (ηB 0 1) * ηAB 0 1) +
                 (η 1 0 * star (η 1 0)) * (star (ηB 1 0) * ηAB 1 0) +
                 (η 1 1 * star (η 1 1)) * (star (ηB 1 1) * ηAB 1 1) := by ring
          _ = _ := by rw [h00, h01, h10, h11]; ring
      rw [hEq, hP_B_AB_raw, star_zero]
    have hP_A_B : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηB a b)) = 0 := by
      have hwA10 : η 1 0 * star (ηA 1 0) = -(η 0 0 * star (ηA 0 0)) := by linear_combination hηAorth 0
      have hwA11 : η 1 1 * star (ηA 1 1) = -(η 0 1 * star (ηA 0 1)) := by linear_combination hηAorth 1
      have hwB01 : η 0 1 * star (ηB 0 1) = -(η 0 0 * star (ηB 0 0)) := by linear_combination hηBorth 0
      have hwB11 : η 1 1 * star (ηB 1 1) = -(η 1 0 * star (ηB 1 0)) := by linear_combination hηBorth 1
      have hFac : ∑ a : Qubit, ∑ b : Qubit, (η a b * star (ηA a b)) * star (η a b * star (ηB a b)) =
          (η 0 0 * star (ηA 0 0) - η 0 1 * star (ηA 0 1)) *
          star (η 0 0 * star (ηB 0 0) - η 1 0 * star (ηB 1 0)) := by
        simp only [Fin.sum_univ_two, hwA10, hwA11, hwB01, hwB11, star_sub, star_neg]; ring
      rw [hFac]
      rcases hPhaseRel with hB | hA
      · have hBeq : η 0 0 * star (ηB 0 0) = η 1 0 * star (ηB 1 0) := by
          have h := congrArg star hB; simpa [star_mul', star_star, mul_comm] using h
        rw [hBeq, sub_self, star_zero, mul_zero]
      · have hAeq : η 0 0 * star (ηA 0 0) = η 0 1 * star (ηA 0 1) := by
          have h := congrArg star hA; simpa [star_mul', star_star, mul_comm] using h
        rw [hAeq, sub_self, zero_mul]
    have hP_m_B : ∑ a : Qubit, ∑ b : Qubit, η a b * star (ηB a b) = 0 := by
      simp only [Fin.sum_univ_two, hηBorth 0, hηBorth 1, add_zero]
    by_cases ht : tB = t0
    · have htAB' : tAB = 1 - t0 := qubit_eq_one_sub_of_ne (by rw [← ht]; exact htB_ne_tAB.symm)
      subst ht; subst htAB'
      refine ⟨mAB, mB 0, vB4, vBperp, φAB, φB, ηAB, ηB, hmAB_m, hmBne 0, hmAB_A, hφAB, hφB,
        hvB4, hvBp, hηAB, hηB, hSuppAB, hSuppB0,
        fun a b x y c d => by rw [hWAB a b, hvA4_eq c],
        fun a b x y c d => by rw [hWB0_eq a b, hvAB0_eq c],
        hP_A_AB, hP_m_B, Or.inl ⟨fun a0 => closed_4x4_wAB_same_a_opp
          (fun a b => by simp [hη a b, hηA a b]) (fun a b => by simp [hη a b, hηB a b])
          (fun a b => by simp [hη a b, hηAB a b]) hηAorth hηBorth hP_m_AB hP_A_AB hP_B_AB hP_A_B a0,
          fun a b => ⟨rfl, rfl⟩⟩,
        hP_m_AB, hP_A_AB, hP_B_AB, hP_A_B⟩
    · have htB' : tB = 1 - t0 := qubit_eq_one_sub_of_ne ht
      have htAB' : tAB = t0 := by
        have hne : tAB ≠ 1 - t0 := by rw [← htB']; exact htB_ne_tAB.symm
        have h1 := qubit_eq_one_sub_of_ne hne
        rw [h1]; rcases qubit_cases t0 with rfl | rfl <;> decide
      subst htB'; subst htAB'
      refine ⟨mB 0, mAB, vBperp, vB4, φB, φAB, ηB, ηAB, hmBne 0, hmAB_m, hmBneA 0 0, hφB, hφAB,
        hvBp, hvB4, hηB, hηAB, hSuppB0, hSuppAB,
        fun a b x y c d => by rw [hWB0_eq a b, hvAB0_eq c],
        fun a b x y c d => by rw [hWAB a b, hvA4_eq c],
        hP_A_B, hP_m_AB, Or.inr (fun a b => ⟨rfl, rfl⟩),
        hP_m_AB, hP_A_AB, hP_B_AB, hP_A_B⟩
  obtain ⟨qPerp, qPar, vBPerp, vBPar, φPerp, φPar, ηPerp, ηPar,
    hqPerp_m, hqPar_m, hqPerp_A, hφPerp, hφPar, hvBPerp, hvBPar, hηPerp, hηPar,
    hSuppPerp, hSuppPar, hWPerp, hWPar, hOrth_A_Perp, hSum_Par, hSameA_or,
    hP_m_AB, hP_A_AB, hP_B_AB, hP_A_B⟩ := hClosedSplit
  -- Compute `fwd_{W'}(m, qPerp) = 0` (ONLY `MonoA` rows contribute, because `W_{r', qPerp} = 0` and `qPerp` has `uY (1-t0)`!):
  have hFwd_mPerp : ∑ a : Qubit, ∑ b : Qubit,
      (if IsMonomialCol g (r a b) then (η a b * star (ηPerp a b)) • X a b else 0) = 0 := by
    have h0 := hFwdSum4 qPerp hqPerp_m
    ext a1 a2
    have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
        (∑ a : Qubit, ∑ b : Qubit,
          mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPerp)ᴴ)
          (a1, d1) (a2, d2) * vBPerp d2 = 0 := by rw [h0]; simp
    have hSwap :
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ a : Qubit, ∑ b : Qubit,
            mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPerp)ᴴ)
            (a1, d1) (a2, d2) * vBPerp d2 =
        ∑ a : Qubit, ∑ b : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPerp)ᴴ)
              (a1, d1) (a2, d2) * vBPerp d2 := by
      simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
    rw [hSwap] at hCon
    have hTerm : ∀ a b : Qubit,
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPerp)ᴴ)
            (a1, d1) (a2, d2) * vBPerp d2 =
        (4 : ℂ)⁻¹ * (φp * star φPerp) *
          (if IsMonomialCol g (r a b) then (η a b * star (ηPerp a b)) • X a b else 0) a1 a2 := by
      intro a b
      by_cases hM : IsMonomialCol g (r a b)
      · rw [if_pos hM]
        have hWPerp' : ∀ x y c d, W ((c, d), r a b) ((x, y), qPerp) =
            (ηPerp a b * φPerp * star φp) * vAperp c * vBPerp d * star (ψ a b (x, y)) := by
          intro x y c d; rw [hWPerp a b, hvAp_eq c]
          calc ηPerp a b * (φPerp * uY (1 - t0) c) * vBPerp d * star (ψ a b (x, y))
              = (φp * star φp) * (ηPerp a b * φPerp * uY (1 - t0) c * vBPerp d * star (ψ a b (x, y))) := by
                  rw [norm_one_mul_star hφp, one_mul]; ring
            _ = _ := by ring
        have hMono := ab4_disj_mono_fwd_term hgUnitR (hUmonoR a b) (hUmonoG a b hM) hvB hvBPerp (hP a b)
          (hWm a b) hWPerp' a1 a2
        rw [hMono]
        simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star]; ring
      · rw [if_neg hM]
        obtain ⟨r', k, k', s, z00, z10, z01, z11, hr', hkk', hr'_miss, hz00, _, _, _, _, hG0, hG', hR0, hR1⟩ :=
          hPairData a b hM
        have hkEq : k = kOut a b := by
          by_contra hne
          obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
          obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
          have hz := hkOut_zero a b k hne 0 d x' y'
          have hT : ∀ a', g (0, k) (a', r a b) * W ((a', d), r a b) ((x', y'), m) =
              (uY s 0 * z00 * η a b * φ * vB d * star (ψ a b (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
            rw [hG0 a' 0 k, if_pos rfl, hWm a b, hvA_eq a']; ring
          simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s)
            (norm_one_ne_zero hz00)) (norm_one_ne_zero (hη a b))) (norm_one_ne_zero hφ)) hd)
            (star_ne_zero.mpr hxy') hz
        subst hkEq
        obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hkk' hr' hG0 hG' hR0 hR1
        have hBlkZ : mediatorBlock W' (kOut a b) qPerp = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut a b) ((x, y), qPerp) = 0
          rw [hK0]
          have hZ1 : ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), qPerp) = 0 := by
            simp_rw [hWPerp a b]
            calc ∑ a', star (uY t0 a') * (ηPerp a b * (φPerp * uY (1 - t0) a') * vBPerp d * star (ψ a b (x, y)))
                = (∑ a', star (uY t0 a') * uY (1 - t0) a') * (ηPerp a b * φPerp * vBPerp d * star (ψ a b (x, y))) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
              _ = 0 := by rw [huY_orth01, zero_mul]
          have hZ2 : ∑ a', star (uY t0 a') * W ((a', d), r') ((x, y), qPerp) = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              have hz : W ((a', d), r') ((x, y), qPerp) = 0 := congrFun (congrFun (hSuppPerp r' hr'_miss) (a', d)) (x, y)
              rw [hz, mul_zero]
          rw [hZ1, hZ2]; simp
        rw [hBlkZ]; simp
    simp_rw [hTerm] at hCon
    have hMul : ((4 : ℂ)⁻¹ * (φp * star φPerp)) * (∑ a : Qubit, ∑ b : Qubit,
        (if IsMonomialCol g (r a b) then (η a b * star (ηPerp a b)) • X a b else 0)) a1 a2 = 0 := by
      simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two] at hCon ⊢; linear_combination hCon
    exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num)
      (mul_ne_zero (norm_one_ne_zero hφp) (star_ne_zero.mpr (norm_one_ne_zero hφPerp))))
  -- Helper: kill ANY `|M| = 3` in Closed `4×4` immediately via `four_unit_orth_triple_false`!
  have hKill3 : ∀ (p0 p1 p2 p3 : Path),
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      IsMonomialCol g (r p0.1 p0.2) → IsMonomialCol g (r p1.1 p1.2) →
      IsMonomialCol g (r p2.1 p2.2) → ¬ IsMonomialCol g (r p3.1 p3.2) → False := by
    intro p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 hM0 hM1 hM2 hNM3
    let idx : Fin 4 → Path := ![p0, p1, p2, p3]
    have hBij : Function.Bijective idx := by
      have hInj : Function.Injective idx := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢ <;>
          first | rfl | exact (h01 hij).elim | exact (h02 hij).elim | exact (h03 hij).elim |
            exact (h12 hij).elim | exact (h13 hij).elim | exact (h23 hij).elim |
            exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h03 hij.symm).elim |
            exact (h12 hij.symm).elim | exact (h13 hij.symm).elim | exact (h23 hij.symm).elim
      exact (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hInj, by decide⟩
    let uV : Fin 4 → ℂ := fun i => η (idx i).1 (idx i).2 * star (ηA (idx i).1 (idx i).2)
    let vV : Fin 4 → ℂ := fun i => η (idx i).1 (idx i).2 * star (ηPerp (idx i).1 (idx i).2)
    have hSumReindex : ∀ f : Path → ℂ, ∑ i : Fin 4, f (idx i) = ∑ a : Qubit, ∑ b : Qubit, f (a, b) := by
      intro f
      rw [Fintype.sum_bijective idx hBij _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hSumMatReindex : ∀ f : Path → CMatrix Qubit Qubit,
        ∑ i : Fin 4, f (idx i) = ∑ a : Qubit, ∑ b : Qubit, f (a, b) := by
      intro f
      rw [Fintype.sum_bijective idx hBij _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hOrth : ∑ i : Fin 4, uV i * star (vV i) = 0 := by
      have := hSumReindex (fun p => (η p.1 p.2 * star (ηA p.1 p.2)) * star (η p.1 p.2 * star (ηPerp p.1 p.2)))
      rw [this]; exact hOrth_A_Perp
    have hEqU : uV 0 • X p0.1 p0.2 + uV 1 • X p1.1 p1.2 + uV 2 • X p2.1 p2.2 = 0 := by
      have h := hSumMatReindex (fun p => if IsMonomialCol g (r p.1 p.2) then (η p.1 p.2 * star (ηA p.1 p.2)) • X p.1 p.2 else 0)
      rw [hFwd_mA0] at h
      simpa [Fin.sum_univ_four, idx, uV, hM0, hM1, hM2, hNM3, add_assoc] using h
    have hEqV : vV 0 • X p0.1 p0.2 + vV 1 • X p1.1 p1.2 + vV 2 • X p2.1 p2.2 = 0 := by
      have h := hSumMatReindex (fun p => if IsMonomialCol g (r p.1 p.2) then (η p.1 p.2 * star (ηPerp p.1 p.2)) • X p.1 p.2 else 0)
      rw [hFwd_mPerp] at h
      simpa [Fin.sum_univ_four, idx, vV, hM0, hM1, hM2, hNM3, add_assoc] using h
    exact four_unit_orth_triple_false
      (fun i => by simp [uV, hη, hηA]) (fun i => by simp [vV, hη, hηPerp])
      hOrth (hX_frob p0.1 p0.2) (hX_frob p1.1 p1.2) (hX_frob p2.1 p2.2) hEqU hEqV
  -- Helper: kill `|M| = 2` (`M = {p0, p1}`, `S_P = {p2, p3}`) whenever `hPar(p0) = hPar(p1) = -hPar(p2) = -hPar(p3)`!
  -- Specifically, `fwd(m, qPar) = 0` gives `2 P0 = Q2 + Q3` while `fwd(qPerp, mA 0) = 0` gives `2 P0^⊥ = Q2 + Q3`!
  have hKill2_par : ∀ (p0 p1 p2 p3 : Path),
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      IsMonomialCol g (r p0.1 p0.2) → IsMonomialCol g (r p1.1 p1.2) →
      ¬ IsMonomialCol g (r p2.1 p2.2) → ¬ IsMonomialCol g (r p3.1 p3.2) →
      (η p0.1 p0.2 * star (ηPar p0.1 p0.2) = η p1.1 p1.2 * star (ηPar p1.1 p1.2)) → False := by
    intro p0 p1 p2 p3 h01 h02 h03 h12 h13 h23 hM0 hM1 hNM2 hNM3 hParEq
    let idx : Fin 4 → Path := ![p0, p1, p2, p3]
    have hBij : Function.Bijective idx := by
      have hInj : Function.Injective idx := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢ <;>
          first | rfl | exact (h01 hij).elim | exact (h02 hij).elim | exact (h03 hij).elim |
            exact (h12 hij).elim | exact (h13 hij).elim | exact (h23 hij).elim |
            exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h03 hij.symm).elim |
            exact (h12 hij.symm).elim | exact (h13 hij.symm).elim | exact (h23 hij.symm).elim
      exact (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hInj, by decide⟩
    have hSumReindex : ∀ f : Path → ℂ, ∑ i : Fin 4, f (idx i) = ∑ a : Qubit, ∑ b : Qubit, f (a, b) := fun f => by
      rw [Fintype.sum_bijective idx hBij _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hSumMatReindex : ∀ f : Path → CMatrix Qubit Qubit,
        ∑ i : Fin 4, f (idx i) = ∑ a : Qubit, ∑ b : Qubit, f (a, b) := fun f => by
      rw [Fintype.sum_bijective idx hBij _ _ (fun _ => rfl), Fintype.sum_prod_type]
    -- From `hFwd_mA0`: `a0 • X p0 + a1 • X p1 = 0`, so `U p1 vA ∥ U p0 vA` and `U p1 vAp ∥ U p0 vAp`!
    let a0 : ℂ := η p0.1 p0.2 * star (ηA p0.1 p0.2)
    let a1 : ℂ := η p1.1 p1.2 * star (ηA p1.1 p1.2)
    let c0 : ℂ := η p0.1 p0.2 * star (ηPerp p0.1 p0.2)
    let c1 : ℂ := η p1.1 p1.2 * star (ηPerp p1.1 p1.2)
    have hEqA2 : a0 • X p0.1 p0.2 + a1 • X p1.1 p1.2 = 0 := by
      have h := hSumMatReindex (fun p => if IsMonomialCol g (r p.1 p.2) then (η p.1 p.2 * star (ηA p.1 p.2)) • X p.1 p.2 else 0)
      rw [hFwd_mA0] at h
      simpa [Fin.sum_univ_four, idx, a0, a1, hM0, hM1, hNM2, hNM3, add_assoc] using h
    have hEqP2 : c0 • X p0.1 p0.2 + c1 • X p1.1 p1.2 = 0 := by
      have h := hSumMatReindex (fun p => if IsMonomialCol g (r p.1 p.2) then (η p.1 p.2 * star (ηPerp p.1 p.2)) • X p.1 p.2 else 0)
      rw [hFwd_mPerp] at h
      simpa [Fin.sum_univ_four, idx, c0, c1, hM0, hM1, hNM2, hNM3, add_assoc] using h
    -- Deduce `u1 ∥ u0` and `up1 ∥ up0`, so `|u1⟩⟨u1| = |u0⟩⟨u0|` and `|up1⟩⟨up1| = |up0⟩⟨up0|`!
    let u0 := (Umono p0.1 p0.2).mulVec vA
    let up0 := (Umono p0.1 p0.2).mulVec vAperp
    let u1 := (Umono p1.1 p1.2).mulVec vA
    let up1 := (Umono p1.1 p1.2).mulVec vAperp
    have hu0 : ∑ i, star (u0 i) * u0 i = 1 := unit_mulVec_unit (hUmonoL p0.1 p0.2) hvA
    have hup0 : ∑ i, star (up0 i) * up0 i = 1 := unit_mulVec_unit (hUmonoL p0.1 p0.2) hvAp
    have hu1 : ∑ i, star (u1 i) * u1 i = 1 := unit_mulVec_unit (hUmonoL p1.1 p1.2) hvA
    have hup1 : ∑ i, star (up1 i) * up1 i = 1 := unit_mulVec_unit (hUmonoL p1.1 p1.2) hvAp
    have hOuterEq : ∀ i j, ((-a1 * star a0) * u1 i) * star (up1 j) = u0 i * star (up0 j) := by
      intro i j
      have hAt := congrFun (congrFun hEqA2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, X, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply, smul_eq_mul] at hAt
      have ha0 : star a0 * a0 = 1 := by rw [mul_comm]; exact norm_one_mul_star (by simp [a0, hη, hηA])
      have := congrArg (fun z => star a0 * z) hAt
      simp only [mul_add, mul_zero] at this
      rw [← mul_assoc, ha0, one_mul] at this
      linear_combination -this
    have hProjU : Matrix.vecMulVec u1 (star u1) = Matrix.vecMulVec u0 (star u0) := by
      let lam : ℂ := -a1 * star a0
      have hlam : ‖lam‖ = 1 := by simp [lam, a0, a1, hη, hηA]
      have hlamU : ∑ i, star (lam * u1 i) * (lam * u1 i) = 1 := by
        calc ∑ i, star (lam * u1 i) * (lam * u1 i) = (lam * star lam) * ∑ i, star (u1 i) * u1 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring
          _ = 1 := by rw [norm_one_mul_star hlam, hu1, mul_one]
      obtain ⟨δ, hδ, hδu, _⟩ := unit_vec_eq_smul_of_outer_eq hlamU hup1 hu0 hup0 hOuterEq
      ext i j; simp only [Matrix.vecMulVec_apply, Pi.star_apply, hδu, star_mul']
      calc u1 i * star (u1 j) = (lam * star lam) * (δ * star δ) * (u1 i * star (u1 j)) := by
            rw [norm_one_mul_star hlam, norm_one_mul_star hδ]; ring
        _ = (δ * (lam * u1 i)) * (star δ * (star lam * star (u1 j))) := by ring
    have hProjUp : Matrix.vecMulVec up1 (star up1) = Matrix.vecMulVec up0 (star up0) := by
      let lam : ℂ := -a1 * star a0
      have hlam : ‖lam‖ = 1 := by simp [lam, a0, a1, hη, hηA]
      have hlamU : ∑ i, star (lam * u1 i) * (lam * u1 i) = 1 := by
        calc ∑ i, star (lam * u1 i) * (lam * u1 i) = (lam * star lam) * ∑ i, star (u1 i) * u1 i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring
          _ = 1 := by rw [norm_one_mul_star hlam, hu1, mul_one]
      obtain ⟨δ, hδ, _, hδup⟩ := unit_vec_eq_smul_of_outer_eq hlamU hup1 hu0 hup0 hOuterEq
      ext i j; simp only [Matrix.vecMulVec_apply, Pi.star_apply, hδup, star_mul']
      calc up1 i * star (up1 j) = (star δ * δ) * (up1 i * star (up1 j)) := by
            rw [mul_comm (star δ), norm_one_mul_star hδ, one_mul]
        _ = (δ * up1 i) * (star δ * star (up1 j)) := by ring
    -- From `hEqA2` & `hEqP2`, `w(p0) = w(p1)` where `w(p) := ηA(p) * star(ηPerp(p))`!
    -- Wait: `a0 * c1 = a1 * c0`, so `a0 * star c0 = a1 * star c1`!
    have hw01 : a0 * star c0 = a1 * star c1 := by
      have hRat := outer_two_ratio_eq hu0 hup0 hEqA2 hEqP2
      have hc0s := norm_one_mul_star (show ‖c0‖ = 1 by simp [c0, hη, hηPerp])
      have hc1s := norm_one_mul_star (show ‖c1‖ = 1 by simp [c1, hη, hηPerp])
      calc a0 * star c0 = (a0 * c1) * (star c0 * star c1) := by
            calc a0 * star c0 = a0 * star c0 * (c1 * star c1) := by rw [hc1s, mul_one]
              _ = _ := by ring
        _ = (a1 * c0) * (star c0 * star c1) := by rw [hRat]
        _ = a1 * star c1 * (c0 * star c0) := by ring
        _ = a1 * star c1 := by rw [hc0s, mul_one]
    -- Since `w(p0) + w(p1) + w(p2) + w(p3) = 0` and `w(p0) = w(p1)` (all unit modulus!), `w(p2) = w(p3) = -w(p0)`!
    let wV : Path → ℂ := fun p => (η p.1 p.2 * star (ηA p.1 p.2)) * star (η p.1 p.2 * star (ηPerp p.1 p.2))
    have hw_unit : ∀ p, ‖wV p‖ = 1 := fun p => by simp [wV, hη, hηA, hηPerp]
    have hw_sum : wV p0 + wV p1 + wV p2 + wV p3 = 0 := by
      have h := hSumReindex wV
      rw [hOrth_A_Perp] at h
      simpa [Fin.sum_univ_four, idx, add_assoc] using h
    have hw23 : wV p2 = -wV p0 ∧ wV p3 = -wV p0 := by
      have hS : wV p2 + wV p3 = -(2 : ℂ) * wV p0 := by
        have : wV p1 = wV p0 := hw01.symm
        linear_combination hw_sum - this
      -- Divide by `-wV p0`: `x2 + x3 = 2` with `‖x2‖ = ‖x3‖ = 1` ⇒ `x2 = 1 ∧ x3 = 1`!
      let x2 : ℂ := -(wV p2 * star (wV p0))
      let x3 : ℂ := -(wV p3 * star (wV p0))
      have hx2 : ‖x2‖ = 1 := by simp [x2, hw_unit]
      have hx3 : ‖x3‖ = 1 := by simp [x3, hw_unit]
      have hxSum : x2 + x3 = 2 := by
        dsimp only [x2, x3]
        have := congrArg (fun z => -(z * star (wV p0))) hS
        have h0s := norm_one_mul_star (hw_unit p0)
        calc -(wV p2 * star (wV p0)) + -(wV p3 * star (wV p0))
            = -((wV p2 + wV p3) * star (wV p0)) := by ring
          _ = -(-(2 : ℂ) * wV p0 * star (wV p0)) := by rw [hS]
          _ = 2 * (wV p0 * star (wV p0)) := by ring
          _ = 2 := by rw [h0s, mul_one]
      have hx2_re : x2.re ≤ 1 := by linarith [Complex.re_le_norm x2, hx2]
      have hx3_re : x3.re ≤ 1 := by linarith [Complex.re_le_norm x3, hx3]
      have hxReSum : x2.re + x3.re = 2 := by simpa using congrArg Complex.re hxSum
      have hx2_re1 : x2.re = 1 := by linarith
      have hx3_re1 : x3.re = 1 := by linarith
      have hx2_1 : x2 = 1 := by
        have hsq := Complex.sq_norm x2; rw [hx2, Complex.normSq_apply, hx2_re1] at hsq
        have him : x2.im = 0 := by nlinarith
        exact Complex.ext hx2_re1 him
      have hx3_1 : x3 = 1 := by
        have hsq := Complex.sq_norm x3; rw [hx3, Complex.normSq_apply, hx3_re1] at hsq
        have him : x3.im = 0 := by nlinarith
        exact Complex.ext hx3_re1 him
      have h0s : star (wV p0) * wV p0 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hw_unit p0)
      exact ⟨by
        have := congrArg (fun z => -z * wV p0) hx2_1
        dsimp only [x2] at this; rw [neg_neg, mul_assoc, h0s, mul_one] at this; linear_combination this,
        by
        have := congrArg (fun z => -z * wV p0) hx3_1
        dsimp only [x3] at this; rw [neg_neg, mul_assoc, h0s, mul_one] at this; linear_combination this⟩
    -- Similarly, from `hParEq` and `hSum_Par`: `hPar(p2) = hPar(p3) = -hPar(p0)`!
    let pV : Path → ℂ := fun p => η p.1 p.2 * star (ηPar p.1 p.2)
    have hp_unit : ∀ p, ‖pV p‖ = 1 := fun p => by simp [pV, hη, hηPar]
    have hp_sum : pV p0 + pV p1 + pV p2 + pV p3 = 0 := by
      have h := hSumReindex pV; rw [hSum_Par] at h; simpa [Fin.sum_univ_four, idx, add_assoc] using h
    have hp23 : pV p2 = -pV p0 ∧ pV p3 = -pV p0 := by
      have hS : pV p2 + pV p3 = -(2 : ℂ) * pV p0 := by
        have : pV p1 = pV p0 := hParEq.symm; linear_combination hp_sum - this
      let x2 : ℂ := -(pV p2 * star (pV p0))
      let x3 : ℂ := -(pV p3 * star (pV p0))
      have hx2 : ‖x2‖ = 1 := by simp [x2, hp_unit]
      have hx3 : ‖x3‖ = 1 := by simp [x3, hp_unit]
      have hxSum : x2 + x3 = 2 := by
        dsimp only [x2, x3]
        have h0s := norm_one_mul_star (hp_unit p0)
        calc -(pV p2 * star (pV p0)) + -(pV p3 * star (pV p0))
            = -((pV p2 + pV p3) * star (pV p0)) := by ring
          _ = -(-(2 : ℂ) * pV p0 * star (pV p0)) := by rw [hS]
          _ = 2 * (pV p0 * star (pV p0)) := by ring
          _ = 2 := by rw [h0s, mul_one]
      have hx2_re : x2.re ≤ 1 := by linarith [Complex.re_le_norm x2, hx2]
      have hx3_re : x3.re ≤ 1 := by linarith [Complex.re_le_norm x3, hx3]
      have hxReSum : x2.re + x3.re = 2 := by simpa using congrArg Complex.re hxSum
      have hx2_re1 : x2.re = 1 := by linarith
      have hx3_re1 : x3.re = 1 := by linarith
      have hx2_1 : x2 = 1 := by
        have hsq := Complex.sq_norm x2; rw [hx2, Complex.normSq_apply, hx2_re1] at hsq
        exact Complex.ext hx2_re1 (by simp; nlinarith)
      have hx3_1 : x3 = 1 := by
        have hsq := Complex.sq_norm x3; rw [hx3, Complex.normSq_apply, hx3_re1] at hsq
        exact Complex.ext hx3_re1 (by simp; nlinarith)
      have h0s : star (pV p0) * pV p0 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hp_unit p0)
      exact ⟨by
        have := congrArg (fun z => -z * pV p0) hx2_1
        dsimp only [x2] at this; rw [neg_neg, mul_assoc, h0s, mul_one] at this; linear_combination this,
        by
        have := congrArg (fun z => -z * pV p0) hx3_1
        dsimp only [x3] at this; rw [neg_neg, mul_assoc, h0s, mul_one] at this; linear_combination this⟩
    -- Extract `s2, s3` for the two `PairA` rows `p2, p3`!
    obtain ⟨r'2, k2, k'2, s2, z00_2, z10_2, z01_2, z11_2, hr'2, hk2ne, hr'2_miss, hz00_2, hz10_2, _, _, _, hG0_2, hG'_2, hR0_2, hR1_2⟩ :=
      hPairData p2.1 p2.2 hNM2
    obtain ⟨r'3, k3, k'3, s3, z00_3, z10_3, z01_3, z11_3, hr'3, hk3ne, hr'3_miss, hz00_3, hz10_3, _, _, _, hG0_3, hG'_3, hR0_3, hR1_3⟩ :=
      hPairData p3.1 p3.2 hNM3
    -- Helper to identify `k2 = kOut p2.1 p2.2` and `k3 = kOut p3.1 p3.2`:
    have hk2_eq : k2 = kOut p2.1 p2.2 := by
      by_contra hne
      obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
      have hψne : ∃ p, ψ p2.1 p2.2 p ≠ 0 := by by_contra h; push_neg at h; have := hψ p2.1 p2.2 p2.1 p2.2; simp [h] at this
      obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
      have hz := hkOut_zero p2.1 p2.2 k2 hne 0 d x' y'
      have hT : ∀ a', g (0, k2) (a', r p2.1 p2.2) * W ((a', d), r p2.1 p2.2) ((x', y'), m) =
          (uY s2 0 * z00_2 * η p2.1 p2.2 * φ * vB d * star (ψ p2.1 p2.2 (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
        rw [hG0_2 a' 0 k2, if_pos rfl, hWm p2.1 p2.2, hvA_eq a']; ring
      simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s2)
        (norm_one_ne_zero hz00_2)) (norm_one_ne_zero (hη p2.1 p2.2))) (norm_one_ne_zero hφ)) hd)
        (star_ne_zero.mpr hxy') hz
    have hk3_eq : k3 = kOut p3.1 p3.2 := by
      by_contra hne
      obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
      have hψne : ∃ p, ψ p3.1 p3.2 p ≠ 0 := by by_contra h; push_neg at h; have := hψ p3.1 p3.2 p3.1 p3.2; simp [h] at this
      obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
      have hz := hkOut_zero p3.1 p3.2 k3 hne 0 d x' y'
      have hT : ∀ a', g (0, k3) (a', r p3.1 p3.2) * W ((a', d), r p3.1 p3.2) ((x', y'), m) =
          (uY s3 0 * z00_3 * η p3.1 p3.2 * φ * vB d * star (ψ p3.1 p3.2 (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
        rw [hG0_3 a' 0 k3, if_pos rfl, hWm p3.1 p3.2, hvA_eq a']; ring
      simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s3)
        (norm_one_ne_zero hz00_3)) (norm_one_ne_zero (hη p3.1 p3.2))) (norm_one_ne_zero hφ)) hd)
        (star_ne_zero.mpr hxy') hz
    -- 1) Compute `fwd_{W'}(m, qPar) = 0`: gives `2 • |u0⟩⟨u0| = |uY s2⟩⟨uY s2| + |uY s3⟩⟨uY s3|`!
    have hEq_Par : (2 : ℂ) • Matrix.vecMulVec u0 (star u0) =
        Matrix.vecMulVec (uY s2) (star (uY s2)) + Matrix.vecMulVec (uY s3) (star (uY s3)) := by
      have h0 := hFwdSum4 qPar hqPar_m
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ a : Qubit, ∑ b : Qubit,
            mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPar)ᴴ)
            (a1, d1) (a2, d2) * vBPar d2 = 0 := by rw [h0]; simp
      have hSwap :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ a : Qubit, ∑ b : Qubit,
              mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) qPar)ᴴ)
              (a1, d1) (a2, d2) * vBPar d2 =
          ∑ i : Fin 4,
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (mediatorBlock W' (kOut (idx i).1 (idx i).2) m * ctx.ω.matrix *
                (mediatorBlock W' (kOut (idx i).1 (idx i).2) qPar)ᴴ)
                (a1, d1) (a2, d2) * vBPar d2 := by
        rw [hSumReindex (fun p => ∑ d1, ∑ d2, star (vB d1) *
          (mediatorBlock W' (kOut p.1 p.2) m * ctx.ω.matrix * (mediatorBlock W' (kOut p.1 p.2) qPar)ᴴ)
            (a1, d1) (a2, d2) * vBPar d2)]
        simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSwap, Fin.sum_univ_four] at hCon
      -- Evaluate the 4 terms (`p0, p1` MonoA; `p2, p3` PairA):
      have hTmono : ∀ p : Path, IsMonomialCol g (r p.1 p.2) →
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut p.1 p.2) m * ctx.ω.matrix * (mediatorBlock W' (kOut p.1 p.2) qPar)ᴴ)
              (a1, d1) (a2, d2) * vBPar d2 =
          (4 : ℂ)⁻¹ * (φ * star φPar) * pV p *
            ((Umono p.1 p.2).mulVec vA a1 * star ((Umono p.1 p.2).mulVec vA a2)) := by
        intro p hMp
        have hWPar' : ∀ x y c d, W ((c, d), r p.1 p.2) ((x, y), qPar) =
            (ηPar p.1 p.2 * φPar * star φ) * vA c * vBPar d * star (ψ p.1 p.2 (x, y)) := by
          intro x y c d; rw [hWPar p.1 p.2, hvA_eq c]
          calc ηPar p.1 p.2 * (φPar * uY t0 c) * vBPar d * star (ψ p.1 p.2 (x, y))
              = (φ * star φ) * (ηPar p.1 p.2 * φPar * uY t0 c * vBPar d * star (ψ p.1 p.2 (x, y))) := by
                  rw [norm_one_mul_star hφ, one_mul]; ring
            _ = _ := by ring
        rw [ab4_disj_mono_fwd_term hgUnitR (hUmonoR p.1 p.2) (hUmonoG p.1 p.2 hMp) hvB hvBPar (hP p.1 p.2)
          (hWm p.1 p.2) hWPar' a1 a2]
        simp only [pV, star_mul', star_star]; ring
      have hTpair : ∀ (p : Path) (r'p kp k'p : Bus) (sp : Qubit) (z00p z10p z01p z11p : ℂ),
          kp = kOut p.1 p.2 → r'p ≠ r p.1 p.2 → kp ≠ k'p → (∀ a' b', r'p ≠ r a' b') → ‖z00p‖ = 1 →
          (∀ x c m', g (c, m') (x, r p.1 p.2) =
            uY sp c * (if m' = kp then z00p * star (uY t0 x) else if m' = k'p then z10p * star (uY (1 - t0) x) else 0)) →
          (∀ x c m', g (c, m') (x, r'p) =
            uY (1 - sp) c * (if m' = kp then z01p * star (uY t0 x) else if m' = k'p then z11p * star (uY (1 - t0) x) else 0)) →
          (∀ x c i', g (c, kp) (x, i') ≠ 0 → i' = r p.1 p.2 ∨ i' = r'p) →
          (∀ x c i', g (c, k'p) (x, i') ≠ 0 → i' = r p.1 p.2 ∨ i' = r'p) →
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut p.1 p.2) m * ctx.ω.matrix * (mediatorBlock W' (kOut p.1 p.2) qPar)ᴴ)
              (a1, d1) (a2, d2) * vBPar d2 =
          (4 : ℂ)⁻¹ * (φ * star φPar) * pV p * (uY sp a1 * star (uY sp a2)) := by
        intro p r'p kp k'p sp z00p z10p z01p z11p hkp hr'p hkpn hr'p_miss hz00p hG0p hG'p hR0p hR1p
        rw [← hkp]
        obtain ⟨hKp, _⟩ := localLiftA_mul_row_pair g W hkpn hr'p hG0p hG'p hR0p hR1p
        have hE1 : ∀ c d x y, W' ((c, d), kp) ((x, y), m) =
            (z00p * η p.1 p.2 * φ) * uY sp c * vB d * star (ψ p.1 p.2 (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), kp) ((x, y), m) = _; rw [hKp]
          have hZ2 : ∑ a', star (uY t0 a') * W ((a', d), r'p) ((x, y), m) = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              have hz : W ((a', d), r'p) ((x, y), m) = 0 := congrFun (congrFun (hSupp r'p hr'p_miss) (a', d)) (x, y)
              rw [hz, mul_zero]
          rw [hZ2, mul_zero, add_zero]; simp_rw [hWm p.1 p.2, hvA_eq]
          calc uY sp c * z00p * ∑ a', star (uY t0 a') * (η p.1 p.2 * (φ * uY t0 a') * vB d * star (ψ p.1 p.2 (x, y)))
              = uY sp c * z00p * ((∑ a', star (uY t0 a') * uY t0 a') * (η p.1 p.2 * φ * vB d * star (ψ p.1 p.2 (x, y)))) := by
                  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = _ := by rw [huY_self t0, one_mul]; ring
        have hE2 : ∀ c d x y, W' ((c, d), kp) ((x, y), qPar) =
            (z00p * ηPar p.1 p.2 * φPar) * uY sp c * vBPar d * star (ψ p.1 p.2 (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), kp) ((x, y), qPar) = _; rw [hKp]
          have hZ2 : ∑ a', star (uY t0 a') * W ((a', d), r'p) ((x, y), qPar) = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              have hz : W ((a', d), r'p) ((x, y), qPar) = 0 := congrFun (congrFun (hSuppPar r'p hr'p_miss) (a', d)) (x, y)
              rw [hz, mul_zero]
          rw [hZ2, mul_zero, add_zero]; simp_rw [hWPar p.1 p.2]
          calc uY sp c * z00p * ∑ a', star (uY t0 a') * (ηPar p.1 p.2 * (φPar * uY t0 a') * vBPar d * star (ψ p.1 p.2 (x, y)))
              = uY sp c * z00p * ((∑ a', star (uY t0 a') * uY t0 a') * (ηPar p.1 p.2 * φPar * vBPar d * star (ψ p.1 p.2 (x, y)))) := by
                  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = _ := by rw [huY_self t0, one_mul]; ring
        have hCalc :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (mediatorBlock W' kp m * ctx.ω.matrix * (mediatorBlock W' kp qPar)ᴴ) (a1, d1) (a2, d2) * vBPar d2 =
            (∑ x1 : Path, ∑ x2 : Path, star (ψ p.1 p.2 x1) * ctx.ω.matrix x1 x2 * ψ p.1 p.2 x2) *
            (z00p * star z00p) * (φ * star φPar) * pV p * (uY sp a1 * star (uY sp a2)) *
            (∑ d1 : Qubit, star (vB d1) * vB d1) * (∑ d2 : Qubit, star (vBPar d2) * vBPar d2) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type]
          simp_rw [hE1, hE2]
          simp only [pV, Fin.sum_univ_two, star_mul', star_star]; ring
        rw [hCalc, hP p.1 p.2, norm_one_mul_star hz00p, hvB, hvBPar]; ring
      have hi0 : idx 0 = p0 := rfl; have hi1 : idx 1 = p1 := rfl; have hi2 : idx 2 = p2 := rfl; have hi3 : idx 3 = p3 := rfl
      rw [hi0, hi1, hi2, hi3] at hCon
      rw [hTmono p0 hM0, hTmono p1 hM1,
          hTpair p2 r'2 k2 k'2 s2 z00_2 z10_2 z01_2 z11_2 hk2_eq hr'2 hk2ne hr'2_miss hz00_2 hG0_2 hG'_2 hR0_2 hR1_2,
          hTpair p3 r'3 k3 k'3 s3 z00_3 z10_3 z01_3 z11_3 hk3_eq hr'3 hk3ne hr'3_miss hz00_3 hG0_3 hG'_3 hR0_3 hR1_3] at hCon
      have hP1 : u1 a1 * star (u1 a2) = u0 a1 * star (u0 a2) := congrFun (congrFun hProjU a1) a2
      have hFactor : ((4 : ℂ)⁻¹ * (φ * star φPar) * pV p0) *
          ((2 : ℂ) * (u0 a1 * star (u0 a2)) - (uY s2 a1 * star (uY s2 a2) + uY s3 a1 * star (uY s3 a2))) = 0 := by
        have hp1_eq : pV p1 = pV p0 := hParEq.symm
        rw [hp1_eq, hp23.1, hp23.2] at hCon
        change (4 : ℂ)⁻¹ * (φ * star φPar) * pV p0 * (u0 a1 * star (u0 a2)) +
          (4 : ℂ)⁻¹ * (φ * star φPar) * pV p0 * (u1 a1 * star (u1 a2)) +
          (4 : ℂ)⁻¹ * (φ * star φPar) * -pV p0 * (uY s2 a1 * star (uY s2 a2)) +
          (4 : ℂ)⁻¹ * (φ * star φPar) * -pV p0 * (uY s3 a1 * star (uY s3 a2)) = 0 at hCon
        rw [hP1] at hCon; linear_combination hCon
      have hSub := (mul_eq_zero.mp hFactor).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hφ) (star_ne_zero.mpr (norm_one_ne_zero hφPar))))
          (norm_one_ne_zero (hp_unit p0)))
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      linear_combination hSub
    -- 2) Compute `fwd_{W'}(mA 0, qPerp) = 0`: gives `2 • |up0⟩⟨up0| = |uY s2⟩⟨uY s2| + |uY s3⟩⟨uY s3|`!
    have hEq_Perp : (2 : ℂ) • Matrix.vecMulVec up0 (star up0) =
        Matrix.vecMulVec (uY s2) (star (uY s2)) + Matrix.vecMulVec (uY s3) (star (uY s3)) := by
      have hAnn := (ctx.hAnn W' hW'mem (matUnit (mA 0) qPerp) (data.hB1 (mA 0) qPerp hqPerp_A.symm)).1
      rw [partialTraceRight_mul_matUnit] at hAnn
      -- Note `mA 0` is ONLY nonzero on `{kOut p0, kOut p1, k'2, k'3}` in `W'`!
      have hk'2_ne_k0 : k'2 ≠ kOut p0.1 p0.2 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz p0.1 p0.2
        have h2 : g (0, k'2) (0, r p2.1 p2.2) ≠ 0 := by
          rw [hG0_2 0 0 k'2, if_neg hk2ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s2) (mul_ne_zero (norm_one_ne_zero hz10_2) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared p0.1 p0.2 p2.1 p2.2 (fun h => h02 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
          k'2 c 0 x 0 hcx h2
      have hk'2_ne_k1 : k'2 ≠ kOut p1.1 p1.2 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz p1.1 p1.2
        have h2 : g (0, k'2) (0, r p2.1 p2.2) ≠ 0 := by
          rw [hG0_2 0 0 k'2, if_neg hk2ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s2) (mul_ne_zero (norm_one_ne_zero hz10_2) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared p1.1 p1.2 p2.1 p2.2 (fun h => h12 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
          k'2 c 0 x 0 hcx h2
      have hk'3_ne_k0 : k'3 ≠ kOut p0.1 p0.2 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz p0.1 p0.2
        have h2 : g (0, k'3) (0, r p3.1 p3.2) ≠ 0 := by
          rw [hG0_3 0 0 k'3, if_neg hk3ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s3) (mul_ne_zero (norm_one_ne_zero hz10_3) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared p0.1 p0.2 p3.1 p3.2 (fun h => h03 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
          k'3 c 0 x 0 hcx h2
      have hk'3_ne_k1 : k'3 ≠ kOut p1.1 p1.2 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz p1.1 p1.2
        have h2 : g (0, k'3) (0, r p3.1 p3.2) ≠ 0 := by
          rw [hG0_3 0 0 k'3, if_neg hk3ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s3) (mul_ne_zero (norm_one_ne_zero hz10_3) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared p1.1 p1.2 p3.1 p3.2 (fun h => h13 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
          k'3 c 0 x 0 hcx h2
      have hk'2_ne_k'3 : k'2 ≠ k'3 := fun hEq => by
        have h1 : g (0, k'2) (0, r p2.1 p2.2) ≠ 0 := by
          rw [hG0_2 0 0 k'2, if_neg hk2ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s2) (mul_ne_zero (norm_one_ne_zero hz10_2) (star_ne_zero.mpr (huYne0 (1 - t0))))
        have h2 : g (0, k'2) (0, r p3.1 p3.2) ≠ 0 := by
          rw [hEq, hG0_3 0 0 k'3, if_neg hk3ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s3) (mul_ne_zero (norm_one_ne_zero hz10_3) (star_ne_zero.mpr (huYne0 (1 - t0))))
        exact hNoShared p2.1 p2.2 p3.1 p3.2 (fun h => h23 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
          k'2 0 0 0 0 h1 h2
      have hk0_ne_k1 : kOut p0.1 p0.2 ≠ kOut p1.1 p1.2 := fun h => h01 (Prod.ext (hkOut_inj _ _ _ _ h).1 (hkOut_inj _ _ _ _ h).2)
      have hWA0 : ∀ p : Path, ∀ x y c d, W ((c, d), r p.1 p.2) ((x, y), mA 0) =
          ηA p.1 p.2 * (φp * uY (1 - t0) c) * vBA 0 d * star (ψ p.1 p.2 (x, y)) := fun p x y c d => by
        rcases qubit_cases p.2 with hb | hb
        · rw [hb, hWA p.1 0, hvAp_eq c]
        · rw [hb, hmAeq, ← hvBAeq, hWA p.1 1, hvAp_eq c]
      let S4' : Finset Bus := {kOut p0.1 p0.2, kOut p1.1 p1.2, k'2, k'3}
      have hSuppA' : ∀ row : Bus, row ∉ S4' → mediatorBlock W' row (mA 0) = 0 := by
        intro row hNot
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mA 0) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
        by_cases hIn : ∃ a b, r0 = r a b
        · obtain ⟨a, b, rfl⟩ := hIn
          have hMem : (a, b) = p0 ∨ (a, b) = p1 ∨ (a, b) = p2 ∨ (a, b) = p3 := by
            obtain ⟨i, hi⟩ := hBij.2 (a, b)
            fin_cases i <;> simp [idx] at hi <;> simp [hi]
          rcases hMem with hP | hP | hP | hP
          · rw [show r a b = r p0.1 p0.2 by rw [← hP]]
            have hne : row ≠ kOut p0.1 p0.2 := fun h => hNot (by simp [S4', h])
            apply Finset.sum_eq_zero; intro a' _
            rw [hUmonoG p0.1 p0.2 hM0 a' c row, if_neg hne, zero_mul]
          · rw [show r a b = r p1.1 p1.2 by rw [← hP]]
            have hne : row ≠ kOut p1.1 p1.2 := fun h => hNot (by simp [S4', h])
            apply Finset.sum_eq_zero; intro a' _
            rw [hUmonoG p1.1 p1.2 hM1 a' c row, if_neg hne, zero_mul]
          · rw [show r a b = r p2.1 p2.2 by rw [← hP]]
            have hne : row ≠ k'2 := fun h => hNot (by simp [S4', h])
            by_cases hk : row = k2
            · subst hk
              have hT : ∀ a', g (c, row) (a', r p2.1 p2.2) * W ((a', d), r p2.1 p2.2) ((x, y), mA 0) =
                  (uY s2 c * z00_2 * ηA p2.1 p2.2 * φp * vBA 0 d * star (ψ p2.1 p2.2 (x, y))) *
                    (star (uY t0 a') * uY (1 - t0) a') := fun a' => by
                rw [hG0_2 a' c row, if_pos rfl, hWA0 p2]; ring
              simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
            · apply Finset.sum_eq_zero; intro a' _
              rw [hG0_2 a' c row, if_neg hk, if_neg hne, mul_zero, zero_mul]
          · rw [show r a b = r p3.1 p3.2 by rw [← hP]]
            have hne : row ≠ k'3 := fun h => hNot (by simp [S4', h])
            by_cases hk : row = k3
            · subst hk
              have hT : ∀ a', g (c, row) (a', r p3.1 p3.2) * W ((a', d), r p3.1 p3.2) ((x, y), mA 0) =
                  (uY s3 c * z00_3 * ηA p3.1 p3.2 * φp * vBA 0 d * star (ψ p3.1 p3.2 (x, y))) *
                    (star (uY t0 a') * uY (1 - t0) a') := fun a' => by
                rw [hG0_3 a' c row, if_pos rfl, hWA0 p3]; ring
              simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
            · apply Finset.sum_eq_zero; intro a' _
              rw [hG0_3 a' c row, if_neg hk, if_neg hne, mul_zero, zero_mul]
        · push_neg at hIn
          apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r0) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r0 hIn) (a', d)) (x, y)
          rw [hz, mul_zero]
      have hSub : ∑ row : Bus, mediatorBlock W' row (mA 0) * ctx.ω.matrix * (mediatorBlock W' row qPerp)ᴴ =
          ∑ row ∈ S4', mediatorBlock W' row (mA 0) * ctx.ω.matrix * (mediatorBlock W' row qPerp)ᴴ := by
        symm; refine Finset.sum_subset (Finset.subset_univ S4') fun row _ hNot => by
          rw [hSuppA' row hNot, Matrix.zero_mul, Matrix.zero_mul]
      rw [hSub] at hAnn
      simp only [S4', Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hk0_ne_k1,
        hk'2_ne_k0.symm, hk'3_ne_k0.symm, hk'2_ne_k1.symm, hk'3_ne_k1.symm, hk'2_ne_k'3,
        or_self, not_false_eq_true, Finset.sum_singleton] at hAnn
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
          (mediatorBlock W' (kOut p0.1 p0.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p0.1 p0.2) qPerp)ᴴ +
           (mediatorBlock W' (kOut p1.1 p1.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p1.1 p1.2) qPerp)ᴴ +
            (mediatorBlock W' k'2 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'2 qPerp)ᴴ +
             mediatorBlock W' k'3 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'3 qPerp)ᴴ)))
            (a1, d1) (a2, d2) * vBPerp d2 = 0 := by rw [hAnn]; simp
      -- Note `star (wV p) = star (a p) * c p = ηA p * star (ηPerp p)`!
      have hStarW : ∀ p : Path, ηA p.1 p.2 * star (ηPerp p.1 p.2) = star (wV p) := fun p => by
        simp only [wV, star_mul', star_star]
        calc ηA p.1 p.2 * star (ηPerp p.1 p.2)
            = (η p.1 p.2 * star (η p.1 p.2)) * (ηA p.1 p.2 * star (ηPerp p.1 p.2)) := by
                rw [norm_one_mul_star (hη p.1 p.2), one_mul]
          _ = _ := by ring
      have hTm : ∀ p : Path, IsMonomialCol g (r p.1 p.2) →
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
            (mediatorBlock W' (kOut p.1 p.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p.1 p.2) qPerp)ᴴ)
              (a1, d1) (a2, d2) * vBPerp d2 =
          (4 : ℂ)⁻¹ * (φp * star φPerp) * star (wV p) *
            ((Umono p.1 p.2).mulVec vAperp a1 * star ((Umono p.1 p.2).mulVec vAperp a2)) := by
        intro p hMp
        have hW1' : ∀ x y c d, W ((c, d), r p.1 p.2) ((x, y), mA 0) =
            ηA p.1 p.2 * vAperp c * vBA 0 d * star (ψ p.1 p.2 (x, y)) := fun x y c d => by
          rw [hWA0 p, ← hvAp_eq c]
        have hW2' : ∀ x y c d, W ((c, d), r p.1 p.2) ((x, y), qPerp) =
            (ηPerp p.1 p.2 * φPerp * star φp) * vAperp c * vBPerp d * star (ψ p.1 p.2 (x, y)) := fun x y c d => by
          rw [hWPerp p.1 p.2, hvAp_eq c]
          calc ηPerp p.1 p.2 * (φPerp * uY (1 - t0) c) * vBPerp d * star (ψ p.1 p.2 (x, y))
              = (φp * star φp) * (ηPerp p.1 p.2 * φPerp * uY (1 - t0) c * vBPerp d * star (ψ p.1 p.2 (x, y))) := by
                  rw [norm_one_mul_star hφp, one_mul]; ring
            _ = _ := by ring
        rw [ab4_disj_mono_fwd_term hgUnitR (hUmonoR p.1 p.2) (hUmonoG p.1 p.2 hMp) (hvBA 0) hvBPerp (hP p.1 p.2)
          hW1' hW2' a1 a2, ← hStarW p]
        simp only [star_mul', star_star]; ring
      have hTp : ∀ (p : Path) (r'p kp k'p : Bus) (sp : Qubit) (z00p z10p z01p z11p : ℂ),
          r'p ≠ r p.1 p.2 → kp ≠ k'p → (∀ a' b', r'p ≠ r a' b') → ‖z10p‖ = 1 →
          (∀ x c m', g (c, m') (x, r p.1 p.2) =
            uY sp c * (if m' = kp then z00p * star (uY t0 x) else if m' = k'p then z10p * star (uY (1 - t0) x) else 0)) →
          (∀ x c m', g (c, m') (x, r'p) =
            uY (1 - sp) c * (if m' = kp then z01p * star (uY t0 x) else if m' = k'p then z11p * star (uY (1 - t0) x) else 0)) →
          (∀ x c i', g (c, kp) (x, i') ≠ 0 → i' = r p.1 p.2 ∨ i' = r'p) →
          (∀ x c i', g (c, k'p) (x, i') ≠ 0 → i' = r p.1 p.2 ∨ i' = r'p) →
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
            (mediatorBlock W' k'p (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'p qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2 =
          (4 : ℂ)⁻¹ * (φp * star φPerp) * star (wV p) * (uY sp a1 * star (uY sp a2)) := by
        intro p r'p kp k'p sp z00p z10p z01p z11p hr'p hkpn hr'p_miss hz10p hG0p hG'p hR0p hR1p
        obtain ⟨_, hK'p⟩ := localLiftA_mul_row_pair g W hkpn hr'p hG0p hG'p hR0p hR1p
        have hE1 : ∀ c d x y, W' ((c, d), k'p) ((x, y), mA 0) =
            (z10p * ηA p.1 p.2 * φp) * uY sp c * vBA 0 d * star (ψ p.1 p.2 (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), k'p) ((x, y), mA 0) = _; rw [hK'p]
          have hZ2 : ∑ a', star (uY (1 - t0) a') * W ((a', d), r'p) ((x, y), mA 0) = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              have hz : W ((a', d), r'p) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r'p hr'p_miss) (a', d)) (x, y)
              rw [hz, mul_zero]
          rw [hZ2, mul_zero, add_zero]; simp_rw [hWA0 p]
          calc uY sp c * z10p * ∑ a', star (uY (1 - t0) a') * (ηA p.1 p.2 * (φp * uY (1 - t0) a') * vBA 0 d * star (ψ p.1 p.2 (x, y)))
              = uY sp c * z10p * ((∑ a', star (uY (1 - t0) a') * uY (1 - t0) a') * (ηA p.1 p.2 * φp * vBA 0 d * star (ψ p.1 p.2 (x, y)))) := by
                  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = _ := by rw [huY_self (1 - t0), one_mul]; ring
        have hE2 : ∀ c d x y, W' ((c, d), k'p) ((x, y), qPerp) =
            (z10p * ηPerp p.1 p.2 * φPerp) * uY sp c * vBPerp d * star (ψ p.1 p.2 (x, y)) := by
          intro c d x y; change (localLiftA g * W) ((c, d), k'p) ((x, y), qPerp) = _; rw [hK'p]
          have hZ2 : ∑ a', star (uY (1 - t0) a') * W ((a', d), r'p) ((x, y), qPerp) = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              have hz : W ((a', d), r'p) ((x, y), qPerp) = 0 := congrFun (congrFun (hSuppPerp r'p hr'p_miss) (a', d)) (x, y)
              rw [hz, mul_zero]
          rw [hZ2, mul_zero, add_zero]; simp_rw [hWPerp p.1 p.2]
          calc uY sp c * z10p * ∑ a', star (uY (1 - t0) a') * (ηPerp p.1 p.2 * (φPerp * uY (1 - t0) a') * vBPerp d * star (ψ p.1 p.2 (x, y)))
              = uY sp c * z10p * ((∑ a', star (uY (1 - t0) a') * uY (1 - t0) a') * (ηPerp p.1 p.2 * φPerp * vBPerp d * star (ψ p.1 p.2 (x, y)))) := by
                  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = _ := by rw [huY_self (1 - t0), one_mul]; ring
        have hCalc :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
              (mediatorBlock W' k'p (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'p qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2 =
            (∑ x1 : Path, ∑ x2 : Path, star (ψ p.1 p.2 x1) * ctx.ω.matrix x1 x2 * ψ p.1 p.2 x2) *
            (z10p * star z10p) * (φp * star φPerp) * (ηA p.1 p.2 * star (ηPerp p.1 p.2)) *
            (uY sp a1 * star (uY sp a2)) *
            (∑ d1 : Qubit, star (vBA 0 d1) * vBA 0 d1) * (∑ d2 : Qubit, star (vBPerp d2) * vBPerp d2) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type]
          simp_rw [hE1, hE2]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
        rw [hCalc, hP p.1 p.2, norm_one_mul_star hz10p, hvBA 0, hvBPerp, hStarW p]; ring
      have hSplit4 :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
            (mediatorBlock W' (kOut p0.1 p0.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p0.1 p0.2) qPerp)ᴴ +
             (mediatorBlock W' (kOut p1.1 p1.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p1.1 p1.2) qPerp)ᴴ +
              (mediatorBlock W' k'2 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'2 qPerp)ᴴ +
               mediatorBlock W' k'3 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'3 qPerp)ᴴ)))
              (a1, d1) (a2, d2) * vBPerp d2 =
          (∑ d1, ∑ d2, star (vBA 0 d1) * (mediatorBlock W' (kOut p0.1 p0.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p0.1 p0.2) qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2) +
          (∑ d1, ∑ d2, star (vBA 0 d1) * (mediatorBlock W' (kOut p1.1 p1.2) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut p1.1 p1.2) qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2) +
          (∑ d1, ∑ d2, star (vBA 0 d1) * (mediatorBlock W' k'2 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'2 qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2) +
          (∑ d1, ∑ d2, star (vBA 0 d1) * (mediatorBlock W' k'3 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'3 qPerp)ᴴ) (a1, d1) (a2, d2) * vBPerp d2) := by
        simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSplit4, hTm p0 hM0, hTm p1 hM1,
          hTp p2 r'2 k2 k'2 s2 z00_2 z10_2 z01_2 z11_2 hr'2 hk2ne hr'2_miss hz10_2 hG0_2 hG'_2 hR0_2 hR1_2,
          hTp p3 r'3 k3 k'3 s3 z00_3 z10_3 z01_3 z11_3 hr'3 hk3ne hr'3_miss hz10_3 hG0_3 hG'_3 hR0_3 hR1_3] at hCon
      have hP1 : up1 a1 * star (up1 a2) = up0 a1 * star (up0 a2) := congrFun (congrFun hProjUp a1) a2
      have hFactor : ((4 : ℂ)⁻¹ * (φp * star φPerp) * star (wV p0)) *
          ((2 : ℂ) * (up0 a1 * star (up0 a2)) - (uY s2 a1 * star (uY s2 a2) + uY s3 a1 * star (uY s3 a2))) = 0 := by
        have hw1_eq : wV p1 = wV p0 := hw01.symm
        rw [hw1_eq, hw23.1, hw23.2, star_neg] at hCon
        change (4 : ℂ)⁻¹ * (φp * star φPerp) * star (wV p0) * (up0 a1 * star (up0 a2)) +
          (4 : ℂ)⁻¹ * (φp * star φPerp) * star (wV p0) * (up1 a1 * star (up1 a2)) +
          (4 : ℂ)⁻¹ * (φp * star φPerp) * -star (wV p0) * (uY s2 a1 * star (uY s2 a2)) +
          (4 : ℂ)⁻¹ * (φp * star φPerp) * -star (wV p0) * (uY s3 a1 * star (uY s3 a2)) = 0 at hCon
        rw [hP1] at hCon; linear_combination hCon
      have hSub := (mul_eq_zero.mp hFactor).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hφp) (star_ne_zero.mpr (norm_one_ne_zero hφPerp))))
          (star_ne_zero.mpr (norm_one_ne_zero (hw_unit p0))))
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      linear_combination hSub
    -- 3) Compare `hEq_Par` and `hEq_Perp`: `2 • |u0⟩⟨u0| = 2 • |up0⟩⟨up0|`, contradicting `u0 ⊥ up0`!
    have hEqProj : Matrix.vecMulVec u0 (star u0) = Matrix.vecMulVec up0 (star up0) := by
      ext i j
      have h1 := congrFun (congrFun (hEq_Par.trans hEq_Perp.symm) i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.mp (show (2 : ℂ) * (Matrix.vecMulVec u0 (star u0) i j - Matrix.vecMulVec up0 (star up0) i j) = 0 by
        linear_combination h1)).resolve_left (by norm_num) |> sub_eq_zero.mp
    have hOrthU : ∑ i, star (u0 i) * up0 i = 0 := unit_mulVec_orth (hUmonoL p0.1 p0.2) hvAorth
    have hZero : ∑ i : Qubit, ∑ j : Qubit, star (u0 i) * Matrix.vecMulVec u0 (star u0) i j * u0 j = 0 := by
      rw [hEqProj]
      have h1 : ∑ i : Qubit, ∑ j : Qubit, star (u0 i) * (up0 i * star (up0 j)) * u0 j =
          (∑ i : Qubit, star (u0 i) * up0 i) * star (∑ j : Qubit, star (u0 j) * up0 j) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]; rw [h1, hOrthU, star_zero, mul_zero]
    have hOne : ∑ i : Qubit, ∑ j : Qubit, star (u0 i) * Matrix.vecMulVec u0 (star u0) i j * u0 j = 1 := by
      have h1 : ∑ i : Qubit, ∑ j : Qubit, star (u0 i) * (u0 i * star (u0 j)) * u0 j =
          (∑ i : Qubit, star (u0 i) * u0 i) * (∑ j : Qubit, star (u0 j) * u0 j) := by
        simp only [Fin.sum_univ_two]; ring
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]; rw [h1, hu0, mul_one]
    rw [hOne] at hZero; norm_num at hZero
  -- Factor out unified `hKill2_sameA` and `hKill2_diag` for Subcase A1:
  have hKill2_sameA : ∀ a0 : Qubit,
      IsMonomialCol g (r a0 0) → IsMonomialCol g (r a0 1) →
      ¬ IsMonomialCol g (r (1 - a0) 0) → ¬ IsMonomialCol g (r (1 - a0) 1) → False := by
    intro a0 hMa0 hMa1 hNMa0 hNMa1
    have hEqA2 : (η a0 0 * star (ηA a0 0)) • X a0 0 + (η a0 1 * star (ηA a0 1)) • X a0 1 = 0 := by
      rcases qubit_cases a0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hNMa0 hNMa1
          simpa [Fin.sum_univ_two, hMa0, hMa1, hNMa0, hNMa1] using hFwd_mA0
    have hEqP2 : (η a0 0 * star (ηPerp a0 0)) • X a0 0 + (η a0 1 * star (ηPerp a0 1)) • X a0 1 = 0 := by
      rcases qubit_cases a0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hNMa0 hNMa1
          simpa [Fin.sum_univ_two, hMa0, hMa1, hNMa0, hNMa1] using hFwd_mPerp
    have hRat := outer_two_ratio_eq (unit_mulVec_unit (hUmonoL a0 0) hvA) (unit_mulVec_unit (hUmonoL a0 0) hvAp) hEqA2 hEqP2
    have hwEq : (η a0 0 * star (ηA a0 0)) * star (η a0 0 * star (ηPerp a0 0)) =
        (η a0 1 * star (ηA a0 1)) * star (η a0 1 * star (ηPerp a0 1)) := by
      have hc0 := norm_one_mul_star (show ‖η a0 0 * star (ηPerp a0 0)‖ = 1 by simp [hη, hηPerp])
      have hc1 := norm_one_mul_star (show ‖η a0 1 * star (ηPerp a0 1)‖ = 1 by simp [hη, hηPerp])
      calc _ = (η a0 0 * star (ηA a0 0)) * (η a0 1 * star (ηPerp a0 1)) * (star (η a0 0 * star (ηPerp a0 0)) * star (η a0 1 * star (ηPerp a0 1))) := by
            calc _ = _ * ((η a0 1 * star (ηPerp a0 1)) * star (η a0 1 * star (ηPerp a0 1))) := by rw [hc1, mul_one]
              _ = _ := by ring
        _ = (η a0 1 * star (ηA a0 1)) * (η a0 0 * star (ηPerp a0 0)) * (star (η a0 0 * star (ηPerp a0 0)) * star (η a0 1 * star (ηPerp a0 1))) := by rw [hRat]
        _ = (η a0 1 * star (ηA a0 1)) * star (η a0 1 * star (ηPerp a0 1)) * ((η a0 0 * star (ηPerp a0 0)) * star (η a0 0 * star (ηPerp a0 0))) := by ring
        _ = _ := by rw [hc0, mul_one]
    rcases hSameA_or with ⟨hOpp, _⟩ | hIsB
    · have hSum := hOpp a0
      have h2 : (2 : ℂ) * ((η a0 0 * star (ηA a0 0)) * star (η a0 0 * star (ηPerp a0 0))) = 0 := by linear_combination hSum + hwEq
      exact mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hη, hηA, hηPerp])) h2
    · have hA_opp : η a0 1 * star (ηA a0 1) = -(η a0 0 * star (ηA a0 0)) := by
        have hB01 : η a0 1 * star (ηPerp a0 1) = -(η a0 0 * star (ηPerp a0 0)) := by
          rw [(hIsB a0 1).2, (hIsB a0 0).2]; linear_combination hηBorth a0
        rw [hB01, star_neg] at hwEq
        have := congrArg (fun z => z * (η a0 0 * star (ηPerp a0 0))) hwEq
        have hc0 : star (η a0 0 * star (ηPerp a0 0)) * (η a0 0 * star (ηPerp a0 0)) = 1 := by
          rw [mul_comm]; exact norm_one_mul_star (by simp [hη, hηPerp])
        have h2 : η a0 0 * star (ηA a0 0) * (star (η a0 0 * star (ηPerp a0 0)) * (η a0 0 * star (ηPerp a0 0))) =
            -(η a0 1 * star (ηA a0 1) * (star (η a0 0 * star (ηPerp a0 0)) * (η a0 0 * star (ηPerp a0 0)))) := by
          linear_combination this
        rw [hc0, mul_one, mul_one] at h2
        linear_combination h2
      have hAB_opp := closed_4x4_wAB_same_a_opp
        (fun a b => by simp [hη a b, hηA a b]) (fun a b => by simp [hη a b, hηB a b])
        (fun a b => by simp [hη a b, hηAB a b]) hηAorth hηBorth hP_m_AB hP_A_AB hP_B_AB hP_A_B a0
      rw [hA_opp] at hAB_opp
      have hParEq : η a0 0 * star (ηPar a0 0) = η a0 1 * star (ηPar a0 1) := by
        rw [(hIsB a0 0).1, (hIsB a0 1).1]
        have h1 : (η a0 0 * star (ηA a0 0)) * (star (η a0 0 * star (ηAB a0 0)) - star (η a0 1 * star (ηAB a0 1))) = 0 := by
          linear_combination hAB_opp
        have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero (by simp [hη, hηA])))
        have h3 := congrArg star h2; simp only [star_star] at h3; exact h3
      have hneA : a0 ≠ 1 - a0 := by rcases qubit_cases a0 with rfl | rfl <;> decide
      exact hKill2_par (a0, 0) (a0, 1) (1 - a0, 0) (1 - a0, 1)
        (fun h => (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj h).2)
        (fun h => hneA (Prod.mk.inj h).1) (fun h => hneA (Prod.mk.inj h).1)
        (fun h => hneA (Prod.mk.inj h).1) (fun h => hneA (Prod.mk.inj h).1)
        (fun h => (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj h).2)
        hMa0 hMa1 hNMa0 hNMa1 hParEq
  have hKill2_diag : ∀ b0 : Qubit,
      IsMonomialCol g (r 0 b0) → IsMonomialCol g (r 1 (1 - b0)) →
      ¬ IsMonomialCol g (r 0 (1 - b0)) → ¬ IsMonomialCol g (r 1 b0) → False := by
    intro b0 hM0 hM1 hNM0 hNM1
    have hEqA2 : (η 0 b0 * star (ηA 0 b0)) • X 0 b0 + (η 1 (1 - b0) * star (ηA 1 (1 - b0))) • X 1 (1 - b0) = 0 := by
      rcases qubit_cases b0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hM1 hNM0 ⊢
          simpa [Fin.sum_univ_two, hM0, hM1, hNM0, hNM1] using hFwd_mA0
    have hEqP2 : (η 0 b0 * star (ηPerp 0 b0)) • X 0 b0 + (η 1 (1 - b0) * star (ηPerp 1 (1 - b0))) • X 1 (1 - b0) = 0 := by
      rcases qubit_cases b0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hM1 hNM0 ⊢
          simpa [Fin.sum_univ_two, hM0, hM1, hNM0, hNM1] using hFwd_mPerp
    have hRat := outer_two_ratio_eq (unit_mulVec_unit (hUmonoL 0 b0) hvA) (unit_mulVec_unit (hUmonoL 0 b0) hvAp) hEqA2 hEqP2
    have hwEq : (η 0 b0 * star (ηA 0 b0)) * star (η 0 b0 * star (ηPerp 0 b0)) =
        (η 1 (1 - b0) * star (ηA 1 (1 - b0))) * star (η 1 (1 - b0) * star (ηPerp 1 (1 - b0))) := by
      have hc0 := norm_one_mul_star (show ‖η 0 b0 * star (ηPerp 0 b0)‖ = 1 by simp [hη, hηPerp])
      have hc1 := norm_one_mul_star (show ‖η 1 (1 - b0) * star (ηPerp 1 (1 - b0))‖ = 1 by simp [hη, hηPerp])
      calc _ = (η 0 b0 * star (ηA 0 b0)) * (η 1 (1 - b0) * star (ηPerp 1 (1 - b0))) * (star (η 0 b0 * star (ηPerp 0 b0)) * star (η 1 (1 - b0) * star (ηPerp 1 (1 - b0)))) := by
            calc _ = _ * ((η 1 (1 - b0) * star (ηPerp 1 (1 - b0))) * star (η 1 (1 - b0) * star (ηPerp 1 (1 - b0)))) := by rw [hc1, mul_one]
              _ = _ := by ring
        _ = (η 1 (1 - b0) * star (ηA 1 (1 - b0))) * (η 0 b0 * star (ηPerp 0 b0)) * (star (η 0 b0 * star (ηPerp 0 b0)) * star (η 1 (1 - b0) * star (ηPerp 1 (1 - b0)))) := by rw [hRat]
        _ = (η 1 (1 - b0) * star (ηA 1 (1 - b0))) * star (η 1 (1 - b0) * star (ηPerp 1 (1 - b0))) * ((η 0 b0 * star (ηPerp 0 b0)) * star (η 0 b0 * star (ηPerp 0 b0))) := by ring
        _ = _ := by rw [hc0, mul_one]
    let a : Qubit → Qubit → ℂ := fun i j => η i j * star (ηA i j)
    let b : Qubit → Qubit → ℂ := fun i j => η i j * star (ηB i j)
    let c : Qubit → Qubit → ℂ := fun i j => η i j * star (ηAB i j)
    have ha1 : ∀ j, a 1 j = -a 0 j := fun j => by linear_combination hηAorth j
    have hb1 : ∀ i, b i (1 - b0) = -b i b0 := fun i => by
      rcases qubit_cases b0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide]
          linear_combination hηBorth i
    have hAB_f : (a 0 b0 - a 0 (1 - b0)) * (star (b 0 b0) - star (b 1 b0)) = 0 := by
      have h := hP_A_B; simp only [Fin.sum_univ_two] at h
      change a 0 0 * star (b 0 0) + a 0 1 * star (b 0 1) + (a 1 0 * star (b 1 0) + a 1 1 * star (b 1 1)) = 0 at h
      rcases qubit_cases b0 with rfl | rfl
      · have hb0' := hb1 0; have hb1' := hb1 1
        simp only [show (1 : Qubit) - 0 = 1 by decide] at hb0' hb1' ⊢
        rw [ha1 0, ha1 1, hb0', hb1', star_neg, star_neg] at h; linear_combination h
      · have h0 : b 0 0 = -b 0 1 := by linear_combination hηBorth 0
        have h1 : b 1 0 = -b 1 1 := by linear_combination hηBorth 1
        simp only [show (1 : Qubit) - 1 = 0 by decide]
        rw [ha1 0, ha1 1, h0, h1, star_neg, star_neg] at h; linear_combination h
    have hParEq : η 0 b0 * star (ηPar 0 b0) = η 1 (1 - b0) * star (ηPar 1 (1 - b0)) := by
      rcases hSameA_or with ⟨hOpp, hIsAB⟩ | hIsB
      · -- `qPerp = mAB`, `qPar = mB`: show `b 0 b0 = b 1 (1 - b0)`!
        rw [(hIsAB 0 b0).2, (hIsAB 1 (1 - b0)).2] at hwEq
        change a 0 b0 * star (c 0 b0) = a 1 (1 - b0) * star (c 1 (1 - b0)) at hwEq
        rw [(hIsAB 0 b0).1, (hIsAB 1 (1 - b0)).1]
        change b 0 b0 = b 1 (1 - b0)
        have hOpp0 : a 0 b0 * star (c 0 b0) + a 0 (1 - b0) * star (c 0 (1 - b0)) = 0 := by
          have h := hOpp 0
          rw [(hIsAB 0 0).2, (hIsAB 0 1).2] at h
          rcases qubit_cases b0 with rfl | rfl
          · exact h
          · simp only [show (1 : Qubit) - 1 = 0 by decide]; linear_combination h
        have hOpp1 : a 1 b0 * star (c 1 b0) + a 1 (1 - b0) * star (c 1 (1 - b0)) = 0 := by
          have h := hOpp 1
          rw [(hIsAB 1 0).2, (hIsAB 1 1).2] at h
          rcases qubit_cases b0 with rfl | rfl
          · exact h
          · simp only [show (1 : Qubit) - 1 = 0 by decide]; linear_combination h
        -- First prove `b 1 b0 = -b 0 b0` (so `b 1 (1 - b0) = -b 1 b0 = b 0 b0`!):
        rcases mul_eq_zero.mp hAB_f with hA01 | hB01
        · have hAeq : a 0 (1 - b0) = a 0 b0 := by linear_combination -hA01
          have hc01 : c 0 (1 - b0) = -c 0 b0 := by
            rw [hAeq] at hOpp0
            have h1 := (mul_eq_zero.mp (show a 0 b0 * (star (c 0 b0) + star (c 0 (1 - b0))) = 0 by linear_combination hOpp0)).resolve_left
              (norm_one_ne_zero (by simp [a, hη, hηA]))
            have h2 := congrArg star h1; simp only [star_add, star_star, star_zero] at h2; linear_combination h2
          have hc11 : c 1 (1 - b0) = -c 0 b0 := by
            rw [ha1 (1 - b0), hAeq] at hwEq
            have h1 := (mul_eq_zero.mp (show a 0 b0 * (star (c 0 b0) + star (c 1 (1 - b0))) = 0 by linear_combination hwEq)).resolve_left
              (norm_one_ne_zero (by simp [a, hη, hηA]))
            have h2 := congrArg star h1; simp only [star_add, star_star, star_zero] at h2; linear_combination h2
          have hc10 : c 1 b0 = c 0 b0 := by
            have h1 := hP_m_AB; simp only [Fin.sum_univ_two] at h1
            change c 0 0 + c 0 1 + (c 1 0 + c 1 1) = 0 at h1
            rcases qubit_cases b0 with rfl | rfl <;>
              · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hc01 hc11 ⊢
                linear_combination h1 - hc01 - hc11
          have hPB := hP_B_AB; simp only [Fin.sum_univ_two] at hPB
          change b 0 0 * star (c 0 0) + b 0 1 * star (c 0 1) + (b 1 0 * star (c 1 0) + b 1 1 * star (c 1 1)) = 0 at hPB
          have hBsum : (2 : ℂ) * (b 0 b0 + b 1 b0) * star (c 0 b0) = 0 := by
            rcases qubit_cases b0 with rfl | rfl
            · have hb0' := hb1 0; have hb1' := hb1 1
              simp only [show (1 : Qubit) - 0 = 1 by decide] at hb0' hb1' hc01 hc11 hc10 ⊢
              rw [hb0', hb1', hc01, hc10, hc11, star_neg] at hPB; linear_combination hPB
            · have hb0' : b 0 0 = -b 0 1 := by linear_combination hηBorth 0
              have hb1' : b 1 0 = -b 1 1 := by linear_combination hηBorth 1
              simp only [show (1 : Qubit) - 1 = 0 by decide] at hc01 hc11 hc10 ⊢
              rw [hb0', hb1', hc01, hc10, hc11, star_neg] at hPB; linear_combination hPB
          have hBopp : b 0 b0 + b 1 b0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hBsum).resolve_right (star_ne_zero.mpr (norm_one_ne_zero (by simp [c, hη, hηAB]))))).resolve_left (by norm_num)
          rw [hb1 1]; linear_combination hBopp
        · -- `b 1 b0 = b 0 b0` contradicts `hwEq`!
          have hBeq : b 1 b0 = b 0 b0 := by
            have := congrArg star (sub_eq_zero.mp hB01); simp only [star_star] at this; exact this.symm
          -- `b ⊥ c` and `1 ⊥ c` force `c 1 b0 = -c 0 b0` and `c 1 (1 - b0) = -c 0 (1 - b0)`!
          have h1 := hP_m_AB; simp only [Fin.sum_univ_two] at h1
          change c 0 0 + c 0 1 + (c 1 0 + c 1 1) = 0 at h1
          have hPB := hP_B_AB; simp only [Fin.sum_univ_two] at hPB
          change b 0 0 * star (c 0 0) + b 0 1 * star (c 0 1) + (b 1 0 * star (c 1 0) + b 1 1 * star (c 1 1)) = 0 at hPB
          have hBfac : b 0 b0 * (star (c 0 b0) - star (c 0 (1 - b0)) + star (c 1 b0) - star (c 1 (1 - b0))) = 0 := by
            rcases qubit_cases b0 with rfl | rfl
            · have hb0' := hb1 0; have hb1' := hb1 1
              simp only [show (1 : Qubit) - 0 = 1 by decide] at hb0' hb1' hBeq ⊢
              rw [hb0', hb1', hBeq] at hPB; linear_combination hPB
            · have hb0' : b 0 0 = -b 0 1 := by linear_combination hηBorth 0
              have hb1' : b 1 0 = -b 1 1 := by linear_combination hηBorth 1
              simp only [show (1 : Qubit) - 1 = 0 by decide] at hBeq ⊢
              rw [hb0', hb1', hBeq] at hPB; linear_combination hPB
          have hBfac' := (mul_eq_zero.mp hBfac).resolve_left (norm_one_ne_zero (by simp [b, hη, hηB]))
          have h1s : star (c 0 b0) + star (c 0 (1 - b0)) + star (c 1 b0) + star (c 1 (1 - b0)) = 0 := by
            have := congrArg star h1; simp only [star_add, star_zero] at this
            rcases qubit_cases b0 with rfl | rfl <;>
              · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide]; linear_combination this
          have hc11_s : star (c 1 (1 - b0)) = -star (c 0 (1 - b0)) := by
            have h2 : (2 : ℂ) * (star (c 0 (1 - b0)) + star (c 1 (1 - b0))) = 0 := by linear_combination h1s - hBfac'
            have h3 := (mul_eq_zero.mp h2).resolve_left (by norm_num); linear_combination h3
          rw [ha1 (1 - b0), hc11_s, neg_mul, mul_neg, neg_neg] at hwEq
          have h2 : (2 : ℂ) * (a 0 b0 * star (c 0 b0)) = 0 := by linear_combination hOpp0 + hwEq
          exact (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [a, c, hη, hηA, hηAB])) h2).elim
      · -- `qPerp = mB`, `qPar = mAB`:
        rw [(hIsB 0 b0).2, (hIsB 1 (1 - b0)).2] at hwEq
        change a 0 b0 * star (b 0 b0) = a 1 (1 - b0) * star (b 1 (1 - b0)) at hwEq
        rw [ha1 (1 - b0), hb1 1, star_neg, neg_mul, mul_neg, neg_neg] at hwEq
        have hAeq_Beq : a 0 (1 - b0) = a 0 b0 ∧ b 1 b0 = b 0 b0 := by
          rcases mul_eq_zero.mp hAB_f with hA01 | hB01
          · have hAeq : a 0 (1 - b0) = a 0 b0 := by linear_combination -hA01
            rw [hAeq] at hwEq
            have hBeq' := (mul_eq_zero.mp (show a 0 b0 * (star (b 0 b0) - star (b 1 b0)) = 0 by linear_combination hwEq)).resolve_left
              (norm_one_ne_zero (by simp [a, hη, hηA]))
            have hBeq := congrArg star (sub_eq_zero.mp hBeq'); simp only [star_star] at hBeq
            exact ⟨hAeq, hBeq.symm⟩
          · have hBeq := congrArg star (sub_eq_zero.mp hB01); simp only [star_star] at hBeq
            rw [← hBeq] at hwEq
            have hAeq' := (mul_eq_zero.mp (show (a 0 b0 - a 0 (1 - b0)) * star (b 0 b0) = 0 by linear_combination hwEq)).resolve_right
              (star_ne_zero.mpr (norm_one_ne_zero (by simp [b, hη, hηB])))
            exact ⟨(sub_eq_zero.mp hAeq').symm, hBeq.symm⟩
        rw [(hIsB 0 b0).1, (hIsB 1 (1 - b0)).1]
        change c 0 b0 = c 1 (1 - b0)
        have h2 : a 0 b0 * (star (c 0 b0) + star (c 0 (1 - b0)) - star (c 1 b0) - star (c 1 (1 - b0))) = 0 := by
          have h := hP_A_AB; simp only [Fin.sum_univ_two] at h
          change a 0 0 * star (c 0 0) + a 0 1 * star (c 0 1) + (a 1 0 * star (c 1 0) + a 1 1 * star (c 1 1)) = 0 at h
          rcases qubit_cases b0 with rfl | rfl
          · simp only [show (1 : Qubit) - 0 = 1 by decide] at hAeq_Beq ⊢
            rw [ha1 0, ha1 1, hAeq_Beq.1] at h; linear_combination h
          · simp only [show (1 : Qubit) - 1 = 0 by decide] at hAeq_Beq ⊢
            rw [ha1 0, ha1 1, hAeq_Beq.1] at h; linear_combination h
        have h3 : b 0 b0 * (star (c 0 b0) - star (c 0 (1 - b0)) + star (c 1 b0) - star (c 1 (1 - b0))) = 0 := by
          have h := hP_B_AB; simp only [Fin.sum_univ_two] at h
          change b 0 0 * star (c 0 0) + b 0 1 * star (c 0 1) + (b 1 0 * star (c 1 0) + b 1 1 * star (c 1 1)) = 0 at h
          rcases qubit_cases b0 with rfl | rfl
          · have hb0' := hb1 0; have hb1' := hb1 1
            simp only [show (1 : Qubit) - 0 = 1 by decide] at hb0' hb1' hAeq_Beq ⊢
            rw [hb0', hb1', hAeq_Beq.2] at h; linear_combination h
          · have hb0' : b 0 0 = -b 0 1 := by linear_combination hηBorth 0
            have hb1' : b 1 0 = -b 1 1 := by linear_combination hηBorth 1
            simp only [show (1 : Qubit) - 1 = 0 by decide] at hAeq_Beq ⊢
            rw [hb0', hb1', hAeq_Beq.2] at h; linear_combination h
        have h2' := (mul_eq_zero.mp h2).resolve_left (norm_one_ne_zero (by simp [a, hη, hηA]))
        have h3' := (mul_eq_zero.mp h3).resolve_left (norm_one_ne_zero (by simp [b, hη, hηB]))
        have h2s : c 0 b0 + c 0 (1 - b0) - c 1 b0 - c 1 (1 - b0) = 0 := by
          have := congrArg star h2'; simp only [star_add, star_sub, star_star, star_zero] at this; exact this
        have h3s : c 0 b0 - c 0 (1 - b0) + c 1 b0 - c 1 (1 - b0) = 0 := by
          have := congrArg star h3'; simp only [star_add, star_sub, star_star, star_zero] at this; exact this
        have h4 : (2 : ℂ) * (c 0 b0 - c 1 (1 - b0)) = 0 := by linear_combination h2s + h3s
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
    have hneB : b0 ≠ 1 - b0 := by rcases qubit_cases b0 with rfl | rfl <;> decide
    exact hKill2_par (0, b0) (1, 1 - b0) (0, 1 - b0) (1, b0)
      (fun h => (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj h).1)
      (fun h => hneB (Prod.mk.inj h).2)
      (fun h => (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj h).1)
      (fun h => (by decide : (1 : Qubit) ≠ 0) (Prod.mk.inj h).1)
      (fun h => hneB.symm (Prod.mk.inj h).2)
      (fun h => (by decide : (0 : Qubit) ≠ 1) (Prod.mk.inj h).1)
      hM0 hM1 hNM0 hNM1 hParEq
  -- Now exhaust all 16 truth-value combinations of `IsMonomialCol g (r a b)` in Subcase A1!
  by_cases h00 : IsMonomialCol g (r 0 0) <;>
  by_cases h10 : IsMonomialCol g (r 1 0) <;>
  by_cases h01 : IsMonomialCol g (r 0 1) <;>
  by_cases h11 : IsMonomialCol g (r 1 1)
  · obtain ⟨a0, b0, hNM⟩ := hExPair
    rcases qubit_cases a0 with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
      first | exact (hNM h00).elim | exact (hNM h10).elim | exact (hNM h01).elim | exact (hNM h11).elim
  · exact (hKill3 (0,0) (1,0) (0,1) (1,1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h00 h10 h01 h11).elim
  · exact (hKill3 (0,0) (1,0) (1,1) (0,1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h00 h10 h11 h01).elim
  · exact Or.inl ⟨h00, h10, h01, h11⟩
  · exact (hKill3 (0,0) (0,1) (1,1) (1,0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h00 h01 h11 h10).elim
  · exact (hKill2_sameA 0 h00 h01 h10 h11).elim
  · exact (hKill2_diag 0 h00 h11 h01 h10).elim
  · exact (hKill1 0 0 h00 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact (hKill3 (1,0) (0,1) (1,1) (0,0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h10 h01 h11 h00).elim
  · exact (hKill2_diag 1 h01 h10 h00 h11).elim
  · exact (hKill2_sameA 1 h10 h11 h00 h01).elim
  · exact (hKill1 1 0 h10 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact Or.inr (Or.inl ⟨h00, h10, h01, h11⟩)
  · exact (hKill1 0 1 h01 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact (hKill1 1 1 h11 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact Or.inr (Or.inr fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> assumption)

private theorem ab4_disj_classify_A2
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hAuto : AutoStateRankGe3 W) {g : SiteMat} (hg : localLiftA g ∈ ctx.G) {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (_hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmBneA : ∀ a b, mB a ≠ mA b)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k : Bus, ∀ c1 c2 x1 x2 : Qubit, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hExPair : ∃ a0 b0, ¬ IsMonomialCol g (r a0 b0))
    (hgUnitR : g * gᴴ = 1)
    (hP : ∀ a b : Qubit, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    {t0 : Qubit} {φ φp : ℂ} (hφ : ‖φ‖ = 1) (hφp : ‖φp‖ = 1)
    (hvA_eq : ∀ c : Qubit, vA c = φ * uY t0 c)
    (hvAp_eq : ∀ c : Qubit, vAperp c = φp * uY (1 - t0) c)
    (huYne0 : ∀ q : Qubit, uY q 0 ≠ 0)
    (huY_self : ∀ q : Qubit, ∑ c : Qubit, star (uY q c) * uY q c = 1)
    (huY_orth01 : ∑ c : Qubit, star (uY t0 c) * uY (1 - t0) c = 0)
    (huY_orth10 : ∑ c : Qubit, star (uY (1 - t0) c) * uY t0 c = 0)
    (hPairData : ∀ a b : Qubit, ¬ IsMonomialCol g (r a b) →
      ∃ (r' k k' : Bus) (s : Qubit) (z00 z10 z01 z11 : ℂ),
        r' ≠ r a b ∧ k ≠ k' ∧ (∀ a' b', r' ≠ r a' b') ∧
        ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
        z00 * star z01 + z10 * star z11 = 0 ∧
        (∀ x c m', g (c, m') (x, r a b) =
          uY s c * (if m' = k then z00 * star (uY t0 x) else if m' = k' then z10 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c m', g (c, m') (x, r') =
          uY (1 - s) c * (if m' = k then z01 * star (uY t0 x) else if m' = k' then z11 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c i', g (c, k) (x, i') ≠ 0 → i' = r a b ∨ i' = r') ∧
        (∀ x c i', g (c, k') (x, i') ≠ 0 → i' = r a b ∨ i' = r'))
    {kOut : Qubit → Qubit → Bus}
    (hkOut_zero : ∀ a b row, row ≠ kOut a b → ∀ c d x y,
      ∑ a' : Qubit, g (c, row) (a', r a b) * W ((a', d), r a b) ((x, y), m) = 0)
    (hkOut_nz : ∀ a b, ∃ c x, g (c, kOut a b) (x, r a b) ≠ 0)
    (hkOut_inj : ∀ a1 b1 a2 b2 : Qubit, kOut a1 b1 = kOut a2 b2 → a1 = a2 ∧ b1 = b2)
    {Umono : Qubit → Qubit → CMatrix Qubit Qubit}
    (hUmonoL : ∀ a b, (Umono a b)ᴴ * Umono a b = 1)
    (hUmonoR : ∀ a b, Umono a b * (Umono a b)ᴴ = 1)
    (hUmonoG : ∀ a b, IsMonomialCol g (r a b) →
      ∀ x c m', g (c, m') (x, r a b) = if m' = kOut a b then Umono a b c x else 0)
    (hFwdSum4 : ∀ (q : Bus), q ≠ m →
      ∑ a : Qubit, ∑ b : Qubit,
        mediatorBlock (localLiftA g * W) (kOut a b) m * ctx.ω.matrix *
          (mediatorBlock (localLiftA g * W) (kOut a b) q)ᴴ = 0)
    (hFwd_mA0 : ∑ a : Qubit, ∑ b : Qubit,
      (if IsMonomialCol g (r a b) then
        (η a b * star (ηA a b)) • Matrix.vecMulVec ((Umono a b).mulVec vA) (star ((Umono a b).mulVec vAperp))
      else 0) = 0)
    (hKill1 : ∀ a1 b1 : Qubit, IsMonomialCol g (r a1 b1) →
      (∀ a b, (a, b) ≠ (a1, b1) → ¬ IsMonomialCol g (r a b)) → False)
    (hmAeq : mA 0 = mA 1) (hvBAeq : vBA 1 = vBA 0)
    (hDisjB : ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0) :
    (IsMonomialCol g (r 0 0) ∧ IsMonomialCol g (r 1 0) ∧ ¬ IsMonomialCol g (r 0 1) ∧ ¬ IsMonomialCol g (r 1 1)) ∨
    (¬ IsMonomialCol g (r 0 0) ∧ ¬ IsMonomialCol g (r 1 0) ∧ IsMonomialCol g (r 0 1) ∧ IsMonomialCol g (r 1 1)) ∨
    (∀ a b : Qubit, ¬ IsMonomialCol g (r a b)) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  let X : Qubit → Qubit → CMatrix Qubit Qubit := fun a b =>
    Matrix.vecMulVec ((Umono a b).mulVec vA) (star ((Umono a b).mulVec vAperp))
  have hX_frob : ∀ a b, ∑ i : Qubit, ∑ j : Qubit, ‖X a b i j‖ ^ 2 = 1 := fun a b =>
    outer_unit_frob_one (unit_mulVec_unit (hUmonoL a b) hvA) (unit_mulVec_unit (hUmonoL a b) hvAp)
  -- First prove `mA 0` is supported ONLY on `{r 0 0, r 1 0, r 0 1, r 1 1}` (since it is nonzero on all 4 distinct rows!):
  have hWA0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA 0) =
      ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := fun a b x y c d => by
    rcases qubit_cases b with rfl | rfl
    · exact hWA a 0 x y c d
    · rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d
  have hψN : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1 := fun a b => by simpa using hψ a b a b
  have hSuppA0 : ∀ row : Bus, (∀ a b, row ≠ r a b) → mediatorBlock W row (mA 0) = 0 :=
    ab4_col_supp_eq_four_of_full (ctx.hG_unit W hW).1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψN
      (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
  -- From `fwd_W(mB a, mA 0) = 0`, `mB a` and `mA 0` ONLY overlap on `{r a 0, r a 1}`!
  -- Therefore `ηB a 0 * star (ηA a 0) + ηB a 1 * star (ηA a 1) = 0`, hence `η a 0 * star (ηA a 0) = η a 1 * star (ηA a 1)`!
  have hBA_orth : ∀ a : Qubit, ηB a 0 * star (ηA a 0) + ηB a 1 * star (ηA a 1) = 0 := by
    intro a
    have hAnn := (ctx.hAnn W hW (matUnit (mB a) (mA 0)) (data.hB1 (mB a) (mA 0) (hmBneA a 0))).1
    rw [partialTraceRight_mul_matUnit] at hAnn
    let S2 : Finset Bus := {r a 0, r a 1}
    have hSub : ∑ row : Bus, mediatorBlock W row (mB a) * ctx.ω.matrix * (mediatorBlock W row (mA 0))ᴴ =
        ∑ row ∈ S2, mediatorBlock W row (mB a) * ctx.ω.matrix * (mediatorBlock W row (mA 0))ᴴ := by
      symm; refine Finset.sum_subset (Finset.subset_univ S2) fun row _ hNot => ?_
      by_cases hIn : ∃ a' b', row = r a' b'
      · obtain ⟨a', b', rfl⟩ := hIn
        have ha' : a' = 1 - a := by
          apply qubit_eq_one_sub_of_ne; intro hEq; subst hEq
          apply hNot; rcases qubit_cases b' with rfl | rfl <;> simp [S2]
        rw [ha', hDisjB a b', Matrix.zero_mul, Matrix.zero_mul]
      · push_neg at hIn; rw [hSuppA0 row hIn, Matrix.conjTranspose_zero, Matrix.mul_zero]
    rw [hSub, Finset.sum_pair (fun h => absurd (hrInj _ _ _ _ h).2 (by decide))] at hAnn
    have hCon : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (vAB a c1) * star (vBperp d1) *
          (mediatorBlock W (r a 0) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 0) (mA 0))ᴴ +
           mediatorBlock W (r a 1) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 1) (mA 0))ᴴ)
            (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2 = 0 := by rw [hAnn]; simp
    have hRowVal : ∀ b : Qubit,
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (vAB a c1) * star (vBperp d1) *
            (mediatorBlock W (r a b) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a b) (mA 0))ᴴ)
              (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2 =
        (4 : ℂ)⁻¹ * (ηB a b * star (ηA a b)) := by
      intro b
      have hC : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (vAB a c1) * star (vBperp d1) *
            (mediatorBlock W (r a b) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a b) (mA 0))ᴴ)
              (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2 =
          (∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2) *
            (ηB a b * star (ηA a b)) *
            (∑ c1, star (vAB a c1) * vAB a c1) * (∑ d1, star (vBperp d1) * vBperp d1) *
            (∑ c2, star (vAperp c2) * vAperp c2) * (∑ d2, star (vBA 0 d2) * vBA 0 d2) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type]
        simp_rw [hWB a b, hWA0 a b]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
      rw [hC, hP a b, hvAB a, hvBp, hvAp, hvBA 0]; ring
    have hSplit :
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (vAB a c1) * star (vBperp d1) *
            (mediatorBlock W (r a 0) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 0) (mA 0))ᴴ +
             mediatorBlock W (r a 1) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 1) (mA 0))ᴴ)
              (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2 =
        (∑ c1, ∑ d1, ∑ c2, ∑ d2, star (vAB a c1) * star (vBperp d1) *
            (mediatorBlock W (r a 0) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 0) (mA 0))ᴴ) (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2) +
        (∑ c1, ∑ d1, ∑ c2, ∑ d2, star (vAB a c1) * star (vBperp d1) *
            (mediatorBlock W (r a 1) (mB a) * ctx.ω.matrix * (mediatorBlock W (r a 1) (mA 0))ᴴ) (c1, d1) (c2, d2) * vAperp c2 * vBA 0 d2) := by
      simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
    rw [hSplit, hRowVal 0, hRowVal 1] at hCon
    have hMul : (4 : ℂ)⁻¹ * (ηB a 0 * star (ηA a 0) + ηB a 1 * star (ηA a 1)) = 0 := by linear_combination hCon
    exact (mul_eq_zero.mp hMul).resolve_left (by norm_num)
  have hA_same : ∀ a : Qubit, η a 0 * star (ηA a 0) = η a 1 * star (ηA a 1) := by
    intro a
    have hB := hηBorth a
    have hBA := hBA_orth a
    have hMul : (η a 0 * star (ηB a 0)) * (ηB a 0 * star (ηA a 0)) +
        (η a 1 * star (ηB a 1)) * (ηB a 1 * star (ηA a 1)) =
        η a 0 * star (ηA a 0) + η a 1 * star (ηA a 1) := by
      have h0 : star (ηB a 0) * ηB a 0 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hηB a 0)
      have h1 : star (ηB a 1) * ηB a 1 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hηB a 1)
      calc _ = η a 0 * (star (ηB a 0) * ηB a 0) * star (ηA a 0) + η a 1 * (star (ηB a 1) * ηB a 1) * star (ηA a 1) := by ring
        _ = _ := by rw [h0, h1]; ring
    have hB1 : η a 1 * star (ηB a 1) = -(η a 0 * star (ηB a 0)) := by linear_combination hB
    have hBA1 : ηB a 1 * star (ηA a 1) = -(ηB a 0 * star (ηA a 0)) := by linear_combination hBA
    have hDiff : (η a 0 * star (ηB a 0)) * (ηB a 0 * star (ηA a 0) + ηB a 1 * star (ηA a 1)) = 0 := by
      rw [hBA, mul_zero]
    have hEq0 : (η a 0 * star (ηB a 0)) * (ηB a 0 * star (ηA a 0)) = η a 0 * star (ηA a 0) := by
      have h0 : star (ηB a 0) * ηB a 0 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hηB a 0)
      calc _ = η a 0 * (star (ηB a 0) * ηB a 0) * star (ηA a 0) := by ring
        _ = _ := by rw [h0, mul_one]
    have hEq1 : (η a 0 * star (ηB a 0)) * (ηB a 1 * star (ηA a 1)) = -(η a 1 * star (ηA a 1)) := by
      have h1 : star (ηB a 1) * ηB a 1 = 1 := by rw [mul_comm]; exact norm_one_mul_star (hηB a 1)
      calc (η a 0 * star (ηB a 0)) * (ηB a 1 * star (ηA a 1))
          = -(η a 1 * star (ηB a 1)) * (ηB a 1 * star (ηA a 1)) := by rw [hB1, neg_neg]
        _ = -(η a 1 * (star (ηB a 1) * ηB a 1) * star (ηA a 1)) := by ring
        _ = _ := by rw [h1, mul_one]
    have : η a 0 * star (ηA a 0) - η a 1 * star (ηA a 1) = 0 := by
      linear_combination hDiff - hEq0 - hEq1
    linear_combination this
  -- Helper: for any `a : Qubit`, decompose `vAB a = c0 • vA + c1 • vAperp` (`c0 = ⟨vA | vAB a⟩`, `c1 = ⟨vAperp | vAB a⟩`):
  have hDecompB : ∀ a : Qubit,
      let c0 := ∑ c, star (vA c) * vAB a c
      let c1 := ∑ c, star (vAperp c) * vAB a c
      (∀ c, vAB a c = c0 * vA c + c1 * vAperp c) ∧ c0 * star c0 + c1 * star c1 = 1 := by
    intro a
    let c0 := ∑ c, star (vA c) * vAB a c
    let c1 := ∑ c, star (vAperp c) * vAB a c
    have hU : (Matrix.of fun i j : Qubit => if j = 0 then vA i else vAperp i)ᴴ *
        (Matrix.of fun i j : Qubit => if j = 0 then vA i else vAperp i) = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa using hvA
      · simpa using hvAorth
      · have h := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at h
        simpa [mul_comm] using h
      · simpa using hvAp
    have hUR := mul_eq_one_comm.mp hU
    have hVec : ∀ c, vAB a c = c0 * vA c + c1 * vAperp c := by
      intro c
      have hC : ∀ i, ∑ j : Qubit, (vA c * star (vA i) + vAperp c * star (vAperp i)) * vAB a i = _ := fun _ => rfl
      have hId : ∀ i, vA c * star (vA i) + vAperp c * star (vAperp i) = if c = i then 1 else 0 := by
        intro i; have h := congrFun (congrFun hUR c) i
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two] using h
      calc vAB a c = ∑ i : Qubit, (if c = i then 1 else 0) * vAB a i := by simp
        _ = ∑ i : Qubit, (vA c * star (vA i) + vAperp c * star (vAperp i)) * vAB a i :=
            Finset.sum_congr rfl fun i _ => by rw [hId i]
        _ = c0 * vA c + c1 * vAperp c := by simp only [c0, c1, Fin.sum_univ_two]; ring
    have hNorm : c0 * star c0 + c1 * star c1 = 1 := by
      have h1 : ∑ c, star (vAB a c) * vAB a c = (c0 * star c0) * (∑ c, star (vA c) * vA c) +
          (c1 * star c1) * (∑ c, star (vAperp c) * vAperp c) +
          (star c0 * c1) * (∑ c, star (vA c) * vAperp c) +
          (star c1 * c0) * (∑ c, star (vAperp c) * vA c) := by
        simp_rw [hVec]; simp only [Fin.sum_univ_two, star_add, star_mul']; ring
      have hOrth' : ∑ c, star (vAperp c) * vA c = 0 := by
        have h := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at h
        simpa [mul_comm] using h
      rw [hvAB a, hvA, hvAp, hvAorth, hOrth'] at h1; linear_combination -h1
    exact ⟨hVec, hNorm⟩
  -- Helper: if `r a0 0` and `r a0 1` are BOTH `MonoA`, and `r (1 - a0) b` is `PairA` (for `b` in `{0, 1}` that isn't MonoA),
  -- and we assume `X a0 0 = X a0 1` vs `X a0 0 = -X a0 1`!
  -- Even better: for ANY `a0 : Qubit` with BOTH `IsMonomialCol g (r a0 0)` and `IsMonomialCol g (r a0 1)`:
  -- Prove `X a0 0 = X a0 1` unconditionally (whenever at least one of `{r (1 - a0) 0, r (1 - a0) 1}` is NOT `MonoA`)!
  have hTwoMono_X_eq : ∀ a0 : Qubit,
      IsMonomialCol g (r a0 0) → IsMonomialCol g (r a0 1) →
      (¬ IsMonomialCol g (r (1 - a0) 0) ∨ ¬ IsMonomialCol g (r (1 - a0) 1)) →
      X a0 0 = X a0 1 := by
    intro a0 hM0 hM1 hNotOther
    -- Helper: for any `b : Qubit`, if `¬ IsMonomialCol g (r (1 - a0) b)` and `W_{r' (1-a0) b, mB a0} ≠ 0`,
    -- then `vAB a0` aligns with `uY t0` or `uY (1 - t0)`!
    let P0 : CMatrix Qubit Qubit := Matrix.vecMulVec ((Umono a0 0).mulVec vA) (star ((Umono a0 0).mulVec vA))
    let P1 : CMatrix Qubit Qubit := Matrix.vecMulVec ((Umono a0 1).mulVec vA) (star ((Umono a0 1).mulVec vA))
    let Pp0 : CMatrix Qubit Qubit := Matrix.vecMulVec ((Umono a0 0).mulVec vAperp) (star ((Umono a0 0).mulVec vAperp))
    let Pp1 : CMatrix Qubit Qubit := Matrix.vecMulVec ((Umono a0 1).mulVec vAperp) (star ((Umono a0 1).mulVec vAperp))
    have hP_sum : ∀ b : Qubit, Matrix.vecMulVec ((Umono a0 b).mulVec vA) (star ((Umono a0 b).mulVec vA)) +
        Matrix.vecMulVec ((Umono a0 b).mulVec vAperp) (star ((Umono a0 b).mulVec vAperp)) = 1 := by
      intro b
      let M : CMatrix Qubit Qubit := Matrix.of fun i j => if j = 0 then (Umono a0 b).mulVec vA i else (Umono a0 b).mulVec vAperp i
      have hML : Mᴴ * M = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, M]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
        · simpa using unit_mulVec_unit (hUmonoL a0 b) hvA
        · simpa using unit_mulVec_orth (hUmonoL a0 b) hvAorth
        · have h := congrArg star (unit_mulVec_orth (hUmonoL a0 b) hvAorth)
          simp only [star_sum, star_mul', star_star, star_zero] at h; simpa [mul_comm] using h
        · simpa using unit_mulVec_unit (hUmonoL a0 b) hvAp
      have hMR := mul_eq_one_comm.mp hML
      ext i j; have h := congrFun (congrFun hMR i) j
      simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two] using h
    have hPp_diff : Pp0 - Pp1 = -(P0 - P1) := by
      have h0 := hP_sum 0; have h1 := hP_sum 1
      ext i j; have e0 := congrFun (congrFun h0 i) j; have e1 := congrFun (congrFun h1 i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply] at e0 e1 ⊢
      linear_combination e0 - e1
    obtain ⟨hvAB_dec, hcNorm⟩ := hDecompB a0
    set c0 : ℂ := ∑ c, star (vA c) * vAB a0 c
    set c1 : ℂ := ∑ c, star (vAperp c) * vAB a0 c
    -- Compute `fwd_{W'}(m, mB a0) = 0` whenever every non-mono row `r (1-a0) b` has `W'_{kOut (1-a0) b, m} * ω * (W'_{kOut (1-a0) b, mB a0})ᴴ = 0`!
    have hOfFwdM : (∀ b : Qubit, ¬ IsMonomialCol g (r (1 - a0) b) →
        mediatorBlock W' (kOut (1 - a0) b) m * ctx.ω.matrix * (mediatorBlock W' (kOut (1 - a0) b) (mB a0))ᴴ = 0) →
        star c0 • (P0 - P1) + star c1 • (X a0 0 - X a0 1) = 0 := by
      intro hZeroPair
      have h0 := hFwdSum4 (mB a0) (hmBne a0)
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ a : Qubit, ∑ b : Qubit,
            mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB a0))ᴴ)
            (a1, d1) (a2, d2) * vBperp d2 = 0 := by rw [h0]; simp
      have hSwap :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ a : Qubit, ∑ b : Qubit,
              mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB a0))ᴴ)
              (a1, d1) (a2, d2) * vBperp d2 =
          ∑ a : Qubit, ∑ b : Qubit,
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB a0))ᴴ)
                (a1, d1) (a2, d2) * vBperp d2 := by
        simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSwap] at hCon
      have hOtherZ : ∀ b : Qubit,
          mediatorBlock W' (kOut (1 - a0) b) m * ctx.ω.matrix * (mediatorBlock W' (kOut (1 - a0) b) (mB a0))ᴴ = 0 := by
        intro b
        by_cases hMb : IsMonomialCol g (r (1 - a0) b)
        · have hBlkZ : mediatorBlock W' (kOut (1 - a0) b) (mB a0) = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut (1 - a0) b) ((x, y), mB a0) = 0
            rw [localLiftA_mul_apply, Finset.sum_eq_single (r (1 - a0) b)]
            · apply Finset.sum_eq_zero; intro a' _
              have hz : W ((a', d), r (1 - a0) b) ((x, y), mB a0) = 0 := congrFun (congrFun (hDisjB a0 b) (a', d)) (x, y)
              rw [hz, mul_zero]
            · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
              rw [isMonomialCol_row_zero hgUnitR (hUmonoR (1 - a0) b) (hUmonoG (1 - a0) b hMb) a' c r0 hr0, zero_mul]
            · intro h0'; exact (h0' (Finset.mem_univ _)).elim
          rw [hBlkZ]; simp
        · exact hZeroPair b hMb
      have hA0Term : ∀ b : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut a0 b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a0 b) (mB a0))ᴴ)
              (a1, d1) (a2, d2) * vBperp d2 =
          (4 : ℂ)⁻¹ * (η a0 b * star (ηB a0 b)) *
            ((Umono a0 b).mulVec vA a1 * star ((Umono a0 b).mulVec (vAB a0) a2)) := by
        intro b
        have hMb : IsMonomialCol g (r a0 b) := by rcases qubit_cases b with rfl | rfl <;> assumption
        exact ab4_disj_mono_fwd_term hgUnitR (hUmonoR a0 b) (hUmonoG a0 b hMb) hvB hvBp (hP a0 b)
          (hWm a0 b) (hWB a0 b) a1 a2
      have hSum2 : ∑ a : Qubit, ∑ b : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB a0))ᴴ)
              (a1, d1) (a2, d2) * vBperp d2 =
          (4 : ℂ)⁻¹ * (η a0 0 * star (ηB a0 0)) *
            (star c0 * (P0 a1 a2 - P1 a1 a2) + star c1 * (X a0 0 a1 a2 - X a0 1 a1 a2)) := by
        have hSubA : ∀ b : Qubit, (Umono a0 b).mulVec (vAB a0) a2 =
            c0 * (Umono a0 b).mulVec vA a2 + c1 * (Umono a0 b).mulVec vAperp a2 := fun b => by
          simp only [Matrix.mulVec, dotProduct, hvAB_dec, Fin.sum_univ_two]; ring
        have hSign : η a0 1 * star (ηB a0 1) = -(η a0 0 * star (ηB a0 0)) := by linear_combination hηBorth a0
        rcases qubit_cases a0 with rfl | rfl <;>
          · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hOtherZ
            rw [Fin.sum_univ_two]
            simp only [hOtherZ, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
              hA0Term]
            rw [Fin.sum_univ_two]
            simp only [hSign, hSubA, P0, P1, X, Matrix.vecMulVec_apply, Pi.star_apply, star_add, star_mul']; ring
      rw [hSum2] at hCon
      have hSub := (mul_eq_zero.mp hCon).resolve_left
        (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hη, hηB])))
      simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hSub
    -- Similarly compute `fwd_{W'}(mB a0, mA 0) = 0` whenever every non-mono row `r (1-a0) b` has `W'_{k' (1-a0) b, mB a0} * ω * (W'_{k' (1-a0) b, mA 0})ᴴ = 0`!
    have hOfFwdA : (∀ b : Qubit, ¬ IsMonomialCol g (r (1 - a0) b) →
        ∀ row : Bus, (∀ b', row ≠ kOut a0 b') →
          (∃ c x, g (c, row) (x, r (1 - a0) b) ≠ 0) →
          mediatorBlock W' row (mB a0) * ctx.ω.matrix * (mediatorBlock W' row (mA 0))ᴴ = 0) →
        c0 • (X a0 0 - X a0 1) - c1 • (P0 - P1) = 0 := by
      intro hZeroPairA
      have hAnn := (ctx.hAnn W' hW'mem (matUnit (mB a0) (mA 0)) (data.hB1 (mB a0) (mA 0) (hmBneA a0 0))).1
      rw [partialTraceRight_mul_matUnit] at hAnn
      let S2 : Finset Bus := {kOut a0 0, kOut a0 1}
      have hSub : ∑ row : Bus, mediatorBlock W' row (mB a0) * ctx.ω.matrix * (mediatorBlock W' row (mA 0))ᴴ =
          ∑ row ∈ S2, mediatorBlock W' row (mB a0) * ctx.ω.matrix * (mediatorBlock W' row (mA 0))ᴴ := by
        symm; refine Finset.sum_subset (Finset.subset_univ S2) fun row _ hNot => ?_
        have hNotA0 : ∀ b', row ≠ kOut a0 b' := fun b' h => hNot (by rcases qubit_cases b' with rfl | rfl <;> simp [S2, h])
        by_cases hHitMono : ∃ b' : Qubit, IsMonomialCol g (r (1 - a0) b') ∧ row = kOut (1 - a0) b'
        · obtain ⟨b', hMb', rfl⟩ := hHitMono
          have hBlkZ : mediatorBlock W' (kOut (1 - a0) b') (mB a0) = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut (1 - a0) b') ((x, y), mB a0) = 0
            rw [localLiftA_mul_apply, Finset.sum_eq_single (r (1 - a0) b')]
            · apply Finset.sum_eq_zero; intro a' _
              have hz : W ((a', d), r (1 - a0) b') ((x, y), mB a0) = 0 := congrFun (congrFun (hDisjB a0 b') (a', d)) (x, y)
              rw [hz, mul_zero]
            · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
              rw [isMonomialCol_row_zero hgUnitR (hUmonoR (1 - a0) b') (hUmonoG (1 - a0) b' hMb') a' c r0 hr0, zero_mul]
            · intro h0'; exact (h0' (Finset.mem_univ _)).elim
          rw [hBlkZ]; simp
        · push_neg at hHitMono
          by_cases hHit : ∃ b : Qubit, ¬ IsMonomialCol g (r (1 - a0) b) ∧ ∃ c x, g (c, row) (x, r (1 - a0) b) ≠ 0
          · obtain ⟨b, hNMb, hGnz⟩ := hHit
            exact hZeroPairA b hNMb row hNotA0 hGnz
          · push_neg at hHit
            -- Otherwise `mediatorBlock W' row (mA 0) = 0`!
            have hBlkZ : mediatorBlock W' row (mA 0) = 0 := by
              ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mA 0) = 0
              rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
              by_cases hIn : ∃ a' b', r0 = r a' b'
              · obtain ⟨a', b', rfl⟩ := hIn
                by_cases ha' : a' = a0
                · subst ha'
                  have hMb : IsMonomialCol g (r a' b') := by rcases qubit_cases b' with rfl | rfl <;> assumption
                  apply Finset.sum_eq_zero; intro x' _
                  rw [hUmonoG a' b' hMb x' c row, if_neg (hNotA0 b'), zero_mul]
                · have ha1 : a' = 1 - a0 := qubit_eq_one_sub_of_ne ha'
                  subst ha1
                  by_cases hMb : IsMonomialCol g (r (1 - a0) b')
                  · apply Finset.sum_eq_zero; intro x' _
                    rw [hUmonoG (1 - a0) b' hMb x' c row, if_neg (hHitMono b' hMb), zero_mul]
                  · apply Finset.sum_eq_zero; intro x' _; rw [hHit b' hMb c x', zero_mul]
              · push_neg at hIn; apply Finset.sum_eq_zero; intro x' _
                have hz : W ((x', d), r0) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r0 hIn) (x', d)) (x, y)
                rw [hz, mul_zero]
            rw [hBlkZ]; simp
      rw [hSub, Finset.sum_pair (fun h => absurd (hkOut_inj _ _ _ _ h).2 (by decide))] at hAnn
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) *
          (mediatorBlock W' (kOut a0 0) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 0) (mA 0))ᴴ +
           mediatorBlock W' (kOut a0 1) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 1) (mA 0))ᴴ)
            (a1, d1) (a2, d2) * vBA 0 d2 = 0 := by rw [hAnn]; simp
      have hTerm : ∀ b : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) *
            (mediatorBlock W' (kOut a0 b) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 b) (mA 0))ᴴ)
              (a1, d1) (a2, d2) * vBA 0 d2 =
          (4 : ℂ)⁻¹ * (ηB a0 b * star (ηA a0 b)) *
            ((Umono a0 b).mulVec (vAB a0) a1 * star ((Umono a0 b).mulVec vAperp a2)) := by
        intro b
        have hMb : IsMonomialCol g (r a0 b) := by rcases qubit_cases b with rfl | rfl <;> assumption
        exact ab4_disj_mono_fwd_term hgUnitR (hUmonoR a0 b) (hUmonoG a0 b hMb) hvBp (hvBA 0) (hP a0 b)
          (hWB a0 b) (hWA0 a0 b) a1 a2
      have hSplit :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) *
            (mediatorBlock W' (kOut a0 0) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 0) (mA 0))ᴴ +
             mediatorBlock W' (kOut a0 1) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 1) (mA 0))ᴴ)
              (a1, d1) (a2, d2) * vBA 0 d2 =
          (4 : ℂ)⁻¹ * (ηB a0 0 * star (ηA a0 0)) *
            (c0 * (X a0 0 a1 a2 - X a0 1 a1 a2) + c1 * (Pp0 a1 a2 - Pp1 a1 a2)) := by
        have hSplit2 :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBperp d1) *
              (mediatorBlock W' (kOut a0 0) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 0) (mA 0))ᴴ +
               mediatorBlock W' (kOut a0 1) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 1) (mA 0))ᴴ)
                (a1, d1) (a2, d2) * vBA 0 d2 =
            (∑ d1, ∑ d2, star (vBperp d1) * (mediatorBlock W' (kOut a0 0) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 0) (mA 0))ᴴ) (a1, d1) (a2, d2) * vBA 0 d2) +
            (∑ d1, ∑ d2, star (vBperp d1) * (mediatorBlock W' (kOut a0 1) (mB a0) * ctx.ω.matrix * (mediatorBlock W' (kOut a0 1) (mA 0))ᴴ) (a1, d1) (a2, d2) * vBA 0 d2) := by
          simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
        rw [hSplit2, hTerm 0, hTerm 1]
        have hSubA : ∀ b : Qubit, (Umono a0 b).mulVec (vAB a0) a1 =
            c0 * (Umono a0 b).mulVec vA a1 + c1 * (Umono a0 b).mulVec vAperp a1 := fun b => by
          simp only [Matrix.mulVec, dotProduct, hvAB_dec, Fin.sum_univ_two]; ring
        have hSign : ηB a0 1 * star (ηA a0 1) = -(ηB a0 0 * star (ηA a0 0)) := by linear_combination hBA_orth a0
        rw [hSign, hSubA 0, hSubA 1]
        simp only [X, Pp0, Pp1, Matrix.vecMulVec_apply, Pi.star_apply]; ring
      rw [hSplit] at hCon
      have hSub0 := (mul_eq_zero.mp hCon).resolve_left
        (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hηB, hηA])))
      have hPp := congrFun (congrFun hPp_diff a1) a2
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hPp ⊢
      rw [hPp] at hSub0; linear_combination hSub0
    -- Now check if `vAB a0` aligns with `uY t0` or `uY (1-t0)` (via `col_align_of_pairA_zero_partner` if ANY `W_{r' (1-a0) b, mB a0} ≠ 0`)!
    by_cases hHitR' : ∃ b : Qubit, ∃ hNM : ¬ IsMonomialCol g (r (1 - a0) b),
        ∃ r' k k' s z00 z10 z01 z11,
          r' ≠ r (1 - a0) b ∧ k ≠ k' ∧ (∀ a' b', r' ≠ r a' b') ∧
          ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
          (∀ x c m', g (c, m') (x, r (1 - a0) b) = uY s c * (if m' = k then z00 * star (uY t0 x) else if m' = k' then z10 * star (uY (1 - t0) x) else 0)) ∧
          (∀ x c m', g (c, m') (x, r') = uY (1 - s) c * (if m' = k then z01 * star (uY t0 x) else if m' = k' then z11 * star (uY (1 - t0) x) else 0)) ∧
          (∀ x c i', g (c, k) (x, i') ≠ 0 → i' = r (1 - a0) b ∨ i' = r') ∧
          (∀ x c i', g (c, k') (x, i') ≠ 0 → i' = r (1 - a0) b ∨ i' = r') ∧
          mediatorBlock W r' (mB a0) ≠ 0
    · obtain ⟨b, _hNM, r', k, k', s, z00, z10, z01, z11, hr', hkk', hr'_miss, hz00, hz10, hz01, hz11, hG0, hG', hR0, hR1, hNZr'⟩ := hHitR'
      obtain ⟨tB, φB, hφB, hvAB_eq⟩ := col_align_of_pairA_zero_partner data hW hAuto hg (hmBne a0).symm hr' hkk'
        hz00 hz10 hz01 hz11 hφ (hη a0 0) (hηB a0 0) hvB hvBp hvBorth (hvAB a0) (by simpa using hψ a0 0 a0 0)
        (hRow a0 0) (fun x y c d => by rw [hWm a0 0, hvA_eq c]) (hWB a0 0) hG0 hG' hR0 hR1 (hDisjB a0 b) (hSupp r' hr'_miss) hNZr'
      by_cases ht : tB = t0
      · -- `vAB a0 = φB • uY t0` (`c1 = 0`, `‖c0‖ = 1`): use `hOfFwdA`!
        rw [ht] at hvAB_eq
        have hc1_0 : c1 = 0 := by
          dsimp only [c1]; simp_rw [hvAp_eq, hvAB_eq]
          calc ∑ c, star (φp * uY (1 - t0) c) * (φB * uY t0 c)
              = (star φp * φB) * ∑ c, star (uY (1 - t0) c) * uY t0 c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul']; ring
            _ = 0 := by rw [huY_orth10, mul_zero]
        have hc0_ne : c0 ≠ 0 := fun h0 => by rw [h0, hc1_0] at hcNorm; norm_num at hcNorm
        have hEqA := hOfFwdA (fun b' hNMb' row hNotA0 ⟨c_g, x_g, hGnz⟩ => by
          obtain ⟨r'b, kb, k'b, sb, z00b, z10b, z01b, z11b, hr'b, hkbn, hr'b_miss, hz00b, hz10b, hz01b, hz11b, _, hG0b, hG'b, hR0b, hR1b⟩ :=
            hPairData (1 - a0) b' hNMb'
          have hrow_in : row = kb ∨ row = k'b := by
            by_contra hN; push_neg at hN; exact hGnz (by rw [hG0b x_g c_g row, if_neg hN.1, if_neg hN.2, mul_zero])
          rcases hrow_in with rfl | rfl
          · -- `row = kb`: `W'_{kb, mA 0} = 0` (since `mA 0` has `uY (1-t0)` and `W_{r'b, mA 0} = 0`)!
            obtain ⟨hKb, _⟩ := localLiftA_mul_row_pair g W hkbn hr'b hG0b hG'b hR0b hR1b
            have hBlkZ : mediatorBlock W' row (mA 0) = 0 := by
              ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mA 0) = 0; rw [hKb]
              have hZ1 : ∑ a', star (uY t0 a') * W ((a', d), r (1 - a0) b') ((x, y), mA 0) = 0 := by
                simp_rw [hWA0 (1 - a0) b', hvAp_eq]
                calc ∑ a', star (uY t0 a') * (ηA (1 - a0) b' * (φp * uY (1 - t0) a') * vBA 0 d * star (ψ (1 - a0) b' (x, y)))
                    = (∑ a', star (uY t0 a') * uY (1 - t0) a') * (ηA (1 - a0) b' * φp * vBA 0 d * star (ψ (1 - a0) b' (x, y))) := by
                        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
                  _ = 0 := by rw [huY_orth01, zero_mul]
              have hZ2 : ∑ a', star (uY t0 a') * W ((a', d), r'b) ((x, y), mA 0) = 0 :=
                Finset.sum_eq_zero fun a' _ => by
                  have hz : W ((a', d), r'b) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r'b hr'b_miss) (a', d)) (x, y)
                  rw [hz, mul_zero]
              rw [hZ1, hZ2]; simp
            rw [hBlkZ]; simp
          · -- `row = k'b`: apply `ab4_pairA_mA_omega_zero` with `t0 ↔ 1 - t0` to `qA := mB a0`!
            have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr'b hkbn.symm hφB hvBp (hηB a0 0)
              (by simpa using hψ a0 0 a0 0) (hRow a0 0)
              (fun x y c d => by rw [hWB a0 0, hvAB_eq c, show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide])
              (fun a c m' => by
                rw [hG0b a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                by_cases h1 : m' = row
                · subst h1; rw [if_neg hkbn.symm, if_pos rfl, if_pos rfl]
                · by_cases h2 : m' = kb
                  · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
              (fun a c m' => by
                rw [hG'b a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                by_cases h1 : m' = row
                · subst h1; rw [if_neg hkbn.symm, if_pos rfl, if_pos rfl]
                · by_cases h2 : m' = kb
                  · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
              hR1b hR0b (Or.inl (hDisjB a0 b'))
            -- Take conjTranspose of `ctx.ω.matrix * (W'_{row, mB a0})ᴴ = 0`!
            have hAdj : mediatorBlock W' row (mB a0) * ctx.ω.matrix = 0 := by
              have h := congrArg Matrix.conjTranspose hOm0
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ctx.ω.positive.1.eq, Matrix.conjTranspose_zero] at h
              exact h
            rw [hAdj, Matrix.zero_mul])
        rw [hc1_0, zero_smul, sub_zero] at hEqA
        ext i j; have h := congrFun (congrFun hEqA i) j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc0_ne)
      · -- `vAB a0 = φB • uY (1 - t0)` (`c0 = 0`, `‖c1‖ = 1`): use `hOfFwdM`!
        have ht' : tB = 1 - t0 := qubit_eq_one_sub_of_ne ht
        rw [ht'] at hvAB_eq
        have hc0_0 : c0 = 0 := by
          dsimp only [c0]; simp_rw [hvA_eq, hvAB_eq]
          calc ∑ c, star (φ * uY t0 c) * (φB * uY (1 - t0) c)
              = (star φ * φB) * ∑ c, star (uY t0 c) * uY (1 - t0) c := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul']; ring
            _ = 0 := by rw [huY_orth01, mul_zero]
        have hc1_ne : star c1 ≠ 0 := star_ne_zero.mpr (fun h0 => by rw [hc0_0, h0] at hcNorm; norm_num at hcNorm)
        have hEqM := hOfFwdM (fun b' hNMb' => by
          obtain ⟨r'b, kb, k'b, sb, z00b, z10b, z01b, z11b, hr'b, hkbn, _, hz00b, _, _, _, _, hG0b, hG'b, hR0b, hR1b⟩ :=
            hPairData (1 - a0) b' hNMb'
          have hkEq : kb = kOut (1 - a0) b' := by
            by_contra hne
            obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
            have hψne : ∃ p, ψ (1 - a0) b' p ≠ 0 := by by_contra h; push_neg at h; have := hψ (1 - a0) b' (1 - a0) b'; simp [h] at this
            obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
            have hz := hkOut_zero (1 - a0) b' kb hne 0 d x' y'
            have hT : ∀ a', g (0, kb) (a', r (1 - a0) b') * W ((a', d), r (1 - a0) b') ((x', y'), m) =
                (uY sb 0 * z00b * η (1 - a0) b' * φ * vB d * star (ψ (1 - a0) b' (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
              rw [hG0b a' 0 kb, if_pos rfl, hWm (1 - a0) b', hvA_eq a']; ring
            simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 sb)
              (norm_one_ne_zero hz00b)) (norm_one_ne_zero (hη (1 - a0) b'))) (norm_one_ne_zero hφ)) hd)
              (star_ne_zero.mpr hxy') hz
          subst hkEq
          have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr'b hkbn hφB hvBp (hηB a0 0)
            (by simpa using hψ a0 0 a0 0) (hRow a0 0)
            (fun x y c d => by rw [hWB a0 0, hvAB_eq c]) hG0b hG'b hR0b hR1b (Or.inl (hDisjB a0 b'))
          rw [Matrix.mul_assoc, hOm0, Matrix.mul_zero])
        rw [hc0_0, star_zero, zero_smul, zero_add] at hEqM
        ext i j; have h := congrFun (congrFun hEqM i) j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc1_ne)
    · -- `W_{r' (1-a0) b, mB a0} = 0` for every non-mono `b`! So BOTH `hOfFwdM` AND `hOfFwdA` hold!
      push_neg at hHitR'
      have hEqM := hOfFwdM (fun b' hNMb' => by
        obtain ⟨r'b, kb, k'b, sb, z00b, z10b, z01b, z11b, hr'b, hkbn, hr'b_miss, hz00b, hz10b, hz01b, hz11b, _, hG0b, hG'b, hR0b, hR1b⟩ :=
          hPairData (1 - a0) b' hNMb'
        have hZr' : mediatorBlock W r'b (mB a0) = 0 :=
          hHitR' b' hNMb' r'b kb k'b sb z00b z10b z01b z11b hr'b hkbn hr'b_miss hz00b hz10b hz01b hz11b hG0b hG'b hR0b hR1b
        have hkEq : kb = kOut (1 - a0) b' := by
          by_contra hne
          obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
          have hψne : ∃ p, ψ (1 - a0) b' p ≠ 0 := by by_contra h; push_neg at h; have := hψ (1 - a0) b' (1 - a0) b'; simp [h] at this
          obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
          have hz := hkOut_zero (1 - a0) b' kb hne 0 d x' y'
          have hT : ∀ a', g (0, kb) (a', r (1 - a0) b') * W ((a', d), r (1 - a0) b') ((x', y'), m) =
              (uY sb 0 * z00b * η (1 - a0) b' * φ * vB d * star (ψ (1 - a0) b' (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
            rw [hG0b a' 0 kb, if_pos rfl, hWm (1 - a0) b', hvA_eq a']; ring
          simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 sb)
            (norm_one_ne_zero hz00b)) (norm_one_ne_zero (hη (1 - a0) b'))) (norm_one_ne_zero hφ)) hd)
            (star_ne_zero.mpr hxy') hz
        subst hkEq
        obtain ⟨hKb, _⟩ := localLiftA_mul_row_pair g W hkbn hr'b hG0b hG'b hR0b hR1b
        have hBlkZ : mediatorBlock W' (kOut (1 - a0) b') (mB a0) = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut (1 - a0) b') ((x, y), mB a0) = 0; rw [hKb]
          have hZ1 : ∀ a', W ((a', d), r (1 - a0) b') ((x, y), mB a0) = 0 := fun a' =>
            congrFun (congrFun (hDisjB a0 b') (a', d)) (x, y)
          have hZ2 : ∀ a', W ((a', d), r'b) ((x, y), mB a0) = 0 := fun a' =>
            congrFun (congrFun hZr' (a', d)) (x, y)
          simp [hZ1, hZ2]
        rw [hBlkZ]; simp)
      have hEqA := hOfFwdA (fun b' hNMb' row _ ⟨c_g, x_g, hGnz⟩ => by
        obtain ⟨r'b, kb, k'b, sb, z00b, z10b, z01b, z11b, hr'b, hkbn, hr'b_miss, hz00b, hz10b, hz01b, hz11b, _, hG0b, hG'b, hR0b, hR1b⟩ :=
          hPairData (1 - a0) b' hNMb'
        have hZr' : mediatorBlock W r'b (mB a0) = 0 :=
          hHitR' b' hNMb' r'b kb k'b sb z00b z10b z01b z11b hr'b hkbn hr'b_miss hz00b hz10b hz01b hz11b hG0b hG'b hR0b hR1b
        have hrow_in : row = kb ∨ row = k'b := by
          by_contra hN; push_neg at hN; exact hGnz (by rw [hG0b x_g c_g row, if_neg hN.1, if_neg hN.2, mul_zero])
        obtain ⟨hKb, hK'b⟩ := localLiftA_mul_row_pair g W hkbn hr'b hG0b hG'b hR0b hR1b
        have hZ1 : ∀ d x y a', W ((a', d), r (1 - a0) b') ((x, y), mB a0) = 0 := fun d x y a' =>
          congrFun (congrFun (hDisjB a0 b') (a', d)) (x, y)
        have hZ2 : ∀ d x y a', W ((a', d), r'b) ((x, y), mB a0) = 0 := fun d x y a' =>
          congrFun (congrFun hZr' (a', d)) (x, y)
        have hBlkZ : mediatorBlock W' row (mB a0) = 0 := by
          rcases hrow_in with rfl | rfl
          · ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mB a0) = 0; rw [hKb]; simp [hZ1, hZ2]
          · ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mB a0) = 0; rw [hK'b]; simp [hZ1, hZ2]
        rw [hBlkZ]; simp)
      -- Combine `star c0 • (P0 - P1) + star c1 • (X0 - X1) = 0` and `c0 • (X0 - X1) - c1 • (P0 - P1) = 0`!
      ext i j
      have h1 := congrFun (congrFun hEqM i) j
      have h2 := congrFun (congrFun hEqA i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h1 h2
      have hComb : (c0 * star c0 + c1 * star c1) * (X a0 0 i j - X a0 1 i j) = 0 := by
        linear_combination c1 * h1 + star c0 * h2
      rw [hcNorm, one_mul] at hComb
      exact sub_eq_zero.mp hComb
  -- Now kill `|M| = 3` and `|M| = 2 (same a)` in Subcase A2 immediately from `hTwoMono_X_eq`!
  have hKill3_A2 : ∀ a0 b0 : Qubit,
      IsMonomialCol g (r a0 0) → IsMonomialCol g (r a0 1) →
      IsMonomialCol g (r (1 - a0) b0) → ¬ IsMonomialCol g (r (1 - a0) (1 - b0)) → False := by
    intro a0 b0 hM0 hM1 hMb hNMb
    have hXeq : X a0 0 = X a0 1 := hTwoMono_X_eq a0 hM0 hM1 (by
      rcases qubit_cases b0 with rfl | rfl
      · exact Or.inr hNMb
      · exact Or.inl hNMb)
    -- Plug `hXeq` and `hA_same` + `hηAorth` into `hFwd_mA0` ⇒ `X (1 - a0) b0 = 2 • X a0 0`!
    have h2Eq : X (1 - a0) b0 = (2 : ℂ) • X a0 0 := by
      have hAeq := hA_same a0
      have hAopp : η (1 - a0) b0 * star (ηA (1 - a0) b0) = -(η a0 0 * star (ηA a0 0)) := by
        have h1 : η (1 - a0) b0 * star (ηA (1 - a0) b0) = -(η a0 b0 * star (ηA a0 b0)) := by
          rcases qubit_cases a0 with rfl | rfl <;>
            · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide]
              linear_combination hηAorth b0
        rcases qubit_cases b0 with rfl | rfl
        · exact h1
        · rw [← hAeq] at h1; exact h1
      have hSum3 : (η a0 0 * star (ηA a0 0)) • (X a0 0 + X a0 1 - X (1 - a0) b0) = 0 := by
        ext i j
        have h := congrFun (congrFun hFwd_mA0 i) j
        rcases qubit_cases a0 with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
          · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hM0 hM1 hMb hNMb hAeq hAopp ⊢
            simp only [Fin.sum_univ_two, hM0, hM1, hMb, hNMb, ite_true, ite_false, Matrix.sum_apply, Matrix.add_apply,
              Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, add_zero, zero_add] at h ⊢
            rw [← hAeq, hAopp] at h; linear_combination h
      ext i j; have h := congrFun (congrFun hSum3 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
      have h0 := (mul_eq_zero.mp h).resolve_left (norm_one_ne_zero (by simp [hη, hηA]))
      rw [← hXeq] at h0; linear_combination -h0
    -- Compare squared Frobenius norms: `1 = 4`, contradiction!
    have hF1 := hX_frob (1 - a0) b0
    rw [h2Eq] at hF1
    have hF4 : ∑ i : Qubit, ∑ j : Qubit, ‖((2 : ℂ) • X a0 0) i j‖ ^ 2 = 4 := by
      have : ∑ i : Qubit, ∑ j : Qubit, ‖((2 : ℂ) • X a0 0) i j‖ ^ 2 =
          4 * ∑ i : Qubit, ∑ j : Qubit, ‖X a0 0 i j‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]; ring
      rw [this, hX_frob a0 0, mul_one]
    linarith
  have hKill2_sameA_A2 : ∀ a0 : Qubit,
      IsMonomialCol g (r a0 0) → IsMonomialCol g (r a0 1) →
      ¬ IsMonomialCol g (r (1 - a0) 0) → ¬ IsMonomialCol g (r (1 - a0) 1) → False := by
    intro a0 hM0 hM1 hNM0 hNM1
    have hXeq : X a0 0 = X a0 1 := hTwoMono_X_eq a0 hM0 hM1 (Or.inl hNM0)
    have hAeq := hA_same a0
    have h2X0 : (2 : ℂ) • ((η a0 0 * star (ηA a0 0)) • X a0 0) = 0 := by
      ext i j; have h := congrFun (congrFun hFwd_mA0 i) j
      rcases qubit_cases a0 with rfl | rfl <;>
        · simp only [show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hNM0 hNM1
          simp only [Fin.sum_univ_two, hM0, hM1, hNM0, hNM1, ite_true, ite_false, Matrix.sum_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, add_zero, zero_add] at h ⊢
          dsimp only [X] at hXeq
          rw [← hAeq, ← hXeq] at h; linear_combination h
    have hX0 : (η a0 0 * star (ηA a0 0)) • X a0 0 = 0 := by
      ext i j; have h := congrFun (congrFun h2X0 i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact outer_unit_smul_ne_zero (by simp [hη, hηA])
      (unit_mulVec_unit (hUmonoL a0 0) hvA) (unit_mulVec_unit (hUmonoL a0 0) hvAp) hX0
  -- Kill diagonal `M = {(0, b0), (1, 1 - b0)}` in Subcase A2 using `uY`-diagonal + `(1-s', s')` entry!
  have hKill2_diag_A2 : ∀ b0 : Qubit,
      IsMonomialCol g (r 0 b0) → IsMonomialCol g (r 1 (1 - b0)) →
      ¬ IsMonomialCol g (r 0 (1 - b0)) → ¬ IsMonomialCol g (r 1 b0) → False := by
    intro b0 hM0 hM1 hNM0 hNM1
    -- Focus on column `q := mB 0`, which is supported on `r 0 b0` (`MonoA`) and `r 0 (1 - b0)` (`PairA` with `s'`),
    -- and ZERO on `r 1 0` and `r 1 1`!
    obtain ⟨r'0, k0, k'0, s0, z00_0, z10_0, z01_0, z11_0, hr'0, hk0ne, hr'0_miss, hz00_0, hz10_0, hz01_0, hz11_0, _, hG0_0, hG'_0, hR0_0, hR1_0⟩ :=
      hPairData 0 (1 - b0) hNM0
    obtain ⟨r'1, k1, k'1, s1, z00_1, z10_1, z01_1, z11_1, hr'1, hk1ne, hr'1_miss, hz00_1, hz10_1, hz01_1, hz11_1, _, hG0_1, hG'_1, hR0_1, hR1_1⟩ :=
      hPairData 1 b0 hNM1
    have hk0_eq : k0 = kOut 0 (1 - b0) := by
      by_contra hne
      obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
      have hψne : ∃ p, ψ 0 (1 - b0) p ≠ 0 := by by_contra h; push_neg at h; have := hψ 0 (1 - b0) 0 (1 - b0); simp [h] at this
      obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
      have hz := hkOut_zero 0 (1 - b0) k0 hne 0 d x' y'
      have hT : ∀ a', g (0, k0) (a', r 0 (1 - b0)) * W ((a', d), r 0 (1 - b0)) ((x', y'), m) =
          (uY s0 0 * z00_0 * η 0 (1 - b0) * φ * vB d * star (ψ 0 (1 - b0) (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
        rw [hG0_0 a' 0 k0, if_pos rfl, hWm 0 (1 - b0), hvA_eq a']; ring
      simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s0)
        (norm_one_ne_zero hz00_0)) (norm_one_ne_zero (hη 0 (1 - b0)))) (norm_one_ne_zero hφ)) hd)
        (star_ne_zero.mpr hxy') hz
    have hk1_eq : k1 = kOut 1 b0 := by
      by_contra hne
      obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
      have hψne : ∃ p, ψ 1 b0 p ≠ 0 := by by_contra h; push_neg at h; have := hψ 1 b0 1 b0; simp [h] at this
      obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
      have hz := hkOut_zero 1 b0 k1 hne 0 d x' y'
      have hT : ∀ a', g (0, k1) (a', r 1 b0) * W ((a', d), r 1 b0) ((x', y'), m) =
          (uY s1 0 * z00_1 * η 1 b0 * φ * vB d * star (ψ 1 b0 (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
        rw [hG0_1 a' 0 k1, if_pos rfl, hWm 1 b0, hvA_eq a']; ring
      simp_rw [hT] at hz; rw [← Finset.mul_sum, huY_self t0, mul_one] at hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s1)
        (norm_one_ne_zero hz00_1)) (norm_one_ne_zero (hη 1 b0))) (norm_one_ne_zero hφ)) hd)
        (star_ne_zero.mpr hxy') hz
    -- First check `uY`-diagonal of `fwd_{W'}(m, mB 0) = 0` at `u = 1 - s0`!
    let u0 : ℂ := ∑ c, star (uY (1 - s0) c) * (Umono 0 b0).mulVec vA c
    let v0 : ℂ := ∑ c, star (uY (1 - s0) c) * (Umono 0 b0).mulVec vAperp c
    let w0 : ℂ := ∑ c, star (uY (1 - s0) c) * (Umono 0 b0).mulVec (vAB 0) c
    have hu0v0_sum : u0 * star u0 + v0 * star v0 = 1 := by
      -- Row `1 - s0` of `UY_s0ᴴ * Umono 0 b0` is a unit vector in the `{vA, vAperp}` basis!
      have h1 : ∀ x : Qubit, star (uY (1 - s0) x) = (∑ c, star (uY (1 - s0) c) * (Umono 0 b0).mulVec vA c) * star ((Umono 0 b0).mulVec vA x) +
          (∑ c, star (uY (1 - s0) c) * (Umono 0 b0).mulVec vAperp c) * star ((Umono 0 b0).mulVec vAperp x) := by
        intro x
        let M : CMatrix Qubit Qubit := Matrix.of fun i j => if j = 0 then (Umono 0 b0).mulVec vA i else (Umono 0 b0).mulVec vAperp i
        have hML : Mᴴ * M = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, M]
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
          · simpa using unit_mulVec_unit (hUmonoL 0 b0) hvA
          · simpa using unit_mulVec_orth (hUmonoL 0 b0) hvAorth
          · have h := congrArg star (unit_mulVec_orth (hUmonoL 0 b0) hvAorth)
            simp only [star_sum, star_mul', star_star, star_zero] at h; simpa [mul_comm] using h
          · simpa using unit_mulVec_unit (hUmonoL 0 b0) hvAp
        have hMR := mul_eq_one_comm.mp hML
        have hId : ∀ c, (Umono 0 b0).mulVec vA c * star ((Umono 0 b0).mulVec vA x) +
            (Umono 0 b0).mulVec vAperp c * star ((Umono 0 b0).mulVec vAperp x) = if c = x then 1 else 0 := by
          intro c; have h := congrFun (congrFun hMR c) x
          simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two] using h
        calc star (uY (1 - s0) x) = ∑ c : Qubit, star (uY (1 - s0) c) * (if c = x then 1 else 0) := by simp
          _ = ∑ c : Qubit, star (uY (1 - s0) c) * ((Umono 0 b0).mulVec vA c * star ((Umono 0 b0).mulVec vA x) +
                (Umono 0 b0).mulVec vAperp c * star ((Umono 0 b0).mulVec vAperp x)) :=
              Finset.sum_congr rfl fun c _ => by rw [hId c]
          _ = _ := by simp only [Fin.sum_univ_two]; ring
      have hNorm := huY_self (1 - s0)
      calc u0 * star u0 + v0 * star v0
          = ∑ x : Qubit, (u0 * star ((Umono 0 b0).mulVec vA x) + v0 * star ((Umono 0 b0).mulVec vAperp x)) * uY (1 - s0) x := by
              dsimp only [u0, v0]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        _ = ∑ x : Qubit, star (uY (1 - s0) x) * uY (1 - s0) x :=
            Finset.sum_congr rfl fun x _ => by rw [← h1 x]
        _ = 1 := hNorm
    -- Eq 1 (`uY`-diag of `fwd_{W'}(m, mB 0) = 0` at `1 - s0`): `u0 * star w0 = 0`!
    have hEq1 : u0 * star w0 = 0 := by
      have h0 := hFwdSum4 (mB 0) (hmBne 0)
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (∑ a : Qubit, ∑ b : Qubit,
              mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
              (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 = 0 := by rw [h0]; simp
      have hSwap :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (∑ a : Qubit, ∑ b : Qubit,
                mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
                (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 =
          ∑ a : Qubit, ∑ b : Qubit,
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 := by
        simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSwap] at hCon
      -- Row `(0, 1 - b0)` (`k0`): `ab4_disj_pairA_fwd_uY_diag` at `u = 1 - s0 ≠ s0` gives 0!
      have hT_01 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (mediatorBlock W' (kOut 0 (1 - b0)) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 (1 - b0)) (mB 0))ᴴ)
              (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 = 0 := by
        rw [← hk0_eq, ab4_disj_pairA_fwd_uY_diag hr'0 hk0ne hz00_0 hvB hvBp (hP 0 (1 - b0))
          (fun x y c d => by rw [hWm 0 (1 - b0), hvA_eq c]) (hSupp r'0 hr'0_miss) (hWB 0 (1 - b0)) hG0_0 hG'_0 hR0_0 hR1_0 (1 - s0)]
        rw [if_neg (by rcases qubit_cases s0 with rfl | rfl <;> decide)]
      -- Row `(1, b0)` (`k1`): `W_{r 1 b0, mB 0} = 0` → `ab4_disj_pairA_fwd_uY_diag_zero` gives 0!
      have hT_10 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (mediatorBlock W' (kOut 1 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 1 b0) (mB 0))ᴴ)
              (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 = 0 := by
        rw [← hk1_eq]; dsimp only [W']
        simp_rw [ab4_disj_pairA_fwd_uY_diag_zero hr'1 hk1ne (hSupp r'1 hr'1_miss) (hDisjB 0 b0) hG0_1 hG'_1 hR0_1 hR1_1 (1 - s0)]
        simp
      -- Row `(1, 1 - b0)` (`MonoA`): `W_{r 1 (1-b0), mB 0} = 0` → 0!
      have hT_11 : mediatorBlock W' (kOut 1 (1 - b0)) (mB 0) = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut 1 (1 - b0)) ((x, y), mB 0) = 0
        rw [localLiftA_mul_apply, Finset.sum_eq_single (r 1 (1 - b0))]
        · apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r 1 (1 - b0)) ((x, y), mB 0) = 0 := congrFun (congrFun (hDisjB 0 (1 - b0)) (a', d)) (x, y)
          rw [hz, mul_zero]
        · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
          rw [isMonomialCol_row_zero hgUnitR (hUmonoR 1 (1 - b0)) (hUmonoG 1 (1 - b0) hM1) a' c r0 hr0, zero_mul]
        · intro h0'; exact (h0' (Finset.mem_univ _)).elim
      -- Row `(0, b0)` (`MonoA`): gives `(1/4) * η 0 b0 * star (ηB 0 b0) * u0 * star w0`!
      have hT_00 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
              (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 =
          (4 : ℂ)⁻¹ * (η 0 b0 * star (ηB 0 b0)) * (u0 * star w0) := by
        have hSw :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 =
            ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) * uY (1 - s0) c2 *
              (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * vBperp d2) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hSw]; dsimp only [W']
        simp_rw [ab4_disj_mono_fwd_term hgUnitR (hUmonoR 0 b0) (hUmonoG 0 b0 hM0) hvB hvBp (hP 0 b0) (hWm 0 b0) (hWB 0 b0)]
        dsimp only [u0, w0]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have hRed : (4 : ℂ)⁻¹ * (η 0 b0 * star (ηB 0 b0)) * (u0 * star w0) = 0 := by
        rcases qubit_cases b0 with rfl | rfl <;>
          · simp only [Fin.sum_univ_two, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hT_01 hT_10 hT_11 hT_00 hCon
            rw [hT_01, hT_10, hT_00, hT_11] at hCon
            simp only [Matrix.zero_apply, Matrix.conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add] at hCon
            exact hCon
      exact (mul_eq_zero.mp hRed).resolve_left (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hη, hηB])))
    -- Eq 2 (`uY`-diag of `fwd_{W'}(mA 0, mB 0) = 0` at `1 - s0`): `v0 * star w0 = 0`!
    have hEq2 : v0 * star w0 = 0 := by
      have hAnn := (ctx.hAnn W' hW'mem (matUnit (mA 0) (mB 0)) (data.hB1 (mA 0) (mB 0) (hmBneA 0 0).symm)).1
      rw [partialTraceRight_mul_matUnit] at hAnn
      let S4' : Finset Bus := {kOut 0 b0, kOut 1 (1 - b0), k'0, k'1}
      have hneB : b0 ≠ 1 - b0 := by rcases qubit_cases b0 with rfl | rfl <;> decide
      have hk'0_ne_00 : k'0 ≠ kOut 0 b0 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz 0 b0
        have h2 : g (0, k'0) (0, r 0 (1 - b0)) ≠ 0 := by
          rw [hG0_0 0 0 k'0, if_neg hk0ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hz10_0) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared 0 b0 0 (1 - b0) (fun h => hneB (Prod.mk.inj h).2)
          k'0 c 0 x 0 hcx h2
      have hk'0_ne_11 : k'0 ≠ kOut 1 (1 - b0) := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz 1 (1 - b0)
        have h2 : g (0, k'0) (0, r 0 (1 - b0)) ≠ 0 := by
          rw [hG0_0 0 0 k'0, if_neg hk0ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hz10_0) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared 1 (1 - b0) 0 (1 - b0) (fun h => absurd (Prod.mk.inj h).1 (by decide)) k'0 c 0 x 0 hcx h2
      have hk'1_ne_00 : k'1 ≠ kOut 0 b0 := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz 0 b0
        have h2 : g (0, k'1) (0, r 1 b0) ≠ 0 := by
          rw [hG0_1 0 0 k'1, if_neg hk1ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hz10_1) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared 0 b0 1 b0 (fun h => absurd (Prod.mk.inj h).1 (by decide)) k'1 c 0 x 0 hcx h2
      have hk'1_ne_11 : k'1 ≠ kOut 1 (1 - b0) := fun hEq => by
        obtain ⟨c, x, hcx⟩ := hkOut_nz 1 (1 - b0)
        have h2 : g (0, k'1) (0, r 1 b0) ≠ 0 := by
          rw [hG0_1 0 0 k'1, if_neg hk1ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hz10_1) (star_ne_zero.mpr (huYne0 (1 - t0))))
        rw [← hEq] at hcx
        exact hNoShared 1 (1 - b0) 1 b0 (fun h => hneB.symm (Prod.mk.inj h).2)
          k'1 c 0 x 0 hcx h2
      have hk'0_ne_k'1 : k'0 ≠ k'1 := fun hEq => by
        have h1 : g (0, k'0) (0, r 0 (1 - b0)) ≠ 0 := by
          rw [hG0_0 0 0 k'0, if_neg hk0ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hz10_0) (star_ne_zero.mpr (huYne0 (1 - t0))))
        have h2 : g (0, k'0) (0, r 1 b0) ≠ 0 := by
          rw [hEq, hG0_1 0 0 k'1, if_neg hk1ne.symm, if_pos rfl]
          exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hz10_1) (star_ne_zero.mpr (huYne0 (1 - t0))))
        exact hNoShared 0 (1 - b0) 1 b0 (fun h => absurd (Prod.mk.inj h).1 (by decide)) k'0 0 0 0 0 h1 h2
      have hk00_ne_11 : kOut 0 b0 ≠ kOut 1 (1 - b0) := fun h => absurd (hkOut_inj _ _ _ _ h).1 (by decide)
      have hSuppA' : ∀ row : Bus, row ∉ S4' → mediatorBlock W' row (mA 0) = 0 := by
        intro row hNot
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mA 0) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
        by_cases hIn : ∃ a' b', r0 = r a' b'
        · obtain ⟨a', b', rfl⟩ := hIn
          have hMem : (a', b') = (0, b0) ∨ (a', b') = (1, 1 - b0) ∨ (a', b') = (0, 1 - b0) ∨ (a', b') = (1, b0) := by
            rcases qubit_cases a' with rfl | rfl <;> rcases qubit_cases b' with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;> decide
          rcases hMem with hP | hP | hP | hP
          · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
            apply Finset.sum_eq_zero; intro a'' _
            rw [hUmonoG 0 b0 hM0 a'' c row, if_neg (fun h => hNot (by simp [S4', h])), zero_mul]
          · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
            apply Finset.sum_eq_zero; intro a'' _
            rw [hUmonoG 1 (1 - b0) hM1 a'' c row, if_neg (fun h => hNot (by simp [S4', h])), zero_mul]
          · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
            have hne : row ≠ k'0 := fun h => hNot (by simp [S4', h])
            by_cases hk : row = k0
            · subst hk
              have hT : ∀ a'', g (c, row) (a'', r 0 (1 - b0)) * W ((a'', d), r 0 (1 - b0)) ((x, y), mA 0) =
                  (uY s0 c * z00_0 * ηA 0 (1 - b0) * φp * vBA 0 d * star (ψ 0 (1 - b0) (x, y))) * (star (uY t0 a'') * uY (1 - t0) a'') := fun a'' => by
                rw [hG0_0 a'' c row, if_pos rfl, hWA0 0 (1 - b0), hvAp_eq a'']; ring
              simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
            · apply Finset.sum_eq_zero; intro a'' _; rw [hG0_0 a'' c row, if_neg hk, if_neg hne, mul_zero, zero_mul]
          · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
            have hne : row ≠ k'1 := fun h => hNot (by simp [S4', h])
            by_cases hk : row = k1
            · subst hk
              have hT : ∀ a'', g (c, row) (a'', r 1 b0) * W ((a'', d), r 1 b0) ((x, y), mA 0) =
                  (uY s1 c * z00_1 * ηA 1 b0 * φp * vBA 0 d * star (ψ 1 b0 (x, y))) * (star (uY t0 a'') * uY (1 - t0) a'') := fun a'' => by
                rw [hG0_1 a'' c row, if_pos rfl, hWA0 1 b0, hvAp_eq a'']; ring
              simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
            · apply Finset.sum_eq_zero; intro a'' _; rw [hG0_1 a'' c row, if_neg hk, if_neg hne, mul_zero, zero_mul]
        · push_neg at hIn; apply Finset.sum_eq_zero; intro a'' _
          have hz : W ((a'', d), r0) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r0 hIn) (a'', d)) (x, y)
          rw [hz, mul_zero]
      have hSub : ∑ row : Bus, mediatorBlock W' row (mA 0) * ctx.ω.matrix * (mediatorBlock W' row (mB 0))ᴴ =
          ∑ row ∈ S4', mediatorBlock W' row (mA 0) * ctx.ω.matrix * (mediatorBlock W' row (mB 0))ᴴ := by
        symm; refine Finset.sum_subset (Finset.subset_univ S4') fun row _ hNot => by
          rw [hSuppA' row hNot, Matrix.zero_mul, Matrix.zero_mul]
      rw [hSub] at hAnn
      simp only [S4', Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hk00_ne_11,
        hk'0_ne_00.symm, hk'1_ne_00.symm, hk'0_ne_11.symm, hk'1_ne_11.symm, hk'0_ne_k'1,
        or_self, not_false_eq_true, Finset.sum_singleton] at hAnn
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ +
             (mediatorBlock W' (kOut 1 (1 - b0)) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 1 (1 - b0)) (mB 0))ᴴ +
              (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ +
               mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ)))
              (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 = 0 := by rw [hAnn]; simp
      -- Note `kOut 1 (1 - b0)` has `W'_{..., mB 0} = 0`, `k'0` has `uY`-diag at `1 - s0` = 0, `k'1` has `W_{r 1 b0, mB 0} = 0` so `uY`-diag = 0!
      have hT_11 : mediatorBlock W' (kOut 1 (1 - b0)) (mB 0) = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut 1 (1 - b0)) ((x, y), mB 0) = 0
        rw [localLiftA_mul_apply, Finset.sum_eq_single (r 1 (1 - b0))]
        · apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r 1 (1 - b0)) ((x, y), mB 0) = 0 := congrFun (congrFun (hDisjB 0 (1 - b0)) (a', d)) (x, y)
          rw [hz, mul_zero]
        · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
          rw [isMonomialCol_row_zero hgUnitR (hUmonoR 1 (1 - b0)) (hUmonoG 1 (1 - b0) hM1) a' c r0 hr0, zero_mul]
        · intro h0'; exact (h0' (Finset.mem_univ _)).elim
      have hG0_0' : ∀ a c m', g (c, m') (a, r 0 (1 - b0)) =
          uY s0 c * (if m' = k'0 then z10_0 * star (uY (1 - t0) a) else if m' = k0 then z00_0 * star (uY (1 - (1 - t0)) a) else 0) := by
        intro a c m'; rw [hG0_0 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
        by_cases h1 : m' = k'0
        · subst h1; rw [if_neg hk0ne.symm, if_pos rfl, if_pos rfl]
        · by_cases h2 : m' = k0
          · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      have hG'_0' : ∀ a c m', g (c, m') (a, r'0) =
          uY (1 - s0) c * (if m' = k'0 then z11_0 * star (uY (1 - t0) a) else if m' = k0 then z01_0 * star (uY (1 - (1 - t0)) a) else 0) := by
        intro a c m'; rw [hG'_0 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
        by_cases h1 : m' = k'0
        · subst h1; rw [if_neg hk0ne.symm, if_pos rfl, if_pos rfl]
        · by_cases h2 : m' = k0
          · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      have hG0_1' : ∀ a c m', g (c, m') (a, r 1 b0) =
          uY s1 c * (if m' = k'1 then z10_1 * star (uY (1 - t0) a) else if m' = k1 then z00_1 * star (uY (1 - (1 - t0)) a) else 0) := by
        intro a c m'; rw [hG0_1 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
        by_cases h1 : m' = k'1
        · subst h1; rw [if_neg hk1ne.symm, if_pos rfl, if_pos rfl]
        · by_cases h2 : m' = k1
          · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      have hG'_1' : ∀ a c m', g (c, m') (a, r'1) =
          uY (1 - s1) c * (if m' = k'1 then z11_1 * star (uY (1 - t0) a) else if m' = k1 then z01_1 * star (uY (1 - (1 - t0)) a) else 0) := by
        intro a c m'; rw [hG'_1 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
        by_cases h1 : m' = k'1
        · subst h1; rw [if_neg hk1ne.symm, if_pos rfl, if_pos rfl]
        · by_cases h2 : m' = k1
          · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      have hTk'0 : ∀ d1 d2, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
          (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ) (c1, d1) (c2, d2) * uY (1 - s0) c2 = 0 := fun d1 d2 => by
        rw [pairA_col_uY_diag_r'_zero hr'0 hk0ne.symm hG0_0' hG'_0' hR1_0 hR0_0 (hSuppA0 r'0 hr'0_miss) (1 - s0) d1 d2]
        rw [if_neg (by rcases qubit_cases s0 with rfl | rfl <;> decide), Complex.ofReal_zero, zero_mul]
      have hTk'1 : ∀ d1 d2, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
          (mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ) (c1, d1) (c2, d2) * uY (1 - s0) c2 = 0 := fun d1 d2 =>
        ab4_disj_pairA_fwd_uY_diag_zero hr'1 hk1ne.symm (hSuppA0 r'1 hr'1_miss) (hDisjB 0 b0) hG0_1' hG'_1' hR1_1 hR0_1 (1 - s0) d1 d2
      have hSplit4 :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ +
               (mediatorBlock W' (kOut 1 (1 - b0)) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 1 (1 - b0)) (mB 0))ᴴ +
                (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ +
                 mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ)))
                (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 =
          (4 : ℂ)⁻¹ * (ηA 0 b0 * star (ηB 0 b0)) * (v0 * star w0) := by
        rw [hT_11, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add]
        have h1 : ∀ d1 d2,
            ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ +
               (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ +
                mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ))
                (c1, d1) (c2, d2) * uY (1 - s0) c2 =
            ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                (c1, d1) (c2, d2) * uY (1 - s0) c2 := by
          intro d1 d2
          have hS :
              ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ +
                 (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ +
                  mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ))
                  (c1, d1) (c2, d2) * uY (1 - s0) c2 =
              (∑ c1, ∑ c2, star (uY (1 - s0) c1) * (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ) (c1, d1) (c2, d2) * uY (1 - s0) c2) +
              (∑ c1, ∑ c2, star (uY (1 - s0) c1) * (mediatorBlock W' k'0 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'0 (mB 0))ᴴ) (c1, d1) (c2, d2) * uY (1 - s0) c2) +
              (∑ c1, ∑ c2, star (uY (1 - s0) c1) * (mediatorBlock W' k'1 (mA 0) * ctx.ω.matrix * (mediatorBlock W' k'1 (mB 0))ᴴ) (c1, d1) (c2, d2) * uY (1 - s0) c2) := by
            simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
          rw [hS, hTk'0 d1 d2, hTk'1 d1 d2, add_zero, add_zero]
        simp_rw [h1]
        have hSw :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * uY (1 - s0) c2) * vBperp d2 =
            ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) * uY (1 - s0) c2 *
              (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBA 0 d1) *
                (mediatorBlock W' (kOut 0 b0) (mA 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * vBperp d2) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hSw]; dsimp only [W']
        simp_rw [ab4_disj_mono_fwd_term hgUnitR (hUmonoR 0 b0) (hUmonoG 0 b0 hM0) (hvBA 0) hvBp (hP 0 b0) (hWA0 0 b0) (hWB 0 b0)]
        dsimp only [v0, w0]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hSplit4] at hCon
      exact (mul_eq_zero.mp hCon).resolve_left (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hηA, hηB])))
    -- Since `u0 * star u0 + v0 * star v0 = 1`, we CANNOT have `u0 = 0 ∧ v0 = 0`!
    -- Therefore **`w0 = 0`** ALWAYS (`star w0 = 0`)!!
    have hw0_zero : w0 = 0 := by
      have hMul : (u0 * star u0 + v0 * star v0) * star w0 = 0 := by
        calc (u0 * star u0 + v0 * star v0) * star w0
            = star u0 * (u0 * star w0) + star v0 * (v0 * star w0) := by ring
          _ = 0 := by rw [hEq1, hEq2]; ring
      rw [hu0v0_sum, one_mul] at hMul
      exact star_eq_zero.mp hMul
    -- Since `(Umono 0 b0) *ᵥ (vAB 0)` is a unit vector orthogonal to `uY (1 - s0)`, its `uY s0` coord `w_s` has `‖w_s‖ = 1`!
    let w_s : ℂ := ∑ c, star (uY s0 c) * (Umono 0 b0).mulVec (vAB 0) c
    have hw_s_ne : w_s ≠ 0 := by
      intro h0
      have hN : w_s * star w_s + w0 * star w0 = 1 := by
        -- `uY s0, uY (1 - s0)` is an ONB, and `(Umono 0 b0) *ᵥ (vAB 0)` is a unit vector!
        have hv := unit_mulVec_unit (hUmonoL 0 b0) (hvAB 0)
        let UY : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY s0 c else uY (1 - s0) c
        have hUYL : UYᴴ * UY = 1 := by
          ext i j; simp only [UY, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
          · simpa using huY_self s0
          · have hs : s0 ≠ 1 - s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
            simpa [hs] using uY_orth s0 (1 - s0)
          · have hs : 1 - s0 ≠ s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
            simpa [hs] using uY_orth (1 - s0) s0
          · simpa using huY_self (1 - s0)
        have hUYR := mul_eq_one_comm.mp hUYL
        have hId : ∀ c1 c2, uY s0 c1 * star (uY s0 c2) + uY (1 - s0) c1 * star (uY (1 - s0) c2) = if c1 = c2 then 1 else 0 := by
          intro c1 c2; have h := congrFun (congrFun hUYR c1) c2
          simpa [UY, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two] using h
        have hEq : w_s * star w_s + w0 * star w0 = ∑ c1, ∑ c2,
            (uY s0 c2 * star (uY s0 c1) + uY (1 - s0) c2 * star (uY (1 - s0) c1)) *
            (Umono 0 b0).mulVec (vAB 0) c1 * star ((Umono 0 b0).mulVec (vAB 0) c2) := by
          dsimp only [w_s, w0]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [hEq]; simp_rw [hId]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        calc ∑ c1, (Umono 0 b0).mulVec (vAB 0) c1 * star ((Umono 0 b0).mulVec (vAB 0) c1)
            = ∑ c1, star ((Umono 0 b0).mulVec (vAB 0) c1) * (Umono 0 b0).mulVec (vAB 0) c1 :=
              Finset.sum_congr rfl fun c1 _ => mul_comm _ _
          _ = 1 := hv
      rw [h0, hw0_zero] at hN; norm_num at hN
    -- Now split on `u0 = 0` vs `v0 = 0` vs `u0 ≠ 0 ∧ v0 ≠ 0`!
    -- WAIT A SECOND!! Notice `w0 = c0 * u0 + c1 * v0 = 0`!
    obtain ⟨hvAB_dec, hcNorm⟩ := hDecompB 0
    set c0 : ℂ := ∑ c, star (vA c) * vAB 0 c
    set c1 : ℂ := ∑ c, star (vAperp c) * vAB 0 c
    have hw0_lin : c0 * u0 + c1 * v0 = 0 := by
      rw [← hw0_zero]; dsimp only [w0, u0, v0]
      have hSubA : ∀ c, (Umono 0 b0).mulVec (vAB 0) c = c0 * (Umono 0 b0).mulVec vA c + c1 * (Umono 0 b0).mulVec vAperp c := fun c => by
        simp only [Matrix.mulVec, dotProduct, hvAB_dec, Fin.sum_univ_two]; ring
      simp_rw [hSubA]; simp only [Fin.sum_univ_two]; ring
    by_cases hu0z : u0 = 0
    · -- `u0 = 0`: `|v0| = 1`, so `c1 = 0`, so `vAB 0 = c0 • vA = (c0 * φ) • uY t0`!
      have hv0ne : v0 ≠ 0 := fun h => by rw [hu0z, h] at hu0v0_sum; norm_num at hu0v0_sum
      have hc1z : c1 = 0 := by rw [hu0z, mul_zero, zero_add] at hw0_lin; exact (mul_eq_zero.mp hw0_lin).resolve_right hv0ne
      have hc0_norm : ‖c0‖ = 1 := by
        rw [hc1z, zero_mul, add_zero] at hcNorm
        have hsq := congrArg Complex.re hcNorm
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hsq
        nlinarith [norm_nonneg c0]
      have hvAB_eq : ∀ c, vAB 0 c = (c0 * φ) * uY t0 c := fun c => by
        rw [hvAB_dec c, hc1z, zero_mul, add_zero, hvA_eq c]; ring
      -- Now `fwd_{W'}(mB 0, mA 0) = 0` has ONLY `kOut 0 b0` nonzero (`k'0` and `k'1` vanish by `ab4_pairA_mA_omega_zero` with `t0 ↔ 1-t0`)!
      have hAnn := (ctx.hAnn W' hW'mem (matUnit (mB 0) (mA 0)) (data.hB1 (mB 0) (mA 0) (hmBneA 0 0))).1
      rw [partialTraceRight_mul_matUnit] at hAnn
      have hφB0 : ‖c0 * φ‖ = 1 := by rw [norm_mul, hc0_norm, hφ, mul_one]
      have hOnly : ∑ row : Bus, mediatorBlock W' row (mB 0) * ctx.ω.matrix * (mediatorBlock W' row (mA 0))ᴴ =
          mediatorBlock W' (kOut 0 b0) (mB 0) * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mA 0))ᴴ := by
        rw [Finset.sum_eq_single (kOut 0 b0)]
        · intro row _ hne
          by_cases hHit0 : row = k'0
          · subst hHit0
            have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr'0 hk0ne.symm hφB0 hvBp (hηB 0 0)
              (by simpa using hψ 0 0 0 0) (hRow 0 0)
              (fun x y c d => by rw [hWB 0 0, hvAB_eq c, show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide])
              (fun a c m' => by
                rw [hG0_0 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                by_cases h1 : m' = row
                · subst h1; rw [if_neg hk0ne.symm, if_pos rfl, if_pos rfl]
                · by_cases h2 : m' = k0
                  · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
              (fun a c m' => by
                rw [hG'_0 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                by_cases h1 : m' = row
                · subst h1; rw [if_neg hk0ne.symm, if_pos rfl, if_pos rfl]
                · by_cases h2 : m' = k0
                  · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                  · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
              hR1_0 hR0_0 (Or.inr ⟨ηB 0 (1 - b0), vBperp, ψ 0 (1 - b0), fun x y c d => by
                rw [hWB 0 (1 - b0), hvAB_eq c, show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]⟩)
            have hAdj : mediatorBlock W' row (mB 0) * ctx.ω.matrix = 0 := by
              have h := congrArg Matrix.conjTranspose hOm0
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ctx.ω.positive.1.eq, Matrix.conjTranspose_zero] at h
              exact h
            rw [hAdj, Matrix.zero_mul]
          · by_cases hHit1 : row = k'1
            · subst hHit1
              have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr'1 hk1ne.symm hφB0 hvBp (hηB 0 0)
                (by simpa using hψ 0 0 0 0) (hRow 0 0)
                (fun x y c d => by rw [hWB 0 0, hvAB_eq c, show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide])
                (fun a c m' => by
                  rw [hG0_1 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                  by_cases h1 : m' = row
                  · subst h1; rw [if_neg hk1ne.symm, if_pos rfl, if_pos rfl]
                  · by_cases h2 : m' = k1
                    · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
                (fun a c m' => by
                  rw [hG'_1 a c m', show 1 - (1 - t0) = t0 by rcases qubit_cases t0 with rfl | rfl <;> decide]
                  by_cases h1 : m' = row
                  · subst h1; rw [if_neg hk1ne.symm, if_pos rfl, if_pos rfl]
                  · by_cases h2 : m' = k1
                    · subst h2; rw [if_pos rfl, if_neg h1, if_pos rfl]
                    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2])
                hR1_1 hR0_1 (Or.inl (hDisjB 0 b0))
              have hAdj : mediatorBlock W' row (mB 0) * ctx.ω.matrix = 0 := by
                have h := congrArg Matrix.conjTranspose hOm0
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ctx.ω.positive.1.eq, Matrix.conjTranspose_zero] at h
                exact h
              rw [hAdj, Matrix.zero_mul]
            · by_cases hHit11 : row = kOut 1 (1 - b0)
              · subst hHit11
                have hBlkZ : mediatorBlock W' (kOut 1 (1 - b0)) (mB 0) = 0 := by
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut 1 (1 - b0)) ((x, y), mB 0) = 0
                  rw [localLiftA_mul_apply, Finset.sum_eq_single (r 1 (1 - b0))]
                  · apply Finset.sum_eq_zero; intro a' _
                    have hz : W ((a', d), r 1 (1 - b0)) ((x, y), mB 0) = 0 := congrFun (congrFun (hDisjB 0 (1 - b0)) (a', d)) (x, y)
                    rw [hz, mul_zero]
                  · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                    rw [isMonomialCol_row_zero hgUnitR (hUmonoR 1 (1 - b0)) (hUmonoG 1 (1 - b0) hM1) a' c r0 hr0, zero_mul]
                  · intro h0'; exact (h0' (Finset.mem_univ _)).elim
                rw [hBlkZ, Matrix.zero_mul, Matrix.zero_mul]
              · have hBlkZ : mediatorBlock W' row (mA 0) = 0 := by
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), mA 0) = 0
                  rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
                  by_cases hIn : ∃ a' b', r0 = r a' b'
                  · obtain ⟨a', b', rfl⟩ := hIn
                    have hMem : (a', b') = (0, b0) ∨ (a', b') = (1, 1 - b0) ∨ (a', b') = (0, 1 - b0) ∨ (a', b') = (1, b0) := by
                      rcases qubit_cases a' with rfl | rfl <;> rcases qubit_cases b' with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;> decide
                    rcases hMem with hP | hP | hP | hP
                    · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
                      apply Finset.sum_eq_zero; intro a'' _; rw [hUmonoG 0 b0 hM0 a'' c row, if_neg hne, zero_mul]
                    · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
                      apply Finset.sum_eq_zero; intro a'' _; rw [hUmonoG 1 (1 - b0) hM1 a'' c row, if_neg hHit11, zero_mul]
                    · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
                      by_cases hk : row = k0
                      · subst hk
                        have hT : ∀ a'', g (c, row) (a'', r 0 (1 - b0)) * W ((a'', d), r 0 (1 - b0)) ((x, y), mA 0) =
                            (uY s0 c * z00_0 * ηA 0 (1 - b0) * φp * vBA 0 d * star (ψ 0 (1 - b0) (x, y))) * (star (uY t0 a'') * uY (1 - t0) a'') := fun a'' => by
                          rw [hG0_0 a'' c row, if_pos rfl, hWA0 0 (1 - b0), hvAp_eq a'']; ring
                        simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
                      · apply Finset.sum_eq_zero; intro a'' _; rw [hG0_0 a'' c row, if_neg hk, if_neg hHit0, mul_zero, zero_mul]
                    · obtain ⟨ha', hb'⟩ := Prod.mk.inj hP; rw [ha', hb']
                      by_cases hk : row = k1
                      · subst hk
                        have hT : ∀ a'', g (c, row) (a'', r 1 b0) * W ((a'', d), r 1 b0) ((x, y), mA 0) =
                            (uY s1 c * z00_1 * ηA 1 b0 * φp * vBA 0 d * star (ψ 1 b0 (x, y))) * (star (uY t0 a'') * uY (1 - t0) a'') := fun a'' => by
                          rw [hG0_1 a'' c row, if_pos rfl, hWA0 1 b0, hvAp_eq a'']; ring
                        simp_rw [hT]; rw [← Finset.mul_sum, huY_orth01, mul_zero]
                      · apply Finset.sum_eq_zero; intro a'' _; rw [hG0_1 a'' c row, if_neg hk, if_neg hHit1, mul_zero, zero_mul]
                  · push_neg at hIn; apply Finset.sum_eq_zero; intro a'' _
                    have hz : W ((a'', d), r0) ((x, y), mA 0) = 0 := congrFun (congrFun (hSuppA0 r0 hIn) (a'', d)) (x, y)
                    rw [hz, mul_zero]
                rw [hBlkZ, Matrix.conjTranspose_zero, Matrix.mul_zero]
        · intro h0'; exact (h0' (Finset.mem_univ _)).elim
      rw [hOnly] at hAnn
      have hZeroM : (ηB 0 b0 * star (ηA 0 b0)) • Matrix.vecMulVec ((Umono 0 b0).mulVec (vAB 0)) (star ((Umono 0 b0).mulVec vAperp)) = 0 := by
        ext a1 a2
        have hCon := ab4_disj_mono_fwd_term hgUnitR (hUmonoR 0 b0) (hUmonoG 0 b0 hM0) hvBp (hvBA 0) (hP 0 b0)
          (hWB 0 b0) (hWA0 0 b0) a1 a2
        rw [hAnn] at hCon; simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hCon
        rw [mul_assoc] at hCon
        have h0 := (mul_eq_zero.mp hCon.symm).resolve_left (by norm_num)
        simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using h0
      exact outer_unit_smul_ne_zero (by simp [hηB, hηA])
        (unit_mulVec_unit (hUmonoL 0 b0) (hvAB 0)) (unit_mulVec_unit (hUmonoL 0 b0) hvAp) hZeroM
    · -- `u0 ≠ 0`!
      by_cases hv0z : v0 = 0
      · -- `v0 = 0`: `c0 = 0`, so `vAB 0 = (c1 * φp) • uY (1 - t0)`!
        -- Then `fwd_{W'}(m, mB 0) = 0` has ONLY `kOut 0 b0` nonzero (both `k0` and `k1` vanish by `ab4_pairA_mA_omega_zero`)!
        have hc0z : c0 = 0 := by rw [hv0z, mul_zero, add_zero] at hw0_lin; exact (mul_eq_zero.mp hw0_lin).resolve_right hu0z
        have hc1_norm : ‖c1‖ = 1 := by
          rw [hc0z, zero_mul, zero_add] at hcNorm
          have hsq := congrArg Complex.re hcNorm
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hsq
          nlinarith [norm_nonneg c1]
        have hvAB_eq : ∀ c, vAB 0 c = (c1 * φp) * uY (1 - t0) c := fun c => by
          rw [hvAB_dec c, hc0z, zero_mul, zero_add, hvAp_eq c]; ring
        have h0 := hFwdSum4 (mB 0) (hmBne 0)
        have hφB1 : ‖c1 * φp‖ = 1 := by rw [norm_mul, hc1_norm, hφp, mul_one]
        have hOm_0 := ab4_pairA_mA_omega_zero data hW hAuto hr'0 hk0ne hφB1 hvBp (hηB 0 0)
          (by simpa using hψ 0 0 0 0) (hRow 0 0) (fun x y c d => by rw [hWB 0 0, hvAB_eq c])
          hG0_0 hG'_0 hR0_0 hR1_0 (Or.inr ⟨ηB 0 (1 - b0), vBperp, ψ 0 (1 - b0), fun x y c d => by rw [hWB 0 (1 - b0), hvAB_eq c]⟩)
        have hOm_1 := ab4_pairA_mA_omega_zero data hW hAuto hr'1 hk1ne hφB1 hvBp (hηB 0 0)
          (by simpa using hψ 0 0 0 0) (hRow 0 0) (fun x y c d => by rw [hWB 0 0, hvAB_eq c])
          hG0_1 hG'_1 hR0_1 hR1_1 (Or.inl (hDisjB 0 b0))
        have hT_11 : mediatorBlock W' (kOut 1 (1 - b0)) (mB 0) = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut 1 (1 - b0)) ((x, y), mB 0) = 0
          rw [localLiftA_mul_apply, Finset.sum_eq_single (r 1 (1 - b0))]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r 1 (1 - b0)) ((x, y), mB 0) = 0 := congrFun (congrFun (hDisjB 0 (1 - b0)) (a', d)) (x, y)
            rw [hz, mul_zero]
          · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
            rw [isMonomialCol_row_zero hgUnitR (hUmonoR 1 (1 - b0)) (hUmonoG 1 (1 - b0) hM1) a' c r0 hr0, zero_mul]
          · intro h0'; exact (h0' (Finset.mem_univ _)).elim
        have hOnly : mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ = 0 := by
          have hZ0 : mediatorBlock W' (kOut 0 (1 - b0)) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 (1 - b0)) (mB 0))ᴴ = 0 := by
            rw [← hk0_eq, Matrix.mul_assoc, hOm_0, Matrix.mul_zero]
          have hZ1 : mediatorBlock W' (kOut 1 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 1 b0) (mB 0))ᴴ = 0 := by
            rw [← hk1_eq, Matrix.mul_assoc, hOm_1, Matrix.mul_zero]
          rcases qubit_cases b0 with rfl | rfl <;>
            · simp only [Fin.sum_univ_two, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hZ0 hZ1 hT_11 h0
              rw [hZ0, hZ1, hT_11] at h0; simpa using h0
        have hZeroM : (η 0 b0 * star (ηB 0 b0)) • Matrix.vecMulVec ((Umono 0 b0).mulVec vA) (star ((Umono 0 b0).mulVec (vAB 0))) = 0 := by
          ext a1 a2
          have hCon := ab4_disj_mono_fwd_term hgUnitR (hUmonoR 0 b0) (hUmonoG 0 b0 hM0) hvB hvBp (hP 0 b0)
            (hWm 0 b0) (hWB 0 b0) a1 a2
          rw [hOnly] at hCon; simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hCon
          rw [mul_assoc] at hCon
          have h0' := (mul_eq_zero.mp hCon.symm).resolve_left (by norm_num)
          simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using h0'
        exact outer_unit_smul_ne_zero (by simp [hη, hηB])
          (unit_mulVec_unit (hUmonoL 0 b0) hvA) (unit_mulVec_unit (hUmonoL 0 b0) (hvAB 0)) hZeroM
      · -- `u0 ≠ 0 ∧ v0 ≠ 0`! Since `c0 * u0 + c1 * v0 = 0`, we have `c0 ≠ 0 ∧ c1 ≠ 0` (`vAB 0` is NOT aligned with `uY t0, uY (1-t0)`!)!
        -- Therefore `W_{r'1, mB 0} = 0` (by `col_align_of_pairA_zero_partner`!)!
        -- And the `(1 - s0, s0)` entry of `fwd_{W'}(m, mB 0) = 0` in the `uY` basis gets ONLY `kOut 0 b0` (`u0 * star w_s ≠ 0`)!
        have hc0_ne : c0 ≠ 0 := fun h0 => by
          rw [h0, zero_mul, zero_add] at hw0_lin
          have hc1z : c1 = 0 := (mul_eq_zero.mp hw0_lin).resolve_right hv0z
          rw [h0, hc1z] at hcNorm; norm_num at hcNorm
        have hc1_ne : c1 ≠ 0 := fun h0 => by
          rw [h0, zero_mul, add_zero] at hw0_lin
          have hc0z : c0 = 0 := (mul_eq_zero.mp hw0_lin).resolve_right hu0z
          rw [hc0z, h0] at hcNorm; norm_num at hcNorm
        have hZr'1 : mediatorBlock W r'1 (mB 0) = 0 := by
          by_contra hNZ
          obtain ⟨tB, φB, _, hvAB_eq⟩ := col_align_of_pairA_zero_partner data hW hAuto hg (hmBne 0).symm hr'1 hk1ne
            hz00_1 hz10_1 hz01_1 hz11_1 hφ (hη 0 0) (hηB 0 0) hvB hvBp hvBorth (hvAB 0) (by simpa using hψ 0 0 0 0)
            (hRow 0 0) (fun x y c d => by rw [hWm 0 0, hvA_eq c]) (hWB 0 0) hG0_1 hG'_1 hR0_1 hR1_1 (hDisjB 0 b0) (hSupp r'1 hr'1_miss) hNZ
          by_cases ht : tB = t0
          · rw [ht] at hvAB_eq; apply hc1_ne; dsimp only [c1]; simp_rw [hvAp_eq, hvAB_eq]
            calc ∑ c, star (φp * uY (1 - t0) c) * (φB * uY t0 c)
                = (star φp * φB) * ∑ c, star (uY (1 - t0) c) * uY t0 c := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul']; ring
              _ = 0 := by rw [huY_orth10, mul_zero]
          · have ht' : tB = 1 - t0 := qubit_eq_one_sub_of_ne ht; rw [ht'] at hvAB_eq
            apply hc0_ne; dsimp only [c0]; simp_rw [hvA_eq, hvAB_eq]
            calc ∑ c, star (φ * uY t0 c) * (φB * uY (1 - t0) c)
                = (star φ * φB) * ∑ c, star (uY t0 c) * uY (1 - t0) c := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [star_mul']; ring
              _ = 0 := by rw [huY_orth01, mul_zero]
        -- Evaluate `(uY (1 - s0), uY s0)` entry of `fwd_{W'}(m, mB 0) = 0`:
        have h0 := hFwdSum4 (mB 0) (hmBne 0)
        have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (∑ a : Qubit, ∑ b : Qubit,
                mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
                (c1, d1) (c2, d2) * uY s0 c2) * vBperp d2 = 0 := by rw [h0]; simp
        have hSwap :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                (∑ a : Qubit, ∑ b : Qubit,
                  mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
                  (c1, d1) (c2, d2) * uY s0 c2) * vBperp d2 =
            ∑ a : Qubit, ∑ b : Qubit,
              ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                  (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mB 0))ᴴ)
                    (c1, d1) (c2, d2) * uY s0 c2) * vBperp d2 := by
          simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
        rw [hSwap] at hCon
        -- `kOut 1 (1 - b0)` and `kOut 1 b0` BOTH have `W'_{..., mB 0} = 0`!
        have hT_11 : mediatorBlock W' (kOut 1 (1 - b0)) (mB 0) = 0 := by
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut 1 (1 - b0)) ((x, y), mB 0) = 0
          rw [localLiftA_mul_apply, Finset.sum_eq_single (r 1 (1 - b0))]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r 1 (1 - b0)) ((x, y), mB 0) = 0 := congrFun (congrFun (hDisjB 0 (1 - b0)) (a', d)) (x, y)
            rw [hz, mul_zero]
          · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
            rw [isMonomialCol_row_zero hgUnitR (hUmonoR 1 (1 - b0)) (hUmonoG 1 (1 - b0) hM1) a' c r0 hr0, zero_mul]
          · intro h0'; exact (h0' (Finset.mem_univ _)).elim
        have hT_10 : mediatorBlock W' (kOut 1 b0) (mB 0) = 0 := by
          rw [← hk1_eq]
          obtain ⟨hK1, _⟩ := localLiftA_mul_row_pair g W hk1ne hr'1 hG0_1 hG'_1 hR0_1 hR1_1
          ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), mB 0) = 0; rw [hK1]
          have hZ1 : ∀ a', W ((a', d), r 1 b0) ((x, y), mB 0) = 0 := fun a' => congrFun (congrFun (hDisjB 0 b0) (a', d)) (x, y)
          have hZ2 : ∀ a', W ((a', d), r'1) ((x, y), mB 0) = 0 := fun a' => congrFun (congrFun hZr'1 (a', d)) (x, y)
          simp [hZ1, hZ2]
        -- `kOut 0 (1 - b0)` (`k0`): `W'_{k0, m}` carries `uY s0` ONLY, so `∑ c1, star (uY (1 - s0) c1) * W'_{k0, m} = 0`!
        have hT_01 : ∀ d1 d2, ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
            (mediatorBlock W' (kOut 0 (1 - b0)) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 (1 - b0)) (mB 0))ᴴ)
              (c1, d1) (c2, d2) * uY s0 c2 = 0 := by
          intro d1 d2; rw [← hk0_eq]
          obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr'0 hG0_0 hG'_0 hR0_0 hR1_0
          have hWm_k0 : ∀ c d x y, W' ((c, d), k0) ((x, y), m) =
              uY s0 c * (z00_0 * ∑ a', star (uY t0 a') * W ((a', d), r 0 (1 - b0)) ((x, y), m)) := by
            intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]
            have hZ2 : ∀ a', W ((a', d), r'0) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSupp r'0 hr'0_miss) (a', d)) (x, y)
            simp [hZ2]; ring
          have hs_ne : 1 - s0 ≠ s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
          have huY_orth_s : ∑ c1 : Qubit, star (uY (1 - s0) c1) * uY s0 c1 = 0 := by simpa [hs_ne] using uY_orth (1 - s0) s0
          have hL0 : ∀ p1 : Path, ∑ c1 : Qubit, star (uY (1 - s0) c1) * W' ((c1, d1), k0) (p1, m) = 0 := by
            intro ⟨x1, y1⟩; simp_rw [hWm_k0, ← mul_assoc]
            rw [← Finset.sum_mul, ← Finset.sum_mul, huY_orth_s, zero_mul, zero_mul]
          have hExp : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 (mB 0))ᴴ) (c1, d1) (c2, d2) * uY s0 c2 =
              ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
                (∑ c1 : Qubit, star (uY (1 - s0) c1) * W' ((c1, d1), k0) (p1, m)) *
                (∑ c2 : Qubit, star (W' ((c2, d2), k0) (p2, mB 0)) * uY s0 c2) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
          rw [hExp]; simp_rw [hL0]; simp
        -- `kOut 0 b0`: gives `(1/4) * η 0 b0 * star (ηB 0 b0) * u0 * star w_s`!
        have hT_00 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
              (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                (c1, d1) (c2, d2) * uY s0 c2) * vBperp d2 =
            (4 : ℂ)⁻¹ * (η 0 b0 * star (ηB 0 b0)) * (u0 * star w_s) := by
          have hSw :
              ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) *
                  (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                    (c1, d1) (c2, d2) * uY s0 c2) * vBperp d2 =
              ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) * uY s0 c2 *
                (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                  (mediatorBlock W' (kOut 0 b0) m * ctx.ω.matrix * (mediatorBlock W' (kOut 0 b0) (mB 0))ᴴ)
                    (c1, d1) (c2, d2) * vBperp d2) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSw]; dsimp only [W']
          simp_rw [ab4_disj_mono_fwd_term hgUnitR (hUmonoR 0 b0) (hUmonoG 0 b0 hM0) hvB hvBp (hP 0 b0) (hWm 0 b0) (hWB 0 b0)]
          dsimp only [u0, w_s]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        have hRed : (4 : ℂ)⁻¹ * (η 0 b0 * star (ηB 0 b0)) * (u0 * star w_s) = 0 := by
          rcases qubit_cases b0 with rfl | rfl <;>
            · simp only [Fin.sum_univ_two, show (1 : Qubit) - 0 = 1 by decide, show (1 : Qubit) - 1 = 0 by decide] at hT_01 hT_10 hT_11 hT_00 hCon
              simp_rw [hT_01] at hCon
              rw [hT_10, hT_11, hT_00] at hCon
              simp only [Matrix.zero_apply, Matrix.conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add] at hCon
              exact hCon
        exact mul_ne_zero (mul_ne_zero (by norm_num) (norm_one_ne_zero (by simp [hη, hηB])))
          (mul_ne_zero hu0z (star_ne_zero.mpr hw_s_ne)) hRed
  -- Exhaust all 16 truth-value combinations in Subcase A2!
  by_cases h00 : IsMonomialCol g (r 0 0) <;>
  by_cases h10 : IsMonomialCol g (r 1 0) <;>
  by_cases h01 : IsMonomialCol g (r 0 1) <;>
  by_cases h11 : IsMonomialCol g (r 1 1)
  · obtain ⟨a0, b0, hNM⟩ := hExPair
    rcases qubit_cases a0 with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
      first | exact (hNM h00).elim | exact (hNM h10).elim | exact (hNM h01).elim | exact (hNM h11).elim
  · exact (hKill3_A2 0 0 h00 h01 h10 h11).elim
  · exact (hKill3_A2 1 0 h10 h11 h00 h01).elim
  · exact Or.inl ⟨h00, h10, h01, h11⟩
  · exact (hKill3_A2 0 1 h00 h01 h11 h10).elim
  · exact (hKill2_sameA_A2 0 h00 h01 h10 h11).elim
  · exact (hKill2_diag_A2 0 h00 h11 h01 h10).elim
  · exact (hKill1 0 0 h00 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact (hKill3_A2 1 1 h10 h11 h01 h00).elim
  · exact (hKill2_diag_A2 1 h01 h10 h00 h11).elim
  · exact (hKill2_sameA_A2 1 h10 h11 h00 h01).elim
  · exact (hKill1 1 0 h10 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact Or.inr (Or.inl ⟨h00, h10, h01, h11⟩)
  · exact (hKill1 0 1 h01 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact (hKill1 1 1 h11 (fun a b hne => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> first | exact (hne rfl).elim | assumption)).elim
  · exact Or.inr (Or.inr fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> assumption)

theorem ab4_disj_classify_subsets
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hmBsplit : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmAsplit : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b)
    (hNoShared : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      ∀ k c1 c2 x1 x2, g (c1, k) (x1, r a1 b1) ≠ 0 → g (c2, k) (x2, r a2 b2) ≠ 0 → False)
    (hExPair : ∃ a0 b0 : Qubit, ¬ IsMonomialCol g (r a0 b0)) :
    (∃ (t0 : Qubit) (φ φp : ℂ), ‖φ‖ = 1 ∧ ‖φp‖ = 1 ∧
      (∀ c : Qubit, vA c = φ * uY t0 c) ∧ (∀ c : Qubit, vAperp c = φp * uY (1 - t0) c)) ∧
    ((IsMonomialCol g (r 0 0) ∧ IsMonomialCol g (r 1 0) ∧ ¬ IsMonomialCol g (r 0 1) ∧ ¬ IsMonomialCol g (r 1 1)) ∨
     (¬ IsMonomialCol g (r 0 0) ∧ ¬ IsMonomialCol g (r 1 0) ∧ IsMonomialCol g (r 0 1) ∧ IsMonomialCol g (r 1 1)) ∨
     (∀ a b : Qubit, ¬ IsMonomialCol g (r a b))) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hP : ∀ a b : Qubit, ∑ x1 : Path, ∑ x2 : Path,
      star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹ := fun a b => by
    simpa [one_div] using colRayAB4_p_eq_quarter data hW hrInj hSupp hvA hvB hη hψ hWm hvBp hmBne
      hvAB hηB hηBorth hWB hmBsplit hvAp hmAne hvBA hηA hηAorth hWA hmAsplit hmBneA a b
  -- Step 1: Extract `t0, φ, φp` from `hExPair` + `hNoShared` via `ab4_disjoint_pairA_align`!
  have hAlign : ∃ (t0 : Qubit) (φ φp : ℂ), ‖φ‖ = 1 ∧ ‖φp‖ = 1 ∧
      (∀ c : Qubit, vA c = φ * uY t0 c) ∧ (∀ c : Qubit, vAperp c = φp * uY (1 - t0) c) := by
    obtain ⟨a0, b0, hNM0⟩ := hExPair
    obtain ⟨r', k0, k1, s, z00, z10, z01, z11, hr', hk01, hz00, hz10, hz01, _hz11, _, hG0, hG', hR0, hR1⟩ :=
      ab4_disj_pairA_norm data hg hNM0 0
    have hr'_miss : ∀ a b, r' ≠ r a b := by
      intro a b hEq
      by_cases hSame : (a, b) = (a0, b0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hSame; exact hr' hEq
      · have h1 : g (0, k0) (0, r a0 b0) ≠ 0 := by
          rw [hG0 0 0 k0, if_pos rfl]
          have huYne : ∀ q : Qubit, uY q 0 ≠ 0 := fun q => by fin_cases q <;> simp [uY]
          exact mul_ne_zero (huYne s) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (huYne 0)))
        have h2 : g (0, k0) (0, r a b) ≠ 0 := by
          rw [← hEq, hG' 0 0 k0, if_pos rfl]
          have huYne : ∀ q : Qubit, uY q 0 ≠ 0 := fun q => by fin_cases q <;> simp [uY]
          exact mul_ne_zero (huYne (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne 0)))
        exact hNoShared a0 b0 a b (Ne.symm hSame) k0 0 0 0 0 h1 h2
    have hWr'm : mediatorBlock W r' m = 0 := hSupp r' hr'_miss
    have hA0 := ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hη a0 b0) hvB
      (by simpa using hψ a0 b0 a0 b0) (hWm a0 b0) hWr'm hG0 hG' hR0 hR1
    obtain ⟨t0, φ, hφ, hvA_eq⟩ := uY_align_of_orth hvA hA0
    have hOrth_t0 : ∑ c : Qubit, star (uY t0 c) * vAperp c = 0 := by
      have hMul : star φ * ∑ c, star (uY t0 c) * vAperp c = 0 := by
        rw [Finset.mul_sum]
        calc ∑ c, star φ * (star (uY t0 c) * vAperp c)
            = ∑ c, star (vA c) * vAperp c := Finset.sum_congr rfl fun c _ => by rw [hvA_eq c, star_mul']; ring
          _ = 0 := hvAorth
      exact (mul_eq_zero.mp hMul).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ))
    have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
    have huY_t0 : ∑ c : Qubit, star (uY t0 c) * uY t0 c = 1 := by simpa using uY_orth t0 t0
    have huY_1t0 : ∑ c : Qubit, star (uY (1 - t0) c) * uY (1 - t0) c = 1 := by simpa using uY_orth (1 - t0) (1 - t0)
    have huY_orth : ∑ c : Qubit, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
    obtain ⟨φp, hφp, hvAp_eq⟩ := unit_orth_vec_eq_smul huY_t0 huY_1t0 hvAp huY_orth hOrth_t0
    exact ⟨t0, φ, φp, hφ, hφp, hvA_eq, hvAp_eq⟩
  refine ⟨hAlign, ?_⟩
  obtain ⟨t0, φ, φp, hφ, hφp, hvA_eq, hvAp_eq⟩ := hAlign
  have huYne0 : ∀ q : Qubit, uY q 0 ≠ 0 := fun q => by fin_cases q <;> simp [uY]
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have huY_self : ∀ q : Qubit, ∑ c : Qubit, star (uY q c) * uY q c = 1 := fun q => by simpa using uY_orth q q
  have huY_orth01 : ∑ c : Qubit, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_orth10 : ∑ c : Qubit, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  -- Helper: extract normalized PairA data with `r'` missing all 4 rows `r a b`:
  have hPairData : ∀ a b : Qubit, ¬ IsMonomialCol g (r a b) →
      ∃ (r' k k' : Bus) (s : Qubit) (z00 z10 z01 z11 : ℂ),
        r' ≠ r a b ∧ k ≠ k' ∧ (∀ a' b', r' ≠ r a' b') ∧
        ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
        z00 * star z01 + z10 * star z11 = 0 ∧
        (∀ x c m', g (c, m') (x, r a b) =
          uY s c * (if m' = k then z00 * star (uY t0 x) else if m' = k' then z10 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c m', g (c, m') (x, r') =
          uY (1 - s) c * (if m' = k then z01 * star (uY t0 x) else if m' = k' then z11 * star (uY (1 - t0) x) else 0)) ∧
        (∀ x c i', g (c, k) (x, i') ≠ 0 → i' = r a b ∨ i' = r') ∧
        (∀ x c i', g (c, k') (x, i') ≠ 0 → i' = r a b ∨ i' = r') := by
    intro a b hNM
    obtain ⟨r', k, k', s, z00, z10, z01, z11, hr', hkk', hz00, hz10, hz01, hz11, hZ, hG0, hG', hR0, hR1⟩ :=
      ab4_disj_pairA_norm data hg hNM t0
    have hr'_miss : ∀ a' b', r' ≠ r a' b' := by
      intro a' b' hEq
      by_cases hSame : (a', b') = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hSame; exact hr' hEq
      · have h1 : g (0, k) (0, r a b) ≠ 0 := by
          rw [hG0 0 0 k, if_pos rfl]
          exact mul_ne_zero (huYne0 s) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (huYne0 t0)))
        have h2 : g (0, k) (0, r a' b') ≠ 0 := by
          rw [← hEq, hG' 0 0 k, if_pos rfl]
          exact mul_ne_zero (huYne0 (1 - s)) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (huYne0 t0)))
        exact hNoShared a b a' b' (Ne.symm hSame) k 0 0 0 0 h1 h2
    exact ⟨r', k, k', s, z00, z10, z01, z11, hr', hkk', hr'_miss, hz00, hz10, hz01, hz11, hZ, hG0, hG', hR0, hR1⟩
  -- For EVERY `(a, b)`, choose its canonical output row `kOut a b : Bus` on column `m` (and unitary `U a b` if MonoA):
  have hRowOut : ∀ a b : Qubit,
      ∃ (kOut : Bus),
        (∀ row : Bus, row ≠ kOut →
          ∀ c d x y, ∑ a' : Qubit, g (c, row) (a', r a b) * W ((a', d), r a b) ((x, y), m) = 0) ∧
        (∃ c x, g (c, kOut) (x, r a b) ≠ 0) := by
    intro a b
    by_cases hM : IsMonomialCol g (r a b)
    · obtain ⟨l, U, hUL, _, hCG⟩ := hM
      have hU_ne : ∃ c x, U c x ≠ 0 := by
        by_contra h; push_neg at h
        have h1 := congrFun (congrFun hUL 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
      obtain ⟨c, x, hcx⟩ := hU_ne
      refine ⟨l, fun row hrow c' d x' y => Finset.sum_eq_zero fun a' _ => by rw [hCG a' c' row, if_neg hrow, zero_mul],
        ⟨c, x, by rw [hCG x c l, if_pos rfl]; exact hcx⟩⟩
    · obtain ⟨r', k, k', s, z00, z10, _, _, _, hkk', _, hz00, _, _, _, _, hG0, _, _, _⟩ := hPairData a b hM
      refine ⟨k, fun row hrow c d x y => ?_, ⟨0, 0, by
        rw [hG0 0 0 k, if_pos rfl]
        exact mul_ne_zero (huYne0 s) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (huYne0 t0)))⟩⟩
      by_cases h1 : row = k'
      · subst h1
        have hTerm : ∀ a', g (c, row) (a', r a b) * W ((a', d), r a b) ((x, y), m) =
            (uY s c * z10 * η a b * φ * vB d * star (ψ a b (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
          rw [hG0 a' c row, if_neg hkk'.symm, if_pos rfl, hWm a b, hvA_eq a']; ring
        simp_rw [hTerm]; rw [← Finset.mul_sum, huY_orth10, mul_zero]
      · apply Finset.sum_eq_zero; intro a' _; rw [hG0 a' c row, if_neg hrow, if_neg h1, mul_zero, zero_mul]
  choose kOut hkOut_zero hkOut_nz using hRowOut
  have hkOut_inj : ∀ a1 b1 a2 b2 : Qubit, kOut a1 b1 = kOut a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hEq
    by_contra hne
    have hPairNe : (a1, b1) ≠ (a2, b2) := fun h => hne (Prod.mk.inj h)
    obtain ⟨c1, x1, h1⟩ := hkOut_nz a1 b1
    obtain ⟨c2, x2, h2⟩ := hkOut_nz a2 b2
    rw [← hEq] at h2
    exact hNoShared a1 b1 a2 b2 hPairNe (kOut a1 b1) c1 c2 x1 x2 h1 h2
  have hSuppW'm : ∀ row : Bus, (∀ a b : Qubit, row ≠ kOut a b) → mediatorBlock W' row m = 0 := by
    intro row hrow
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
    rw [localLiftA_mul_apply]
    apply Finset.sum_eq_zero; intro r0 _
    by_cases hIn : ∃ a b : Qubit, r0 = r a b
    · obtain ⟨a, b, rfl⟩ := hIn
      exact hkOut_zero a b row (hrow a b) c d x y
    · push_neg at hIn
      apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), r0) ((x, y), m) = 0 := congrFun (congrFun (hSupp r0 hIn) (a', d)) (x, y)
      rw [hz, mul_zero]
  -- Choose unitary `Umono a b` whenever `IsMonomialCol g (r a b)` (identity otherwise):
  have hUmono_ex : ∀ a b : Qubit, ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (IsMonomialCol g (r a b) → ∀ x c m', g (c, m') (x, r a b) = if m' = kOut a b then U c x else 0) := by
    intro a b
    by_cases hM : IsMonomialCol g (r a b)
    · obtain ⟨l, U, hUL, hUR, hCG⟩ := hM
      have hkl : l = kOut a b := by
        obtain ⟨c, x, hcx⟩ := hkOut_nz a b
        by_contra hne; exact hcx (by rw [hCG x c (kOut a b), if_neg (Ne.symm hne)])
      subst hkl
      exact ⟨U, hUL, hUR, fun _ => hCG⟩
    · exact ⟨1, by simp, by simp, fun h => (hM h).elim⟩
  choose Umono hUmonoL hUmonoR hUmonoG using hUmono_ex
  -- Define `X a b := |Umono a b *ᵥ vA⟩⟨Umono a b *ᵥ vAperp|` (unit Frobenius norm!):
  let X : Qubit → Qubit → CMatrix Qubit Qubit := fun a b =>
    Matrix.vecMulVec ((Umono a b).mulVec vA) (star ((Umono a b).mulVec vAperp))
  have hX_frob : ∀ a b, ∑ i : Qubit, ∑ j : Qubit, ‖X a b i j‖ ^ 2 = 1 := fun a b =>
    outer_unit_frob_one (unit_mulVec_unit (hUmonoL a b) hvA) (unit_mulVec_unit (hUmonoL a b) hvAp)
  -- Helper: compute `fwd_{W'}(m, q) = 0` summed over the 4 distinct rows `kOut a b`:
  have hFwdSum4 : ∀ (q : Bus), q ≠ m →
      ∑ a : Qubit, ∑ b : Qubit,
        mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) q)ᴴ = 0 := by
    intro q hqm
    have hAnn := (ctx.hAnn W' hW'mem (matUnit m q) (data.hB1 m q hqm.symm)).1
    rw [partialTraceRight_mul_matUnit] at hAnn
    let S4 : Finset Bus := {kOut 0 0, kOut 0 1, kOut 1 0, kOut 1 1}
    have hSub : ∑ row : Bus, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row q)ᴴ =
        ∑ row ∈ S4, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row q)ᴴ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S4) fun row _ hNot => ?_
      have hNe : ∀ a b, row ≠ kOut a b := fun a b hEq => hNot (by
        subst hEq; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [S4])
      rw [hSuppW'm row hNe, Matrix.zero_mul, Matrix.zero_mul]
    rw [hSub] at hAnn
    have hS4_sum : ∑ row ∈ S4, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row q)ᴴ =
        ∑ a : Qubit, ∑ b : Qubit,
          mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) q)ᴴ := by
      have hne00_01 : kOut 0 0 ≠ kOut 0 1 := fun h => absurd (hkOut_inj 0 0 0 1 h).2 (by decide)
      have hne00_10 : kOut 0 0 ≠ kOut 1 0 := fun h => absurd (hkOut_inj 0 0 1 0 h).1 (by decide)
      have hne00_11 : kOut 0 0 ≠ kOut 1 1 := fun h => absurd (hkOut_inj 0 0 1 1 h).1 (by decide)
      have hne01_10 : kOut 0 1 ≠ kOut 1 0 := fun h => absurd (hkOut_inj 0 1 1 0 h).1 (by decide)
      have hne01_11 : kOut 0 1 ≠ kOut 1 1 := fun h => absurd (hkOut_inj 0 1 1 1 h).1 (by decide)
      have hne10_11 : kOut 1 0 ≠ kOut 1 1 := fun h => absurd (hkOut_inj 1 0 1 1 h).2 (by decide)
      simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne00_01, hne00_10,
        hne00_11, hne01_10, hne01_11, hne10_11, or_self, not_false_eq_true, Finset.sum_singleton,
        Fin.sum_univ_two, add_assoc]
    rw [← hS4_sum]; exact hAnn
  -- Step 2: `fwd_{W'}(m, mA b0) = 0` reduces ONLY to `MonoA` rows in `mA b0`'s support!
  have hPairA_mA_zero : ∀ a b b0 : Qubit, ¬ IsMonomialCol g (r a b) →
      mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mA b0))ᴴ = 0 := by
    intro a b b0 hNM
    obtain ⟨r', k, k', s, z00, z10, z01, z11, hr', hkk', _, hz00, _, _, _, _, hG0, hG', hR0, hR1⟩ :=
      hPairData a b hNM
    have hkEq : k = kOut a b := by
      by_contra hne
      have hNotZero : ∃ d x' y', ∑ a', g (0, k) (a', r a b) * W ((a', d), r a b) ((x', y'), m) ≠ 0 := by
        obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
        have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
        obtain ⟨⟨x', y'⟩, hxy'⟩ := hψne
        refine ⟨d, x', y', ?_⟩
        have hT : ∀ a', g (0, k) (a', r a b) * W ((a', d), r a b) ((x', y'), m) =
            (uY s 0 * z00 * η a b * φ * vB d * star (ψ a b (x', y'))) * (star (uY t0 a') * uY t0 a') := fun a' => by
          rw [hG0 a' 0 k, if_pos rfl, hWm a b, hvA_eq a']; ring
        simp_rw [hT]; rw [← Finset.mul_sum, huY_self t0, mul_one]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (huYne0 s)
          (norm_one_ne_zero hz00)) (norm_one_ne_zero (hη a b))) (norm_one_ne_zero hφ)) hd)
          (star_ne_zero.mpr hxy')
      obtain ⟨d, x', y', hNZ⟩ := hNotZero
      exact hNZ (hkOut_zero a b k hne 0 d x' y')
    subst hkEq
    have hWr0_qA : mediatorBlock W (r a b) (mA b0) = 0 ∨
        ∃ (ηA0 : ℂ) (vBA0 : Qubit → ℂ) (ψA0 : Path → ℂ),
          ∀ x y c d, W ((c, d), r a b) ((x, y), mA b0) = ηA0 * (φp * uY (1 - t0) c) * vBA0 d * star (ψA0 (x, y)) := by
      by_cases hb : b = b0
      · subst hb
        exact Or.inr ⟨ηA a b, vBA b, ψ a b, fun x y c d => by rw [hWA a b, hvAp_eq c]⟩
      · rcases hmAsplit with ⟨hmAeq, _⟩ | hDisj
        · have hEqA : mA b0 = mA b := by
            rcases qubit_cases b with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
              first | rfl | exact hmAeq | exact hmAeq.symm
          rw [hEqA]
          exact Or.inr ⟨ηA a b, vBA b, ψ a b, fun x y c d => by rw [hWA a b, hvAp_eq c]⟩
        · have hb' : b = 1 - b0 := qubit_eq_one_sub_of_ne hb
          rw [hb']; exact Or.inl (hDisj a b0)
    have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr' hkk' hφp (hvBA b0) (hηA 0 b0)
      (by simpa using hψ 0 b0 0 b0) (hRow 0 b0) (fun x y c d => by rw [hWA 0 b0, hvAp_eq c])
      hG0 hG' hR0 hR1 hWr0_qA
    rw [Matrix.mul_assoc, hOm0, Matrix.mul_zero]
  -- Now split on `mA 0 ≠ mA 1` vs `mA 0 = mA 1`!
  rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
  · -- **CASE A: `mA 0 = mA 1` (and `vBA 1 = vBA 0`)!**
    -- Compute `fwd_{W'}(m, mA 0) = 0` contracted with `vB, vBA 0`:
    have hFwd_mA0 : ∑ a : Qubit, ∑ b : Qubit,
        (if IsMonomialCol g (r a b) then (η a b * star (ηA a b)) • X a b else 0) = 0 := by
      have h0 := hFwdSum4 (mA 0) (hmAne 0)
      ext a1 a2
      have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ a : Qubit, ∑ b : Qubit,
            mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mA 0))ᴴ)
            (a1, d1) (a2, d2) * vBA 0 d2 = 0 := by
        rw [h0]; simp
      have hSwap :
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ a : Qubit, ∑ b : Qubit,
              mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mA 0))ᴴ)
              (a1, d1) (a2, d2) * vBA 0 d2 =
          ∑ a : Qubit, ∑ b : Qubit,
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mA 0))ᴴ)
                (a1, d1) (a2, d2) * vBA 0 d2 := by
        simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSwap] at hCon
      have hTerm : ∀ a b : Qubit,
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (mediatorBlock W' (kOut a b) m * ctx.ω.matrix * (mediatorBlock W' (kOut a b) (mA 0))ᴴ)
              (a1, d1) (a2, d2) * vBA 0 d2 =
          (4 : ℂ)⁻¹ * (if IsMonomialCol g (r a b) then (η a b * star (ηA a b)) • X a b else 0) a1 a2 := by
        intro a b
        by_cases hM : IsMonomialCol g (r a b)
        · rw [if_pos hM]
          have hWAb : ∀ x y c d, W ((c, d), r a b) ((x, y), mA 0) = ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := by
            intro x y c d
            rcases qubit_cases b with rfl | rfl
            · exact hWA a 0 x y c d
            · rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d
          have hMono := ab4_disj_mono_fwd_term hgUnitR (hUmonoR a b) (hUmonoG a b hM) hvB (hvBA 0) (hP a b)
            (hWm a b) hWAb a1 a2
          simpa [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hMono
        · rw [if_neg hM, hPairA_mA_zero a b 0 hM]; simp
      simp_rw [hTerm] at hCon
      have hMul : (4 : ℂ)⁻¹ * (∑ a : Qubit, ∑ b : Qubit,
          (if IsMonomialCol g (r a b) then (η a b * star (ηA a b)) • X a b else 0)) a1 a2 = 0 := by
        simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two] at hCon ⊢; linear_combination hCon
      exact (mul_eq_zero.mp hMul).resolve_left (by norm_num)
    -- Helper: kill `|M| = 1` immediately from `hFwd_mA0`!
    have hKill1 : ∀ a1 b1 : Qubit, IsMonomialCol g (r a1 b1) →
        (∀ a b, (a, b) ≠ (a1, b1) → ¬ IsMonomialCol g (r a b)) → False := by
      intro a1 b1 hM1 hRest
      have hEq : (η a1 b1 * star (ηA a1 b1)) • X a1 b1 = 0 := by
        rw [← hFwd_mA0]
        rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
          simp [Fin.sum_univ_two, hM1, hRest]
      exact outer_unit_smul_ne_zero (by simp [hη a1 b1, hηA a1 b1])
        (unit_mulVec_unit (hUmonoL a1 b1) hvA) (unit_mulVec_unit (hUmonoL a1 b1) hvAp) hEq
    -- Split Case A on `mB 0 = mB 1` (Closed `4×4`) vs `mB 0 ≠ mB 1`!
    rcases hmBsplit with ⟨hmBeq, hvABeq⟩ | hDisjB
    · exact ab4_disj_classify_A1 data hW hAuto hg hrInj hSupp hvA hvB hη hψ hWm hRow hvBp hvBorth hmBne hvAB hηB hηBorth hWB hvAp hvAorth hmAne hvBA hηA hηAorth hWA hmBneA hNoShared hExPair hgUnitR hP hφ hφp hvA_eq hvAp_eq huYne0 huY_self huY_orth01 huY_orth10 hPairData hkOut_zero hkOut_nz hkOut_inj hUmonoL hUmonoR hUmonoG hFwdSum4 hFwd_mA0 hKill1 hmAeq hvBAeq hmBeq hvABeq
    · exact ab4_disj_classify_A2 data hW hAuto hg hrInj hSupp hvA hvB hη hψ hWm hRow hvBp hvBorth hmBne hvAB hηB hηBorth hWB hvAp hvAorth hmAne hvBA hηA hηAorth hWA hmBneA hNoShared hExPair hgUnitR hP hφ hφp hvA_eq hvAp_eq huYne0 huY_self huY_orth01 huY_orth10 hPairData hkOut_zero hkOut_nz hkOut_inj hUmonoL hUmonoR hUmonoG hFwdSum4 hFwd_mA0 hKill1 hmAeq hvBAeq hDisjB
  · -- **CASE B: `mA 0 ≠ mA 1`!**
    -- For each `b : Qubit`, `fwd_{W'}(m, mA b) = 0` ONLY gets contributions from `{r 0 b, r 1 b}`!
    have hSameB : ∀ b : Qubit, IsMonomialCol g (r 0 b) ↔ IsMonomialCol g (r 1 b) := by
      intro b
      have hFwdB : (if IsMonomialCol g (r 0 b) then (η 0 b * star (ηA 0 b)) • X 0 b else 0) +
          (if IsMonomialCol g (r 1 b) then (η 1 b * star (ηA 1 b)) • X 1 b else 0) = 0 := by
        have h0 := hFwdSum4 (mA b) (hmAne b)
        ext a1 a2
        have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
            (∑ a : Qubit, ∑ b' : Qubit,
              mediatorBlock W' (kOut a b') m * ctx.ω.matrix * (mediatorBlock W' (kOut a b') (mA b))ᴴ)
              (a1, d1) (a2, d2) * vBA b d2 = 0 := by rw [h0]; simp
        have hSwap :
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (∑ a : Qubit, ∑ b' : Qubit,
                mediatorBlock W' (kOut a b') m * ctx.ω.matrix * (mediatorBlock W' (kOut a b') (mA b))ᴴ)
                (a1, d1) (a2, d2) * vBA b d2 =
            ∑ a : Qubit, ∑ b' : Qubit,
              ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (mediatorBlock W' (kOut a b') m * ctx.ω.matrix * (mediatorBlock W' (kOut a b') (mA b))ᴴ)
                  (a1, d1) (a2, d2) * vBA b d2 := by
          simp only [Matrix.sum_apply, Matrix.add_apply, Fin.sum_univ_two]; ring
        rw [hSwap] at hCon
        have hTerm : ∀ a b' : Qubit,
            ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
              (mediatorBlock W' (kOut a b') m * ctx.ω.matrix * (mediatorBlock W' (kOut a b') (mA b))ᴴ)
                (a1, d1) (a2, d2) * vBA b d2 =
            (4 : ℂ)⁻¹ * (if b' = b ∧ IsMonomialCol g (r a b') then (η a b' * star (ηA a b')) • X a b' else 0) a1 a2 := by
          intro a b'
          by_cases hM : IsMonomialCol g (r a b')
          · by_cases hbb : b' = b
            · subst hbb; rw [if_pos ⟨rfl, hM⟩]
              have hMono := ab4_disj_mono_fwd_term hgUnitR (hUmonoR a b') (hUmonoG a b' hM) hvB (hvBA b') (hP a b')
                (hWm a b') (hWA a b') a1 a2
              simpa [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hMono
            · rw [if_neg (fun h => hbb h.1)]
              have hb' : b' = 1 - b := qubit_eq_one_sub_of_ne hbb
              have hBlkZ : mediatorBlock W' (kOut a b') (mA b) = 0 := by
                ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), kOut a b') ((x, y), mA b) = 0
                rw [localLiftA_mul_apply, Finset.sum_eq_single (r a b')]
                · apply Finset.sum_eq_zero; intro a' _
                  have hz : W ((a', d), r a b') ((x, y), mA b) = 0 := by
                    rw [hb']; exact congrFun (congrFun (hDisjA a b) (a', d)) (x, y)
                  rw [hz, mul_zero]
                · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                  rw [isMonomialCol_row_zero hgUnitR (hUmonoR a b') (hUmonoG a b' hM) a' c r0 hr0, zero_mul]
                · intro h0'; exact (h0' (Finset.mem_univ _)).elim
              rw [hBlkZ]; simp
          · rw [if_neg (fun h => hM h.2), hPairA_mA_zero a b' b hM]; simp
        simp_rw [hTerm] at hCon
        have hSum : ∑ a : Qubit, ∑ b' : Qubit,
            (if b' = b ∧ IsMonomialCol g (r a b') then (η a b' * star (ηA a b')) • X a b' else 0) a1 a2 =
            ((if IsMonomialCol g (r 0 b) then (η 0 b * star (ηA 0 b)) • X 0 b else 0) +
             (if IsMonomialCol g (r 1 b) then (η 1 b * star (ηA 1 b)) • X 1 b else 0)) a1 a2 := by
          rcases qubit_cases b with rfl | rfl <;> simp [Fin.sum_univ_two]
        have hMul : (4 : ℂ)⁻¹ *
            ((if IsMonomialCol g (r 0 b) then (η 0 b * star (ηA 0 b)) • X 0 b else 0) +
             (if IsMonomialCol g (r 1 b) then (η 1 b * star (ηA 1 b)) • X 1 b else 0)) a1 a2 = 0 := by
          rw [← hSum]; simp only [Fin.sum_univ_two] at hCon ⊢; linear_combination hCon
        exact (mul_eq_zero.mp hMul).resolve_left (by norm_num)
      constructor <;> intro hM
      · by_contra hNM
        rw [if_pos hM, if_neg hNM, add_zero] at hFwdB
        exact outer_unit_smul_ne_zero (by simp [hη 0 b, hηA 0 b])
          (unit_mulVec_unit (hUmonoL 0 b) hvA) (unit_mulVec_unit (hUmonoL 0 b) hvAp) hFwdB
      · by_contra hNM
        rw [if_neg hNM, if_pos hM, zero_add] at hFwdB
        exact outer_unit_smul_ne_zero (by simp [hη 1 b, hηA 1 b])
          (unit_mulVec_unit (hUmonoL 1 b) hvA) (unit_mulVec_unit (hUmonoL 1 b) hvAp) hFwdB
    by_cases h0 : IsMonomialCol g (r 0 0) <;> by_cases h1 : IsMonomialCol g (r 0 1)
    · obtain ⟨a0, b0, hNM⟩ := hExPair
      have h0' := (hSameB 0).mp h0; have h1' := (hSameB 1).mp h1
      rcases qubit_cases a0 with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
        first | exact (hNM h0).elim | exact (hNM h0').elim | exact (hNM h1).elim | exact (hNM h1').elim
    · exact Or.inl ⟨h0, (hSameB 0).mp h0, h1, fun h => h1 ((hSameB 1).mpr h)⟩
    · exact Or.inr (Or.inl ⟨h0, fun h => h0 ((hSameB 0).mpr h), h1, (hSameB 1).mp h1⟩)
    · exact Or.inr (Or.inr fun a b => by
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact h0
        · exact h1
        · exact fun h => h0 ((hSameB 0).mpr h)
        · exact fun h => h1 ((hSameB 1).mpr h))

end B1TypeIIRankGe3RayAB4Disj2

end SixBirdsQGGR.Verdict
