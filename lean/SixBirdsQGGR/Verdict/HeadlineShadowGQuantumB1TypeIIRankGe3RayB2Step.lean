import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayB2

/-!
# Cell-1 (`dim ker(ω) ≤ 1`) Complete `ColRayB2` Step Theorem (`colRayB2_stepA`)

Strictly additive child module importing `HeadlineShadowGQuantumB1TypeIIRankGe3RayB2`.
ZERO edits to any frozen Lean file or frozen overlay.

Proves:
- `rayB2_mixed_false`: Mixed `MonoA` + `PairA` on `ColRayB2` is impossible (`typeII_rayB2_mix_false_of_det`).
- `rayB2_shared_pairA_false`: Shared `PairA` on `ColRayB2` is impossible (`rayB2_pairA_adj_matter_false`).
- `rayB2_disjoint_pairA_uY_diag`: `L6-Master` Step 2 (`U0` is `uY`-diagonal via Choi rank-2 + `L_0` law).
- **`colRayB2_stepA`**: Every `ColRayB2 W m` transitions under `localLiftA g` to
  `ColRayB2 (localLiftA g * W) m ∨ ColRayAB4 (localLiftA g * W) m`!
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3RayB2Step

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Part 5C: Mixed `MonoA + PairA` Kill & Shared `PairA` Kill on `ColRayB2` -/

/-- **Mixed `MonoA + PairA` Kill on `ColRayB2` (`rayB2_mixed_false`):**
If one row `r_m` of `ColRayB2 W m` is `MonoA` in `g` and the other row `r_p` is `PairA` in `g`,
forward matter `ctx.hAnn (localLiftA g * W) (matUnit m m1) = 0` contradicts `typeII_rayB2_mix_false_of_det`! -/
lemma rayB2_mixed_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m m1 r_m r_p : Bus} {UB U0 : CMatrix Qubit Qubit} {L_m L_p : CMatrix Qubit Path} {sgn_m sgn_p : ℂ}
    (hm1 : m1 ≠ m) (hrmp : r_m ≠ r_p)
    (hUBL : UBᴴ * UB = 1) (hU0R : U0 * U0ᴴ = 1)
    (hLm_det : (L_m * ctx.ω.matrix * L_mᴴ).det ≠ 0)
    (hsgn_m : sgn_m = 1 ∨ sgn_m = -1) (_hsgn_p : sgn_p = 1 ∨ sgn_p = -1)
    (hSuppCol : ∀ r : Bus, r ≠ r_m → r ≠ r_p → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hWm0 : ∀ a b c d, W ((c, d), r_m) ((a, b), m) = UB d 0 * L_m c (a, b))
    (hWm1 : ∀ a b c d, W ((c, d), r_m) ((a, b), m1) = sgn_m * (UB d 1 * (U0 * L_m) c (a, b)))
    (hWp0 : ∀ a b c d, W ((c, d), r_p) ((a, b), m) = UB d 0 * L_p c (a, b))
    (hWp1 : ∀ a b c d, W ((c, d), r_p) ((a, b), m1) = sgn_p * (UB d 1 * (U0 * L_p) c (a, b)))
    (hMono : IsMonomialCol g r_m) (hPair : IsTypeIIPairCol g r_p) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hgUnitR : g * gᴴ = 1 := (localLiftA_unitary g (ctx.hG_unit _ hg).1).1
  obtain ⟨l_m, A_m, hAmL, hAmR, hColGm⟩ := hMono
  obtain ⟨r'_p, k0, k1, s_p, t_p, z00, z10, z01, z11, hr'p, hk01,
    hz00, hz10, hz01, hz11, _, hColGp, hColGp', hRowGp, hRowGp'⟩ := hPair
  obtain ⟨hr'p_nem, hlm_k0, hlm_k1⟩ :=
    mono_pair_disjoint_rows_cols hrmp hk01 hAmL hz01 hz11 hColGm hColGp' hRowGp hRowGp'
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr'p hColGp hColGp' hRowGp hRowGp'
  have hSupp' : ∀ r : Bus, r ≠ l_m → r ≠ k0 → r ≠ k1 → mediatorBlock W' r m = 0 := by
    intro r h0 h1 h2
    ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
    by_cases hkm : k = r_m
    · subst hkm; rw [hColGm, if_neg h0, zero_mul]
    · by_cases hkp : k = r_p
      · subst hkp; rw [hColGp, if_neg h1, if_neg h2, mul_zero, zero_mul]
      · have hz := congrFun (congrFun (hSuppCol k hkm hkp).1 (a', d)) (a, b)
        change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
  -- Forward matter `ctx.hAnn W' (matUnit m m1) = 0`!
  have hAnn := (ctx.hAnn W' hW'mem (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hSub : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
      mediatorBlock W' l_m m * ctx.ω.matrix * (mediatorBlock W' l_m m1)ᴴ +
      (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 m1)ᴴ +
       mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 m1)ᴴ) := by
    have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
        ∑ r ∈ ({l_m, k0, k1} : Finset Bus), mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [hSupp' r hr.1 hr.2.1 hr.2.2, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, Finset.sum_insert (by simp [hlm_k0, hlm_k1]), Finset.sum_pair hk01]
  rw [hSub] at hAnn
  -- Evaluate `MonoA` block `l_m`!
  have hEm0 : ∀ a b c d, W' ((c, d), l_m) ((a, b), m) = UB d 0 * (A_m * L_m) c (a, b) := fun a b c d => by
    dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hAmR hColGm]
    simp_rw [hWm0]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hEm1 : ∀ a b c d, W' ((c, d), l_m) ((a, b), m1) = sgn_m * (UB d 1 * (A_m * (U0 * L_m)) c (a, b)) := fun a b c d => by
    dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hAmR hColGm]
    simp_rw [hWm1]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hMonoEval : ∀ c1 d1 c2 d2,
      (mediatorBlock W' l_m m * ctx.ω.matrix * (mediatorBlock W' l_m m1)ᴴ) (c1, d1) (c2, d2) =
      star sgn_m * (UB d1 0 * star (UB d2 1)) * (A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ) c1 c2 := by
    intro c1 d1 c2 d2
    conv_lhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hL : ∀ p2 : Path,
        (∑ p1 : Path, W' ((c1, d1), l_m) (p1, m) * ctx.ω.matrix p1 p2) * star (W' ((c2, d2), l_m) (p2, m1)) =
        star sgn_m * (UB d1 0 * star (UB d2 1)) *
          ((∑ p1 : Path, (A_m * L_m) c1 p1 * ctx.ω.matrix p1 p2) * star ((A_m * (U0 * L_m)) c2 p2)) := by
      intro ⟨a2, b2⟩; rw [hEm1, star_mul', star_mul']
      have hIn : ∑ p1 : Path, W' ((c1, d1), l_m) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
          UB d1 0 * ∑ p1 : Path, (A_m * L_m) c1 p1 * ctx.ω.matrix p1 (a2, b2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hEm0]; ring
      rw [hIn]; ring
    simp_rw [hL, ← Finset.mul_sum]
    congr 1
    have hM : A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ = (A_m * L_m) * ctx.ω.matrix * (A_m * (U0 * L_m))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hM]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- Evaluate `PairA` blocks `k0` and `k1`!
  have hPairEval : ∀ (k : Bus) (z : ℂ) (t : Qubit), ‖z‖ = 1 →
      (∀ a b c d, W' ((c, d), k) ((a, b), m) = uY s_p c * z * UB d 0 * ∑ a' : Qubit, star (uY t a') * L_p a' (a, b)) →
      (∀ a b c d, W' ((c, d), k) ((a, b), m1) = sgn_p * (uY s_p c * z * UB d 1 * ∑ a' : Qubit, star (uY t a') * (U0 * L_p) a' (a, b))) →
      ∃ α : ℂ, ∀ c1 d1 c2 d2,
        (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k m1)ᴴ) (c1, d1) (c2, d2) =
        (UB d1 0 * star (UB d2 1)) * (α * (uY s_p c1 * star (uY s_p c2))) := by
    intro k z t hz hE0 hE1
    let α : ℂ := star sgn_p * ∑ p2 : Path,
      (∑ p1 : Path, (∑ a' : Qubit, star (uY t a') * L_p a' p1) * ctx.ω.matrix p1 p2) *
      star (∑ a' : Qubit, star (uY t a') * (U0 * L_p) a' p2)
    refine ⟨α, fun c1 d1 c2 d2 => ?_⟩
    conv_lhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hL : ∀ p2 : Path,
        (∑ p1 : Path, W' ((c1, d1), k) (p1, m) * ctx.ω.matrix p1 p2) * star (W' ((c2, d2), k) (p2, m1)) =
        (z * star z) * (UB d1 0 * star (UB d2 1)) * (uY s_p c1 * star (uY s_p c2)) * star sgn_p *
          ((∑ p1 : Path, (∑ a' : Qubit, star (uY t a') * L_p a' p1) * ctx.ω.matrix p1 p2) *
           star (∑ a' : Qubit, star (uY t a') * (U0 * L_p) a' p2)) := by
      intro ⟨a2, b2⟩; rw [hE1, star_mul', star_mul', star_mul', star_mul']
      have hIn : ∑ p1 : Path, W' ((c1, d1), k) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
          (uY s_p c1 * z * UB d1 0) * ∑ p1 : Path, (∑ a' : Qubit, star (uY t a') * L_p a' p1) * ctx.ω.matrix p1 (a2, b2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hE0]; ring
      rw [hIn]; ring
    simp_rw [hL, norm_one_mul_star hz, one_mul, ← Finset.mul_sum]
    dsimp only [α]; ring
  have hEk0_0 : ∀ a b c d, W' ((c, d), k0) ((a, b), m) = uY s_p c * z00 * UB d 0 * ∑ a' : Qubit, star (uY t_p a') * L_p a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r'_p) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'_p hr'p_nem hr'p).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWp0]; simp only [Fin.sum_univ_two]; ring
  have hEk0_1 : ∀ a b c d, W' ((c, d), k0) ((a, b), m1) = sgn_p * (uY s_p c * z00 * UB d 1 * ∑ a' : Qubit, star (uY t_p a') * (U0 * L_p) a' (a, b)) := by
    intro a b c d; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r'_p) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'_p hr'p_nem hr'p).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWp1]; simp only [Fin.sum_univ_two]; ring
  have hEk1_0 : ∀ a b c d, W' ((c, d), k1) ((a, b), m) = uY s_p c * z10 * UB d 0 * ∑ a' : Qubit, star (uY (1 - t_p) a') * L_p a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r'_p) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'_p hr'p_nem hr'p).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWp0]; simp only [Fin.sum_univ_two]; ring
  have hEk1_1 : ∀ a b c d, W' ((c, d), k1) ((a, b), m1) = sgn_p * (uY s_p c * z10 * UB d 1 * ∑ a' : Qubit, star (uY (1 - t_p) a') * (U0 * L_p) a' (a, b)) := by
    intro a b c d; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r'_p) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'_p hr'p_nem hr'p).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWp1]; simp only [Fin.sum_univ_two]; ring
  obtain ⟨α0, hα0⟩ := hPairEval k0 z00 t_p hz00 hEk0_0 hEk0_1
  obtain ⟨α1, hα1⟩ := hPairEval k1 z10 (1 - t_p) hz10 hEk1_0 hEk1_1
  have hD1 : ∃ d1 : Qubit, UB d1 0 ≠ 0 := by
    by_contra hA; push_neg at hA
    have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
  have hD2 : ∃ d2 : Qubit, UB d2 1 ≠ 0 := by
    by_contra hA; push_neg at hA
    have h := congrFun (congrFun hUBL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
  obtain ⟨d1, hd1⟩ := hD1; obtain ⟨d2, hd2⟩ := hD2
  have hsgn_m_nz : star sgn_m ≠ 0 := by rcases hsgn_m with rfl | rfl <;> simp
  have hMatEq : A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ =
      (-(star sgn_m)⁻¹ * (α0 + α1)) • Matrix.vecMulVec (uY s_p) (star (uY s_p)) := by
    ext c1 c2
    have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply, hMonoEval, hα0, hα1] at hAt
    have hFac : (UB d1 0 * star (UB d2 1)) *
        (star sgn_m * (A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ) c1 c2 +
         (α0 + α1) * (uY s_p c1 * star (uY s_p c2))) = 0 := by linear_combination hAt
    have hZ := (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hd1 (star_ne_zero.mpr hd2))
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : star sgn_m * (A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ) c1 c2 =
        -((α0 + α1) * (uY s_p c1 * star (uY s_p c2))) := by linear_combination hZ
    calc (A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ) c1 c2
        = (star sgn_m)⁻¹ * (star sgn_m * (A_m * (L_m * ctx.ω.matrix * L_mᴴ * U0ᴴ) * A_mᴴ) c1 c2) := by
          rw [inv_mul_cancel_left₀ hsgn_m_nz]
      _ = (star sgn_m)⁻¹ * -((α0 + α1) * (uY s_p c1 * star (uY s_p c2))) := by rw [h1]
      _ = -(star sgn_m)⁻¹ * (α0 + α1) * (uY s_p c1 * star (uY s_p c2)) := by ring
  exact typeII_rayB2_mix_false_of_det hAmR hU0R hLm_det hMatEq

/-- **Shared `PairA` Kill on `ColRayB2` (`rayB2_shared_pairA_false`):**
If rows `{r0, r1}` of `ColRayB2 W m` share a `PairA` `{r0, r1} → {k0, k'0}` in `g`,
`rayB2_pairA_adj_matter_false` yields `False` immediately! -/
lemma rayB2_shared_pairA_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m m1 r0 r1 : Bus} {UB U0 : CMatrix Qubit Qubit} {L00 L10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (hr01 : r0 ≠ r1)
    (hUBL : UBᴴ * UB = 1) (hU0L : U0ᴴ * U0 = 1) (hNoY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2)
    (hL00 : L00 * L00ᴴ = 1) (hLorth : L00 * L10ᴴ = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UB d 0 * L00 c (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UB d 1 * (U0 * L00) c (a, b))
    (hW10 : ∀ a b c d, W ((c, d), r1) ((a, b), m) = UB d 0 * L10 c (a, b))
    (hW11 : ∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UB d 1 * (U0 * L10) c (a, b)))
    {k0 k'0 : Bus} {s0 t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hk0 : k0 ≠ k'0) (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r1) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r1)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r1) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk0 hr01.symm hColG0 hColG0' hRowG0 hRowG0'
  have hLL : ∀ i j : Qubit, ∑ p : Path, L00 i p * star (L00 j p) = if i = j then 1 else 0 := fun i j => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hL00 i) j
  have hL01 : ∀ i j : Qubit, ∑ p : Path, L00 i p * star (L10 j p) = 0 := fun i j => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hLorth i) j
  have hL10_0 : ∀ i j : Qubit, ∑ p : Path, L10 i p * star (L00 j p) = 0 := fun i j => by
    have h := congrArg star (congrFun (congrFun hLorth j) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, star_sum,
      star_mul', star_star, star_zero] at h
    simpa [mul_comm] using h
  have hLU0 : ∀ i j : Qubit, ∑ p : Path, L00 i p * star ((U0 * L00) j p) = star (U0 j i) := fun i j => by
    have h : (L00 * (U0 * L00)ᴴ) i j = star (U0 j i) := by
      calc (L00 * (U0 * L00)ᴴ) i j = ((L00 * L00ᴴ) * U0ᴴ) i j := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U0ᴴ i j := by rw [hL00, Matrix.one_mul]
        _ = star (U0 j i) := rfl
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
  have hLU1 : ∀ i j : Qubit, ∑ p : Path, L00 i p * star ((U0 * L10) j p) = 0 := fun i j => by
    have h : (L00 * (U0 * L10)ᴴ) i j = 0 := by
      calc (L00 * (U0 * L10)ᴴ) i j = ((L00 * L10ᴴ) * U0ᴴ) i j := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hLorth, Matrix.zero_mul]; rfl
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
  have hUL0 : ∀ i j : Qubit, ∑ p : Path, (U0 * L00) i p * star (L00 j p) = U0 i j := fun i j => by
    have h : ((U0 * L00) * L00ᴴ) i j = U0 i j := by rw [Matrix.mul_assoc, hL00, Matrix.mul_one]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hUL1 : ∀ i j : Qubit, ∑ p : Path, (U0 * L10) i p * star (L00 j p) = 0 := fun i j => by
    have hL10H : L10 * L00ᴴ = 0 := by have h := congrArg Matrix.conjTranspose hLorth; simpa [Matrix.conjTranspose_mul] using h
    have h : ((U0 * L10) * L00ᴴ) i j = 0 := by rw [Matrix.mul_assoc, hL10H, Matrix.mul_zero]; rfl
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  refine rayB2_pairA_adj_matter_false data hW'adj hk0 hm1.symm (s_out := s0) (t_in := t0)
    hz00 hz10 (sgn := 1) (by simp) (L00 := L00) hUBL hU0L hNoY ?_ ?_ ?_ ?_ ?_
  · intro q hqm hqm1
    have hZ : mediatorBlock W' k0 q = 0 := by
      ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), k0) ((a, b), q) = 0; rw [hK0]
      have hz0 : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
      have hz1 : ∀ a', W ((a', d), r1) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hSuppRow q hqm hqm1).2 (a', d)) (a, b)
      simp [hz0, hz1]
    rw [hZ, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · intro i c d
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hE : ∀ p : Path, L00 i p * star (W' ((c, d), k0) (p, m)) =
        star (uY s0 c) * star z00 * star (UB d 0) * (∑ a' : Qubit, uY t0 a' * (L00 i p * star (L00 a' p))) +
        star (uY (1 - s0) c) * star z01 * star (UB d 0) * (∑ a' : Qubit, uY t0 a' * (L00 i p * star (L10 a' p))) := by
      intro ⟨a, b⟩; dsimp only [W']; rw [hK0]; simp_rw [hW00, hW10]
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    simp_rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (f := fun p a' => uY t0 a' * (L00 i p * star (L10 a' p)))]
    simp_rw [← Finset.mul_sum, hLL, hL01, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]
    simp only [Fin.sum_univ_two]
    rcases qubit_cases i with rfl | rfl <;> simp [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] <;> ring
  · intro c d j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hE : ∀ p : Path, W' ((c, d), k'0) (p, m) * star (L00 j p) =
        uY s0 c * z10 * UB d 0 * (∑ a' : Qubit, star (uY (1 - t0) a') * (L00 a' p * star (L00 j p))) +
        uY (1 - s0) c * z11 * UB d 0 * (∑ a' : Qubit, star (uY (1 - t0) a') * (L10 a' p * star (L00 j p))) := by
      intro ⟨a, b⟩; dsimp only [W']; rw [hK1]; simp_rw [hW00, hW10]; simp only [Fin.sum_univ_two]; ring
    simp_rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (f := fun p a' => star (uY (1 - t0) a') * (L10 a' p * star (L00 j p)))]
    simp_rw [← Finset.mul_sum, hLL, hL10_0, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]
    simp only [Fin.sum_univ_two]
    rcases qubit_cases j with rfl | rfl <;> simp [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] <;> ring
  · intro i c d
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hE : ∀ p : Path, L00 i p * star (W' ((c, d), k0) (p, m1)) =
        star (uY s0 c) * star z00 * star (UB d 1) * (∑ a' : Qubit, uY t0 a' * (L00 i p * star ((U0 * L00) a' p))) -
        star (uY (1 - s0) c) * star z01 * star (UB d 1) * (∑ a' : Qubit, uY t0 a' * (L00 i p * star ((U0 * L10) a' p))) := by
      intro ⟨a, b⟩; dsimp only [W']; rw [hK0]; simp_rw [hW01, hW11]
      simp only [Fin.sum_univ_two, star_add, star_neg, star_mul', star_star]; ring
    simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (f := fun p a' => uY t0 a' * (L00 i p * star ((U0 * L10) a' p)))]
    simp_rw [← Finset.mul_sum, hLU0, hLU1, mul_zero, Finset.sum_const_zero, mul_zero, sub_zero]
    simp only [Fin.sum_univ_two, star_one, one_mul]; ring
  · intro c d j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hE : ∀ p : Path, W' ((c, d), k'0) (p, m1) * star (L00 j p) =
        uY s0 c * z10 * UB d 1 * (∑ a' : Qubit, star (uY (1 - t0) a') * ((U0 * L00) a' p * star (L00 j p))) -
        uY (1 - s0) c * z11 * UB d 1 * (∑ a' : Qubit, star (uY (1 - t0) a') * ((U0 * L10) a' p * star (L00 j p))) := by
      intro ⟨a, b⟩; dsimp only [W']; rw [hK1]; simp_rw [hW01, hW11]; simp only [Fin.sum_univ_two]; ring
    simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (f := fun p a' => star (uY (1 - t0) a') * ((U0 * L10) a' p * star (L00 j p)))]
    simp_rw [← Finset.mul_sum, hUL0, hUL1, mul_zero, Finset.sum_const_zero, mul_zero, sub_zero]
    simp only [Fin.sum_univ_two, one_mul]; ring

/-! ### Part 5D: `L6-Master` Step 2 (`U0` is `uY`-Diagonal Under Both Disjoint `PairA`) -/

/-- **Universal `L6-Master` Step 2 (`rayB2_disjoint_pairA_uY_diag`):**
When BOTH rows `r0, r1` of `ColRayB2 W m` have disjoint `PairA` in `g`, `U0` MUST be `uY`-diagonal! -/
lemma rayB2_disjoint_pairA_uY_diag
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m m1 r0 r1 : Bus} {UB U0 : CMatrix Qubit Qubit} {L00 L10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (hr01 : r0 ≠ r1)
    (hUBL : UBᴴ * UB = 1) (hU0L : U0ᴴ * U0 = 1) (hNoY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2)
    (hL00 : L00 * L00ᴴ = 1) (hL10 : L10 * L10ᴴ = 1) (hLorth : L00 * L10ᴴ = 0)
    (hSuppCol : ∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UB d 0 * L00 c (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UB d 1 * (U0 * L00) c (a, b))
    (hW10 : ∀ a b c d, W ((c, d), r1) ((a, b), m) = UB d 0 * L10 c (a, b))
    (hW11 : ∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UB d 1 * (U0 * L10) c (a, b)))
    {r'0 k0 k'0 r'1 k1 k'1 : Bus} {s0 t0 s1 t1 : Qubit}
    {z00 z10 z01 z11 w00 w10 w01 w11 : ℂ}
    (hr'0 : r'0 ≠ r0) (hr'0_ne1 : r'0 ≠ r1) (hk0 : k0 ≠ k'0)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hzOrth : z00 * star z01 + z10 * star z11 = 0)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hr'1 : r'1 ≠ r1) (hk1 : k1 ≠ k'1)
    (hw00 : ‖w00‖ = 1) (hw10 : ‖w10‖ = 1) (hw01 : ‖w01‖ = 1) (hw11 : ‖w11‖ = 1)
    (hwOrth : w00 * star w01 + w10 * star w11 = 0)
    (hColG1 : ∀ a c r, g (c, r) (a, r1) =
      uY s1 c * (if r = k1 then w00 * star (uY t1 a) else if r = k'1 then w10 * star (uY (1 - t1) a) else 0))
    (hColG1' : ∀ a c r, g (c, r) (a, r'1) =
      uY (1 - s1) c * (if r = k1 then w01 * star (uY t1 a) else if r = k'1 then w11 * star (uY (1 - t1) a) else 0))
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1)
    (hRowG1' : ∀ a c i', g (c, k'1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1) :
    (uYMatᴴ * U0 * uYMat) 0 1 = 0 ∧ (uYMatᴴ * U0 * uYMat) 1 0 = 0 := by
  by_cases hScal : ∃ γ : ℂ, U0 = γ • (1 : CMatrix Qubit Qubit)
  · obtain ⟨γ, rfl⟩ := hScal
    obtain ⟨huL, _⟩ := uYMat_unitary
    have h1 : uYMatᴴ * (γ • (1 : CMatrix Qubit Qubit)) * uYMat = γ • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, huL]
    rw [h1]; simp
  push_neg at hScal
  set W' : JointMat := localLiftA g * W
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  obtain ⟨hr'1_ne0, hr'0_ner'1, hk0_k1, hk0_k'1, hk'0_k1, hk'0_k'1⟩ :=
    pair_pair_disjoint_rows_cols hr01 hr'0_ne1 hk1 hz01 hw00 hw10 hw01
      hColG0 hColG0' hRowG0 hRowG0' hColG1 hColG1'
  -- Step 1: Apply `rayB2_disjoint_pairA_partner` to `r0`!
  obtain ⟨n0, n0', r''0, UB', U'0, W0, L'00, L'10, sgn', c0, c1, c0', c1',
    hn0_m, hn0_m1, hn0'_m, hn0'_m1, hn0', hr''0, hUB'L, _hUB'R, hU'0L, _hU'0R, _hNoY',
    hW0L, hW0R, hL'00, hL'10, hL'orth, hL'00_eq, hsgn', hc0, hc1, hc0', hc1',
    _hSuppColN', hSuppRowN', hW'0n0, hW'0n0', hW'1n0, hW'1n0', hEqK0'⟩ :=
    rayB2_disjoint_pairA_partner data hKer hW hAuto hg hm1 hr01 hUBL hU0L hNoY
      hL00 hL10 hLorth hSuppCol hSuppRow hW00 hW01 hr'0 hr'0_ne1 hk0 hz00 hz10 hz01 hz11 hzOrth
      hColG0 hColG0' hRowG0 hRowG0'
  obtain ⟨hK0, hK'0⟩ := localLiftA_mul_row_pair g W hk0 hr'0 hColG0 hColG0' hRowG0 hRowG0'
  obtain ⟨hK1, hK'1⟩ := localLiftA_mul_row_pair g W hk1 hr'1 hColG1 hColG1' hRowG1 hRowG1'
  -- Compute nonzero weights `d0, d1` on `{m, m1}` via `typeII_M01_quad_re_pos`!
  have hDnz : ∀ (U : CMatrix Qubit Qubit), Uᴴ * U = 1 → ∀ (sA sB j : Qubit),
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY sA c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY sB c2 * U d2 j) ≠ 0 := by
    intro U hUL sA sB j
    let v : Qubit → ℂ := fun d => U d j
    have hv_nz : v ≠ 0 := fun h0 => by
      have h := congrFun (congrFun hUL j) j
      have hE : ∀ d, U d j = 0 := fun d => congrFun h0 d
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hE] at h
    have hPos := typeII_M01_quad_re_pos data sA sB hv_nz
    have hEq : (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY sA c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY sB c2 * U d2 j) =
        star v ⬝ᵥ (omegaBlockB ctx.ω.matrix sA sB).mulVec v := by
      simp only [v, dotProduct, Matrix.mulVec, omegaBlockB, Matrix.of_apply, Pi.star_apply,
        Fin.sum_univ_two]; ring
    rw [hEq]; intro hZ; rw [hZ, Complex.zero_re] at hPos; linarith
  let d0 : ℂ := ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
    star (uY s0 c1) * star (UB d1 0) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s1 c2 * UB d2 0
  let d1 : ℂ := ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
    star (uY s0 c1) * star (UB d1 1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s1 c2 * UB d2 1
  have hd0_nz : d0 ≠ 0 := hDnz UB hUBL s0 s1 0
  have hd1_nz : d1 ≠ 0 := hDnz UB hUBL s0 s1 1
  -- Helper: evaluate `L00 * (W'_{ka, q})ᴴ * ω * W'_{kb, q} * L10ᴴ` for a factorized column `q`!
  have hCrossEval : ∀ (ka kb q : Bus) (sA sB u v : Qubit) (za wb sgnA sgnB dVal : ℂ)
      (U_B : CMatrix Qubit Qubit) (jb : Qubit) (LA LB : CMatrix Qubit Path) (UA_m UB_m : CMatrix Qubit Qubit),
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY sA c1) * star (U_B d1 jb) * ctx.ω.matrix (c1, d1) (c2, d2) * uY sB c2 * U_B d2 jb = dVal) →
      (∀ i j, ∑ p : Path, L00 i p * star (LA j p) = star (UA_m j i)) →
      (∀ i j, ∑ p : Path, LB i p * star (L10 j p) = UB_m i j) →
      (∀ a b c d, W' ((c, d), ka) ((a, b), q) = sgnA * (uY sA c * za * U_B d jb * ∑ a' : Qubit, star (uY u a') * LA a' (a, b))) →
      (∀ a b c d, W' ((c, d), kb) ((a, b), q) = sgnB * (uY sB c * wb * U_B d jb * ∑ a' : Qubit, star (uY v a') * LB a' (a, b))) →
      L00 * (mediatorBlock W' ka q)ᴴ * ctx.ω.matrix * mediatorBlock W' kb q * L10ᴴ =
        (star sgnA * sgnB * star za * wb * dVal) • (UA_mᴴ * Matrix.vecMulVec (uY u) (star (uY v)) * UB_m) := by
    intro ka kb q sA sB u v za wb sgnA sgnB dVal U_B jb LA LB UA_m UB_m hdEq hLA hLB hEa hEb
    ext i j
    have hLmat : ∀ c1 d1, (L00 * (mediatorBlock W' ka q)ᴴ) i (c1, d1) =
        star sgnA * star (uY sA c1) * star za * star (U_B d1 jb) * ∑ a' : Qubit, star (UA_m a' i) * uY u a' := by
      intro c1 d1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, L00 i p * star (W' ((c1, d1), ka) (p, q)) =
          star sgnA * star (uY sA c1) * star za * star (U_B d1 jb) *
            ∑ a' : Qubit, uY u a' * (L00 i p * star (LA a' p)) := by
        intro ⟨a, b⟩; rw [hEa]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hLA]
      simp only [Fin.sum_univ_two]; ring
    have hRmat : ∀ c2 d2, (mediatorBlock W' kb q * L10ᴴ) (c2, d2) j =
        sgnB * uY sB c2 * wb * U_B d2 jb * ∑ a' : Qubit, star (uY v a') * UB_m a' j := by
      intro c2 d2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, W' ((c2, d2), kb) (p, q) * star (L10 j p) =
          sgnB * uY sB c2 * wb * U_B d2 jb *
            ∑ a' : Qubit, star (uY v a') * (LB a' p * star (L10 j p)) := by
        intro ⟨a, b⟩; rw [hEb]; simp only [Fin.sum_univ_two]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hLB]
    have hAss : (L00 * (mediatorBlock W' ka q)ᴴ * ctx.ω.matrix * mediatorBlock W' kb q * L10ᴴ) i j =
        ∑ p1 : Path, ∑ p2 : Path, (L00 * (mediatorBlock W' ka q)ᴴ) i p1 * ctx.ω.matrix p1 p2 *
          (mediatorBlock W' kb q * L10ᴴ) p2 j := by
      have hG : L00 * (mediatorBlock W' ka q)ᴴ * ctx.ω.matrix * mediatorBlock W' kb q * L10ᴴ =
          ((L00 * (mediatorBlock W' ka q)ᴴ) * ctx.ω.matrix) * (mediatorBlock W' kb q * L10ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hG]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hAss, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hLmat, hRmat]
    have hFac :
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          (star sgnA * star (uY sA c1) * star za * star (U_B d1 jb) * ∑ a' : Qubit, star (UA_m a' i) * uY u a') *
            ctx.ω.matrix (c1, d1) (c2, d2) *
            (sgnB * uY sB c2 * wb * U_B d2 jb * ∑ a' : Qubit, star (uY v a') * UB_m a' j) =
        (star sgnA * sgnB * star za * wb) *
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
            star (uY sA c1) * star (U_B d1 jb) * ctx.ω.matrix (c1, d1) (c2, d2) * uY sB c2 * U_B d2 jb) *
          ((∑ a' : Qubit, star (UA_m a' i) * uY u a') * (∑ a' : Qubit, star (uY v a') * UB_m a' j)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hFac, hdEq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two]; ring
  -- Index the 4 cross pairs `(a, b) ∈ Qubit × Qubit`!
  let kA : Qubit → Bus := fun a => if a = 0 then k0 else k'0
  let kB : Qubit → Bus := fun b => if b = 0 then k1 else k'1
  let uA : Qubit → Qubit := fun a => if a = 0 then t0 else 1 - t0
  let vB : Qubit → Qubit := fun b => if b = 0 then t1 else 1 - t1
  let zA : Qubit → ℂ := fun a => if a = 0 then z00 else z10
  let zA' : Qubit → ℂ := fun a => if a = 0 then z01 else z11
  let wB : Qubit → ℂ := fun b => if b = 0 then w00 else w10
  let wB' : Qubit → ℂ := fun b => if b = 0 then w01 else w11
  have hkAB_ne : ∀ a b : Qubit, kA a ≠ kB b := fun a b => by
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [kA, kB, hk0_k1, hk0_k'1, hk'0_k1, hk'0_k'1]
  have hKA_eq : ∀ (a : Qubit) c d x y q, W' ((c, d), kA a) ((x, y), q) =
      uY s0 c * zA a * (∑ a' : Qubit, star (uY (uA a) a') * W ((a', d), r0) ((x, y), q)) +
      uY (1 - s0) c * zA' a * (∑ a' : Qubit, star (uY (uA a) a') * W ((a', d), r'0) ((x, y), q)) := by
    intro a c d x y q; rcases qubit_cases a with rfl | rfl
    · simpa [kA, zA, zA', uA, W'] using hK0 c d x y q
    · simpa [kA, zA, zA', uA, W'] using hK'0 c d x y q
  have hKB_eq : ∀ (b : Qubit) c d x y q, W' ((c, d), kB b) ((x, y), q) =
      uY s1 c * wB b * (∑ a' : Qubit, star (uY (vB b) a') * W ((a', d), r1) ((x, y), q)) +
      uY (1 - s1) c * wB' b * (∑ a' : Qubit, star (uY (vB b) a') * W ((a', d), r'1) ((x, y), q)) := by
    intro b c d x y q; rcases qubit_cases b with rfl | rfl
    · simpa [kB, wB, wB', vB, W'] using hK1 c d x y q
    · simpa [kB, wB, wB', vB, W'] using hK'1 c d x y q
  -- Useful coisometry contractions for `L00, L10, U0 * L00, U0 * L10`!
  have hL00_1 : ∀ i j, ∑ p : Path, L00 i p * star (L00 j p) = star ((1 : CMatrix Qubit Qubit) j i) := fun i j => by
    have h := congrFun (congrFun hL00 i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using h
  have hL10_1 : ∀ i j, ∑ p : Path, L10 i p * star (L10 j p) = (1 : CMatrix Qubit Qubit) i j := fun i j => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hL10 i) j
  have hL00_U0 : ∀ i j, ∑ p : Path, L00 i p * star ((U0 * L00) j p) = star (U0 j i) := fun i j => by
    have h : (L00 * (U0 * L00)ᴴ) i j = star (U0 j i) := by
      calc (L00 * (U0 * L00)ᴴ) i j = ((L00 * L00ᴴ) * U0ᴴ) i j := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U0ᴴ i j := by rw [hL00, Matrix.one_mul]
        _ = star (U0 j i) := rfl
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
  have hL10_U0 : ∀ i j, ∑ p : Path, (U0 * L10) i p * star (L10 j p) = U0 i j := fun i j => by
    have h : ((U0 * L10) * L10ᴴ) i j = U0 i j := by rw [Matrix.mul_assoc, hL10, Matrix.mul_one]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hTermM_ab : ∀ a b : Qubit,
      L00 * (mediatorBlock W' (kA a) m)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m * L10ᴴ +
      L00 * (mediatorBlock W' (kA a) m1)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m1 * L10ᴴ =
      (star (zA a) * wB b) •
        (d0 • Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) -
         d1 • (U0ᴴ * Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) * U0)) := by
    intro a b
    have hTm := hCrossEval (kA a) (kB b) m s0 s1 (uA a) (vB b) (zA a) (wB b) 1 1 d0 UB 0 L00 L10 1 1
      rfl hL00_1 hL10_1
      (fun x y c d => by
        rw [one_mul, hKA_eq]
        have hz : ∀ a', W ((a', d), r'0) ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring)
      (fun x y c d => by
        rw [one_mul, hKB_eq]
        have hz : ∀ a', W ((a', d), r'1) ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW10]; simp only [Fin.sum_univ_two]; ring)
    have hTm1 := hCrossEval (kA a) (kB b) m1 s0 s1 (uA a) (vB b) (zA a) (wB b) 1 (-1) d1 UB 1 (U0 * L00) (U0 * L10) U0 U0
      rfl hL00_U0 hL10_U0
      (fun x y c d => by
        rw [one_mul, hKA_eq]
        have hz : ∀ a', W ((a', d), r'0) ((x, y), m1) = 0 := fun a' =>
          congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW01]; simp only [Fin.sum_univ_two]; ring)
      (fun x y c d => by
        rw [hKB_eq]
        have hz : ∀ a', W ((a', d), r'1) ((x, y), m1) = 0 := fun a' =>
          congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW11]; simp only [Fin.sum_univ_two]; ring)
    rw [hTm, hTm1]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, star_one, one_mul, mul_neg, neg_mul,
      neg_smul, sub_eq_add_neg]
    module
  have hAdjAB : ∀ a b : Qubit,
      ∑ q : Bus, L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ = 0 := by
    intro a b
    have hAnn := (ctx.hAnn W'ᴴ hW'adj (matUnit (kA a) (kB b)) (data.hB1 _ _ (hkAB_ne a b))).1
    rw [partialTraceRight_mul_matUnit] at hAnn
    have hBlk : ∀ r q, mediatorBlock W'ᴴ q r = (mediatorBlock W' r q)ᴴ := fun _ _ => by ext p1 p2; rfl
    have h1 := congrArg (fun M => L00 * M * L10ᴴ) hAnn
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sum, Matrix.sum_mul] at h1
    convert h1 using 2 with q
    simp only [hBlk, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- Split into Case A (`r'1 ≠ r''0`, different `RayB2` blocks) vs Case B (`r'1 = r''0`, SAME `RayB2` block)!
  by_cases hSameBlk : r'1 = r''0
  · -- **Case B (`r'1 = r''0`):** `{r'0, r'1}` are the two rows of `ColRayB2 W n0`!
    subst hSameBlk
    -- Immediately `L'10 = W1 * L10` (`W1 := L'10 * L10ᴴ ∈ U(2)`)!
    have hL'10_L00 : L'10 * L00ᴴ = 0 := by
      have hL10_0 : L'10 * L'00ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hL'orth; simpa [Matrix.conjTranspose_mul] using h
      calc L'10 * L00ᴴ = L'10 * ((W0ᴴ * W0) * L00)ᴴ := by rw [hW0L, Matrix.one_mul]
        _ = (L'10 * (W0 * L00)ᴴ) * W0 := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (L'10 * L'00ᴴ) * W0 := by rw [← hL'00_eq]
        _ = 0 := by rw [hL10_0, Matrix.zero_mul]
    have hCompL := coisom_pair_complete hL00 hL10 hLorth
    let W1 : CMatrix Qubit Qubit := L'10 * L10ᴴ
    have hL'10_eq : L'10 = W1 * L10 := by
      calc L'10 = L'10 * (L00ᴴ * L00 + L10ᴴ * L10) := by rw [hCompL, Matrix.mul_one]
        _ = (L'10 * L00ᴴ) * L00 + (L'10 * L10ᴴ) * L10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = W1 * L10 := by rw [hL'10_L00, Matrix.zero_mul, zero_add]
    have hW1R : W1 * W1ᴴ = 1 := by
      calc W1 * W1ᴴ = L'10 * (L10ᴴ * L10) * L'10ᴴ := by
            simp only [W1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = L'10 * (L00ᴴ * L00 + L10ᴴ * L10) * L'10ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            have h0 : L'10 * (L00ᴴ * L00) * L'10ᴴ = 0 := by
              calc L'10 * (L00ᴴ * L00) * L'10ᴴ = (L'10 * L00ᴴ) * (L00 * L'10ᴴ) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hL'10_L00, Matrix.zero_mul]
            rw [h0, zero_add]
        _ = 1 := by rw [hCompL, Matrix.mul_one, hL'10]
    have hW1L : W1ᴴ * W1 = 1 := mul_eq_one_comm.mp hW1R
    -- Compute nonzero partner weights `d0', d1'` on `{n0, n0'}`!
    let d0' : ℂ := ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uY (1 - s0) c1) * star (UB' d1 0) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s1) c2 * UB' d2 0
    let d1' : ℂ := ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uY (1 - s0) c1) * star (UB' d1 1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s1) c2 * UB' d2 1
    have hd0'_nz : d0' ≠ 0 := hDnz UB' hUB'L (1 - s0) (1 - s1) 0
    have hd1'_nz : d1' ≠ 0 := hDnz UB' hUB'L (1 - s0) (1 - s1) 1
    have hL00_W0 : ∀ i j, ∑ p : Path, L00 i p * star (L'00 j p) = star (W0 j i) := fun i j => by
      have h : (L00 * L'00ᴴ) i j = star (W0 j i) := by
        rw [hL'00_eq, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hL00, Matrix.one_mul]; rfl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hL10_W1 : ∀ i j, ∑ p : Path, L'10 i p * star (L10 j p) = W1 i j := fun i j => by
      have h : (L'10 * L10ᴴ) i j = W1 i j := rfl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hL00_UW0 : ∀ i j, ∑ p : Path, L00 i p * star ((U'0 * L'00) j p) = star ((U'0 * W0) j i) := fun i j => by
      have h : (L00 * (U'0 * L'00)ᴴ) i j = star ((U'0 * W0) j i) := by
        rw [hL'00_eq, ← Matrix.mul_assoc, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hL00, Matrix.one_mul]; rfl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
    have hL10_UW1 : ∀ i j, ∑ p : Path, (U'0 * L'10) i p * star (L10 j p) = (U'0 * W1) i j := fun i j => by
      have h : ((U'0 * L'10) * L10ᴴ) i j = (U'0 * W1) i j := by rw [Matrix.mul_assoc]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hsgn'_mul : star sgn' * (-sgn') = -1 := by rcases hsgn' with rfl | rfl <;> simp
    -- Evaluate partner sum on `{n0, n0'}` for every `(a, b)`!
    have hTermN_ab : ∀ a b : Qubit,
        L00 * (mediatorBlock W' (kA a) n0)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) n0 * L10ᴴ +
        L00 * (mediatorBlock W' (kA a) n0')ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) n0' * L10ᴴ =
        (star (zA' a) * wB' b) •
          (d0' • (W0ᴴ * Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) * W1) -
           d1' • ((U'0 * W0)ᴴ * Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) * (U'0 * W1))) := by
      intro a b
      have hTn0 := hCrossEval (kA a) (kB b) n0 (1 - s0) (1 - s1) (uA a) (vB b) (zA' a) (wB' b) 1 1 d0' UB' 0 L'00 L'10 W0 W1
        rfl hL00_W0 hL10_W1
        (fun x y c d => by
          rw [one_mul, hKA_eq]
          have hz : ∀ a', W ((a', d), r0) ((x, y), n0) = 0 := fun a' =>
            congrFun (congrFun (hSuppRow n0 hn0_m hn0_m1).1 (a', d)) (x, y)
          simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hW'0n0]; simp only [Fin.sum_univ_two]; ring)
        (fun x y c d => by
          rw [one_mul, hKB_eq]
          have hz : ∀ a', W ((a', d), r1) ((x, y), n0) = 0 := fun a' =>
            congrFun (congrFun (hSuppRow n0 hn0_m hn0_m1).2 (a', d)) (x, y)
          simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hW'1n0]; simp only [Fin.sum_univ_two]; ring)
      have hTn0' := hCrossEval (kA a) (kB b) n0' (1 - s0) (1 - s1) (uA a) (vB b) (zA' a) (wB' b) sgn' (-sgn') d1' UB' 1
        (U'0 * L'00) (U'0 * L'10) (U'0 * W0) (U'0 * W1) rfl hL00_UW0 hL10_UW1
        (fun x y c d => by
          rw [hKA_eq]
          have hz : ∀ a', W ((a', d), r0) ((x, y), n0') = 0 := fun a' =>
            congrFun (congrFun (hSuppRow n0' hn0'_m hn0'_m1).1 (a', d)) (x, y)
          simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hW'0n0']; simp only [Fin.sum_univ_two]; ring)
        (fun x y c d => by
          rw [hKB_eq]
          have hz : ∀ a', W ((a', d), r1) ((x, y), n0') = 0 := fun a' =>
            congrFun (congrFun (hSuppRow n0' hn0'_m hn0'_m1).2 (a', d)) (x, y)
          simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hW'1n0']; simp only [Fin.sum_univ_two]; ring)
      rw [hTn0, hTn0', hsgn'_mul]
      simp only [star_one, one_mul, neg_mul, neg_smul, sub_eq_add_neg]
      module
    -- Build the universal superoperator equation on `M_2(ℂ)`!
    let Q0 : CMatrix Qubit Qubit := pauliOp 2 * W0
    let Q1 : CMatrix Qubit Qubit := pauliOp 2 * U'0 * W0
    let Q0' : CMatrix Qubit Qubit := pauliOp 2 * W1
    let Q1' : CMatrix Qubit Qubit := pauliOp 2 * U'0 * W1
    have hY_unit : (pauliOp 2)ᴴ * pauliOp 2 = 1 := by
      ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
        simp [pauliOp, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hY_uY : ∀ s : Qubit, (pauliOp 2).mulVec (uY s) = (if s = 0 then (1 : ℂ) else -1) • uY s := by
      intro s; ext c
      rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases c with rfl | rfl <;>
        simp [pauliOp, pauliY, uY, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq]
    have hY_outer : ∀ u v : Qubit,
        (pauliOp 2)ᴴ * Matrix.vecMulVec (uY u) (star (uY v)) * pauliOp 2 =
        ((if u = 0 then (1 : ℂ) else -1) * (if v = 0 then (1 : ℂ) else -1)) • Matrix.vecMulVec (uY u) (star (uY v)) := by
      intro u v
      have hYh : (pauliOp 2)ᴴ = pauliOp 2 := by
        ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
          simp [pauliOp, pauliY, Matrix.conjTranspose_apply]
      rw [hYh]
      ext c1 c2
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
      have hL : ∑ a1 : Qubit, pauliOp 2 c1 a1 * uY u a1 = (if u = 0 then (1 : ℂ) else -1) * uY u c1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (hY_uY u) c1
      have hR : ∑ a2 : Qubit, star (uY v a2) * pauliOp 2 a2 c2 = (if v = 0 then (1 : ℂ) else -1) * star (uY v c2) := by
        have h1 := congrArg star (congrFun (hY_uY v) c2)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul'] at h1
        have hS : star (if v = 0 then (1 : ℂ) else -1) = (if v = 0 then (1 : ℂ) else -1) := by
          rcases qubit_cases v with rfl | rfl <;> simp
        rw [hS] at h1
        have hYsym : ∀ a2, star (pauliOp 2 c2 a2) = pauliOp 2 a2 c2 := fun a2 =>
          congrFun (congrFun hYh a2) c2
        calc ∑ a2 : Qubit, star (uY v a2) * pauliOp 2 a2 c2
            = ∑ a2 : Qubit, star (uY v a2) * star (pauliOp 2 c2 a2) := by simp_rw [hYsym]
          _ = (if v = 0 then (1 : ℂ) else -1) * star (uY v c2) := by simpa [Fin.sum_univ_two, mul_comm] using h1
      have hFac : ∑ a2 : Qubit, (∑ a1 : Qubit, pauliOp 2 c1 a1 * (uY u a1 * star (uY v a2))) * pauliOp 2 a2 c2 =
          (∑ a1 : Qubit, pauliOp 2 c1 a1 * uY u a1) * (∑ a2 : Qubit, star (uY v a2) * pauliOp 2 a2 c2) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hFac, hL, hR]; ring
    let σt0 : ℂ := if t0 = 0 then 1 else -1
    let σt1 : ℂ := if t1 = 0 then 1 else -1
    let φ : ℂ := (σt0 * σt1) * (star z01 * z00) * (w01 * star w00)
    have hφ_nz : φ ≠ 0 := by
      have hσ0 : σt0 ≠ 0 := by dsimp only [σt0]; rcases qubit_cases t0 with rfl | rfl <;> norm_num
      have hσ1 : σt1 ≠ 0 := by dsimp only [σt1]; rcases qubit_cases t1 with rfl | rfl <;> norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hσ1)
        (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz01)) (norm_one_ne_zero hz00)))
        (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (norm_one_ne_zero hw00)))
    have hPhaseRatio : ∀ a b : Qubit,
        star (zA' a) * wB' b =
        (star (zA a) * wB b) * φ * ((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) := by
      have hZ_rel : star z11 * z10 = -(star z01 * z00) := by
        have h1 := congrArg (fun x => star x) hzOrth
        simp only [star_add, star_mul', star_star, star_zero] at h1
        -- `star z00 * z01 + star z10 * z11 = 0`, wait: `star (z00 * star z01) = z01 * star z00`!
        have h2 : z00 * z10 * (z01 * star z00 + z11 * star z10) = 0 := by
          have : z01 * star z00 + z11 * star z10 = 0 := by linear_combination h1
          rw [this, mul_zero]
        -- Even simpler: multiply `hzOrth` by `star z00 * star z10`? Wait: `star z00 * z00 = 1`!
        have h3 : star z00 * star z10 * (z00 * star z01 + z10 * star z11) = 0 := by rw [hzOrth, mul_zero]
        have h4 : (z00 * star z00) * (star z10 * star z01) + (z10 * star z10) * (star z00 * star z11) = 0 := by
          linear_combination h3
        rw [norm_one_mul_star hz00, norm_one_mul_star hz10, one_mul, one_mul] at h4
        have h5 : z00 * z10 * (star z10 * star z01 + star z00 * star z11) = 0 := by rw [h4, mul_zero]
        have h6 : (z10 * star z10) * (star z01 * z00) + (z00 * star z00) * (star z11 * z10) = 0 := by
          linear_combination h5
        rw [norm_one_mul_star hz00, norm_one_mul_star hz10, one_mul, one_mul] at h6
        linear_combination h6
      have hW_rel : w11 * star w10 = -(w01 * star w00) := by
        have h1 : w01 * w11 * (w00 * star w01 + w10 * star w11) = 0 := by rw [hwOrth, mul_zero]
        have h2 : (w01 * star w01) * (w00 * w11) + (w11 * star w11) * (w01 * w10) = 0 := by linear_combination h1
        rw [norm_one_mul_star hw01, norm_one_mul_star hw11, one_mul, one_mul] at h2
        have h3 : star w00 * star w10 * (w00 * w11 + w01 * w10) = 0 := by rw [h2, mul_zero]
        have h4 : (w00 * star w00) * (w11 * star w10) + (w10 * star w10) * (w01 * star w00) = 0 := by linear_combination h3
        rw [norm_one_mul_star hw00, norm_one_mul_star hw10, one_mul, one_mul] at h4
        linear_combination h4
      have hZ_eq : ∀ a : Qubit, star (zA' a) = star (zA a) * (star z01 * z00) * (σt0 * if uA a = 0 then (1 : ℂ) else -1) := by
        intro a; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases t0 with rfl | rfl <;>
          simp only [zA, zA', uA, σt0, ite_true, ite_false, show (1 : Qubit) ≠ 0 by decide, sub_zero, sub_self]
        · calc star z01 = (z00 * star z00) * star z01 := by rw [norm_one_mul_star hz00, one_mul]
            _ = star z00 * (star z01 * z00) * (1 * 1) := by ring
        · calc star z01 = (z00 * star z00) * star z01 := by rw [norm_one_mul_star hz00, one_mul]
            _ = star z00 * (star z01 * z00) * (-1 * -1) := by ring
        · calc star z11 = (z10 * star z10) * star z11 := by rw [norm_one_mul_star hz10, one_mul]
            _ = star z10 * (star z11 * z10) := by ring
            _ = star z10 * -(star z01 * z00) := by rw [hZ_rel]
            _ = star z10 * (star z01 * z00) * (1 * -1) := by ring
        · calc star z11 = (z10 * star z10) * star z11 := by rw [norm_one_mul_star hz10, one_mul]
            _ = star z10 * (star z11 * z10) := by ring
            _ = star z10 * -(star z01 * z00) := by rw [hZ_rel]
            _ = star z10 * (star z01 * z00) * (-1 * 1) := by ring
      have hW_eq : ∀ b : Qubit, wB' b = wB b * (w01 * star w00) * (σt1 * if vB b = 0 then (1 : ℂ) else -1) := by
        intro b; rcases qubit_cases b with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
          simp only [wB, wB', vB, σt1, ite_true, ite_false, show (1 : Qubit) ≠ 0 by decide, sub_zero, sub_self]
        · calc w01 = (w00 * star w00) * w01 := by rw [norm_one_mul_star hw00, one_mul]
            _ = w00 * (w01 * star w00) * (1 * 1) := by ring
        · calc w01 = (w00 * star w00) * w01 := by rw [norm_one_mul_star hw00, one_mul]
            _ = w00 * (w01 * star w00) * (-1 * -1) := by ring
        · calc w11 = (w10 * star w10) * w11 := by rw [norm_one_mul_star hw10, one_mul]
            _ = w10 * (w11 * star w10) := by ring
            _ = w10 * -(w01 * star w00) := by rw [hW_rel]
            _ = w10 * (w01 * star w00) * (1 * -1) := by ring
        · calc w11 = (w10 * star w10) * w11 := by rw [norm_one_mul_star hw10, one_mul]
            _ = w10 * (w11 * star w10) := by ring
            _ = w10 * -(w01 * star w00) := by rw [hW_rel]
            _ = w10 * (w01 * star w00) * (-1 * 1) := by ring
      intro a b; rw [hZ_eq a, hW_eq b]; dsimp only [φ]; ring
    have hBasisEq : ∀ a b : Qubit,
        let Eab := Matrix.vecMulVec (uY (uA a)) (star (uY (vB b)))
        d0 • Eab - d1 • (U0ᴴ * Eab * U0) +
          ((φ * d0') • (Q0ᴴ * Eab * Q0') - (φ * d1') • (Q1ᴴ * Eab * Q1')) = 0 := by
      intro a b Eab
      have hSum := hAdjAB a b
      have hSub : ∑ q : Bus, L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ =
          (L00 * (mediatorBlock W' (kA a) m)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m * L10ᴴ +
           L00 * (mediatorBlock W' (kA a) m1)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m1 * L10ᴴ) +
          (L00 * (mediatorBlock W' (kA a) n0)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) n0 * L10ᴴ +
           L00 * (mediatorBlock W' (kA a) n0')ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) n0' * L10ᴴ) := by
        have h1 : ∑ q : Bus, L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ =
            ∑ q ∈ ({m, m1, n0, n0'} : Finset Bus),
              L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          have hZ : mediatorBlock W' (kA a) q = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kA a) ((x, y), q) = 0; rw [hKA_eq]
            have hz0 : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRow q hq.1 hq.2.1).1 (a', d)) (x, y)
            have hz1 : ∀ a', W ((a', d), r'0) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRowN' q hq.2.2.1 hq.2.2.2).1 (a', d)) (x, y)
            simp [hz0, hz1]
          rw [hZ, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_insert (by simp [hm1.symm, hn0_m.symm, hn0'_m.symm]),
          Finset.sum_insert (by simp [hn0_m1.symm, hn0'_m1.symm]), Finset.sum_pair hn0'.symm]
        abel
      rw [hSub, hTermM_ab a b, hTermN_ab a b, hPhaseRatio a b] at hSum
      have hZW_nz : star (zA a) * wB b ≠ 0 := by
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (by assumption))) (norm_one_ne_zero (by assumption))
      have hQ0eq : Q0ᴴ * Eab * Q0' = ((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • (W0ᴴ * Eab * W1) := by
        calc Q0ᴴ * Eab * Q0' = W0ᴴ * ((pauliOp 2)ᴴ * Eab * pauliOp 2) * W1 := by
              simp only [Q0, Q0', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = W0ᴴ * (((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • Eab) * W1 := by
              rw [hY_outer]
          _ = ((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • (W0ᴴ * Eab * W1) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
      have hQ1eq : Q1ᴴ * Eab * Q1' = ((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • ((U'0 * W0)ᴴ * Eab * (U'0 * W1)) := by
        calc Q1ᴴ * Eab * Q1' = (U'0 * W0)ᴴ * ((pauliOp 2)ᴴ * Eab * pauliOp 2) * (U'0 * W1) := by
              simp only [Q1, Q1', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (U'0 * W0)ᴴ * (((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • Eab) * (U'0 * W1) := by
              rw [hY_outer]
          _ = ((if uA a = 0 then (1 : ℂ) else -1) * (if vB b = 0 then (1 : ℂ) else -1)) • ((U'0 * W0)ᴴ * Eab * (U'0 * W1)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
      have hPull : (star (zA a) * wB b) •
          (d0 • Eab - d1 • (U0ᴴ * Eab * U0) + ((φ * d0') • (Q0ᴴ * Eab * Q0') - (φ * d1') • (Q1ᴴ * Eab * Q1'))) = 0 := by
        rw [← hSum, hQ0eq, hQ1eq]
        simp only [smul_add, smul_sub, smul_smul]
        congr 1; congr 1 <;> congr 1 <;> ring
      exact (smul_eq_zero.mp hPull).resolve_left hZW_nz
    -- Linearly extend `hBasisEq` from `{|uY (uA a)⟩⟨uY (vB b)|}` to ALL `X : CMatrix Qubit Qubit`!
    have hSuper : ∀ X : CMatrix Qubit Qubit,
        d0 • X - d1 • (U0ᴴ * X * U0) + ((φ * d0') • (Q0ᴴ * X * Q0') - (φ * d1') • (Q1ᴴ * X * Q1')) = 0 := by
      intro X
      have hXdecomp : X = ∑ a : Qubit, ∑ b : Qubit,
          (∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j) •
            Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
        have hCA : ∀ i : Qubit, uY (uA 0) p * star (uY (uA 0) i) + uY (uA 1) p * star (uY (uA 1) i) =
            if p = i then 1 else 0 := fun i => by
          simpa [uA] using uY_complete t0 p i
        have hCB : ∀ j : Qubit, uY (vB 0) j * star (uY (vB 0) q) + uY (vB 1) j * star (uY (vB 1) q) =
            if j = q then 1 else 0 := fun j => by
          simpa [vB] using uY_complete t1 j q
        have hSum :
            ∑ a : Qubit, ∑ b : Qubit,
              (∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j) *
                (uY (uA a) p * star (uY (vB b) q)) =
            ∑ i : Qubit, ∑ j : Qubit,
              (uY (uA 0) p * star (uY (uA 0) i) + uY (uA 1) p * star (uY (uA 1) i)) *
              (uY (vB 0) j * star (uY (vB 0) q) + uY (vB 1) j * star (uY (vB 1) q)) * X i j := by
          simp only [Fin.sum_univ_two]; ring
        rw [hSum]; simp_rw [hCA, hCB]
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          simp
      conv_lhs => rw [hXdecomp]
      simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      set coeff := ∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j
      have hStep := congrArg (fun M => coeff • M) (hBasisEq a b)
      simp only [smul_zero, smul_add, smul_sub, smul_smul] at hStep
      convert hStep using 2 <;> (try congr 1) <;> (try simp only [smul_smul]; congr 1; ring)
    have hQ0L : Q0ᴴ * Q0 = 1 := by
      calc Q0ᴴ * Q0 = W0ᴴ * ((pauliOp 2)ᴴ * pauliOp 2) * W0 := by simp only [Q0, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hY_unit, Matrix.mul_one, hW0L]
    have hQ1L : Q1ᴴ * Q1 = 1 := by
      calc Q1ᴴ * Q1 = W0ᴴ * U'0ᴴ * ((pauliOp 2)ᴴ * pauliOp 2) * U'0 * W0 := by
            simp only [Q1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W0ᴴ * (U'0ᴴ * U'0) * W0 := by rw [hY_unit]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hU'0L, Matrix.mul_one, hW0L]
    have hQ0'L : Q0'ᴴ * Q0' = 1 := by
      calc Q0'ᴴ * Q0' = W1ᴴ * ((pauliOp 2)ᴴ * pauliOp 2) * W1 := by simp only [Q0', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hY_unit, Matrix.mul_one, hW1L]
    have hQ1'L : Q1'ᴴ * Q1' = 1 := by
      calc Q1'ᴴ * Q1' = W1ᴴ * U'0ᴴ * ((pauliOp 2)ᴴ * pauliOp 2) * U'0 * W1 := by
            simp only [Q1', Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W1ᴴ * (U'0ᴴ * U'0) * W1 := by rw [hY_unit]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hU'0L, Matrix.mul_one, hW1L]
    obtain ⟨hQ0span, hQ1span⟩ := choi_span_of_rank2_eq hd0_nz hd1_nz
      (mul_ne_zero hφ_nz hd0'_nz) (mul_ne_zero hφ_nz hd1'_nz) hU0L hQ0'L hQ1'L hScal hSuper
    exact uY_diag_of_L0_sum_zero hc0 hc1 hc0' hc1' hU0L hQ0L hQ1L hQ0span hQ1span hEqK0'
  · -- **Case A (`r'1 ≠ r''0`):** Different `ColRayB2` blocks → partner contribution is `0`, contradicting `hScal`!
    exfalso
    -- Notice `r'0` is supported ONLY on `{n0, n0'}`, while `r'1` is outside `{r'0, r''0}` so `W|_{r'1, n0} = W|_{r'1, n0'} = 0`!
    have hBasis0 : ∀ a b : Qubit,
        let Eab := Matrix.vecMulVec (uY (uA a)) (star (uY (vB b)))
        d0 • Eab - d1 • (U0ᴴ * Eab * U0) = 0 := by
      intro a b Eab
      have hSum := hAdjAB a b
      have hSub : ∑ q : Bus, L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ =
          L00 * (mediatorBlock W' (kA a) m)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m * L10ᴴ +
          L00 * (mediatorBlock W' (kA a) m1)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) m1 * L10ᴴ := by
        have h1 : ∑ q : Bus, L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ =
            ∑ q ∈ ({m, m1} : Finset Bus),
              L00 * (mediatorBlock W' (kA a) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kB b) q * L10ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          by_cases hqn : q = n0 ∨ q = n0'
          · have hZ : mediatorBlock W' (kB b) q = 0 := by
              ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kB b) ((x, y), q) = 0; rw [hKB_eq]
              have hz0 : ∀ a', W ((a', d), r1) ((x, y), q) = 0 := fun a' =>
                congrFun (congrFun (hSuppRow q hq.1 hq.2).2 (a', d)) (x, y)
              have hz1 : ∀ a', W ((a', d), r'1) ((x, y), q) = 0 := fun a' => by
                rcases hqn with rfl | rfl
                · exact congrFun (congrFun (_hSuppColN' r'1 hr'0_ner'1.symm hSameBlk).1 (a', d)) (x, y)
                · exact congrFun (congrFun (_hSuppColN' r'1 hr'0_ner'1.symm hSameBlk).2 (a', d)) (x, y)
              simp [hz0, hz1]
            rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
          · push_neg at hqn
            have hZ : mediatorBlock W' (kA a) q = 0 := by
              ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kA a) ((x, y), q) = 0; rw [hKA_eq]
              have hz0 : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' =>
                congrFun (congrFun (hSuppRow q hq.1 hq.2).1 (a', d)) (x, y)
              have hz1 : ∀ a', W ((a', d), r'0) ((x, y), q) = 0 := fun a' =>
                congrFun (congrFun (hSuppRowN' q hqn.1 hqn.2).1 (a', d)) (x, y)
              simp [hz0, hz1]
            rw [hZ, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_pair hm1.symm]
      rw [hSub, hTermM_ab a b] at hSum
      have hZW_nz : star (zA a) * wB b ≠ 0 := by
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (by assumption))) (norm_one_ne_zero (by assumption))
      exact (smul_eq_zero.mp hSum).resolve_left hZW_nz
    -- Linearly extend to ALL `X`, plug `X = 1` → `d0 = d1`, then `U0` commutes with ALL `X` → `U0 = U0 0 0 • 1`!
    have hSuper0 : ∀ X : CMatrix Qubit Qubit, d0 • X = d1 • (U0ᴴ * X * U0) := by
      intro X
      have hXdecomp : X = ∑ a : Qubit, ∑ b : Qubit,
          (∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j) •
            Matrix.vecMulVec (uY (uA a)) (star (uY (vB b))) := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
        have hCA : ∀ i : Qubit, uY (uA 0) p * star (uY (uA 0) i) + uY (uA 1) p * star (uY (uA 1) i) =
            if p = i then 1 else 0 := fun i => by simpa [uA] using uY_complete t0 p i
        have hCB : ∀ j : Qubit, uY (vB 0) j * star (uY (vB 0) q) + uY (vB 1) j * star (uY (vB 1) q) =
            if j = q then 1 else 0 := fun j => by simpa [vB] using uY_complete t1 j q
        have hSum :
            ∑ a : Qubit, ∑ b : Qubit,
              (∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j) *
                (uY (uA a) p * star (uY (vB b) q)) =
            ∑ i : Qubit, ∑ j : Qubit,
              (uY (uA 0) p * star (uY (uA 0) i) + uY (uA 1) p * star (uY (uA 1) i)) *
              (uY (vB 0) j * star (uY (vB 0) q) + uY (vB 1) j * star (uY (vB 1) q)) * X i j := by
          simp only [Fin.sum_univ_two]; ring
        rw [hSum]; simp_rw [hCA, hCB]
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          simp
      apply sub_eq_zero.mp
      conv_lhs => rw [hXdecomp]
      simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      set coeff := ∑ i : Qubit, ∑ j : Qubit, star (uY (uA a) i) * X i j * uY (vB b) j
      have hStep := congrArg (fun M => coeff • M) (hBasis0 a b)
      simp only [smul_zero, smul_sub, smul_smul] at hStep
      rw [← hStep]; congr 1 <;> (rw [smul_smul]; congr 1; ring)
    have hd_eq : d0 = d1 := by
      have h1 := congrFun (congrFun (hSuper0 1) 0) 0
      rw [Matrix.mul_one, hU0L] at h1; simpa using h1
    have hComm : ∀ X : CMatrix Qubit Qubit, X * U0 = U0 * X := by
      intro X
      have h1 := hSuper0 X
      rw [← hd_eq] at h1
      have h2 : X = U0ᴴ * X * U0 := by
        have hSub := sub_eq_zero.mpr h1
        rw [← smul_sub] at hSub
        exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_left hd0_nz)
      calc X * U0 = (U0 * U0ᴴ) * X * U0 := by rw [mul_eq_one_comm.mp hU0L, Matrix.one_mul]
        _ = U0 * (U0ᴴ * X * U0) := by simp only [Matrix.mul_assoc]
        _ = U0 * X := by rw [← h2]
    apply hScal (U0 0 0)
    have hC00 := hComm (matUnit 0 0)
    have hC01 := hComm (matUnit 0 1)
    have h01 : U0 0 1 = 0 := by
      have h := congrFun (congrFun hC00 0) 1
      simp [matUnit, Matrix.mul_apply] at h; exact h
    have h10 : U0 1 0 = 0 := by
      have h := congrFun (congrFun hC00 1) 0
      simp [matUnit, Matrix.mul_apply] at h; exact h.symm
    have h11 : U0 1 1 = U0 0 0 := by
      have h := congrFun (congrFun hC01 0) 1
      simp [matUnit, Matrix.mul_apply] at h; exact h
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [h01, h10, h11]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma uY_diag_no_neg_one {U : CMatrix Qubit Qubit} {lam : Qubit → ℂ} (t : Qubit)
    (hLamNorm : ∀ s, ‖lam s‖ = 1)
    (hU : U = uYMat * Matrix.diagonal lam * uYMatᴴ)
    (hNoY : ∀ γ : ℂ, U ≠ γ • pauliOp 2) :
    star (lam t) * lam (1 - t) ≠ -1 := by
  intro hNeg
  have h1 : lam (1 - t) = -lam t := by
    have hMul := congrArg (fun x => lam t * x) hNeg
    dsimp only at hMul
    have hL : lam t * (star (lam t) * lam (1 - t)) = lam (1 - t) := by
      rw [← mul_assoc, norm_one_mul_star (hLamNorm t), one_mul]
    rw [hL] at hMul; linear_combination hMul
  have hLam1 : lam 1 = -lam 0 := by
    rcases qubit_cases t with rfl | rfl
    · simpa using h1
    · simp only [sub_self] at h1; linear_combination h1
  apply hNoY (lam 0)
  rw [hU]
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  ext i j
  rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
    (simp [uYMat, uY, pauliOp, pauliY, hLam1, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two];
     try (ring_nf; simp [inv_pow, hsq]; ring))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pos_add_unit_ne_zero {c0 c1 : ℝ} {z : ℂ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hz : ‖z‖ = 1) (hzNeg : z ≠ -1) :
    (c0 : ℂ) + (c1 : ℂ) * z ≠ 0 := by
  intro h0
  have hc1C : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1.ne'
  have hzEq : z = -(((c0 / c1 : ℝ)) : ℂ) := by
    have h1 : (c1 : ℂ) * z = -(c0 : ℂ) := by linear_combination h0
    have h2 : z = (c1 : ℂ)⁻¹ * ((c1 : ℂ) * z) := by rw [inv_mul_cancel_left₀ hc1C]
    rw [h2, h1]; push_cast; ring
  have hNorm : ‖z‖ = c0 / c1 := by
    rw [hzEq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc0.le hc1.le)]
  have hRatio : c0 / c1 = 1 := by linarith
  rw [hRatio] at hzEq; push_cast at hzEq; exact hzNeg hzEq

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma uY_diag_conj_nilp {U : CMatrix Qubit Qubit} {lam : Qubit → ℂ} (t : Qubit)
    (hU : U = uYMat * Matrix.diagonal lam * uYMatᴴ) :
    Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U =
    (star (lam t) * lam (1 - t)) • Matrix.vecMulVec (uY t) (star (uY (1 - t))) := by
  obtain ⟨huL, huR⟩ := uYMat_unitary
  have h1 : uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat =
      (star (lam t) * lam (1 - t)) • matUnit t (1 - t) := by
    have hU' : uYMatᴴ * U * uYMat = Matrix.diagonal lam := by
      rw [hU]; calc uYMatᴴ * (uYMat * Matrix.diagonal lam * uYMatᴴ) * uYMat
          = (uYMatᴴ * uYMat) * Matrix.diagonal lam * (uYMatᴴ * uYMat) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [huL, Matrix.one_mul, Matrix.mul_one]
    have hUH' : uYMatᴴ * Uᴴ * uYMat = (Matrix.diagonal lam)ᴴ := by
      calc uYMatᴴ * Uᴴ * uYMat = (uYMatᴴ * U * uYMat)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Matrix.diagonal lam)ᴴ := by rw [hU']
    calc uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat
        = (uYMatᴴ * Uᴴ * uYMat) * (uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat) *
            (uYMatᴴ * U * uYMat) := by
          have hIns : uYMat * uYMatᴴ = 1 := huR
          calc uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat
              = uYMatᴴ * Uᴴ * (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) *
                  (uYMat * uYMatᴴ) * U * uYMat := by rw [hIns]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal lam)ᴴ * matUnit t (1 - t) * Matrix.diagonal lam := by
          rw [hU', hUH', uYMat_conj_nilp t]
      _ = (star (lam t) * lam (1 - t)) • matUnit t (1 - t) := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            matUnit, Matrix.smul_apply, smul_eq_mul]
          rcases qubit_cases t with rfl | rfl <;> rcases qubit_cases i with rfl | rfl <;>
            rcases qubit_cases j with rfl | rfl <;> simp [Fin.sum_univ_two]
  have h2 := congrArg (fun Z => uYMat * Z * uYMatᴴ) h1
  dsimp only at h2
  rw [Matrix.mul_smul, Matrix.smul_mul] at h2
  have hL : uYMat * (uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat) * uYMatᴴ =
      Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U := by
    calc _ = (uYMat * uYMatᴴ) * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * (uYMat * uYMatᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [huR, Matrix.one_mul, Matrix.mul_one]
  have hR : uYMat * matUnit t (1 - t) * uYMatᴴ = Matrix.vecMulVec (uY t) (star (uY (1 - t))) := by
    rw [← uYMat_conj_nilp t]
    calc _ = (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * (uYMat * uYMatᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [huR, Matrix.one_mul, Matrix.mul_one]
  rwa [hL, hR] at h2

/-- Helper for Case 4b: given a `rayB2_disjoint_pairA_partner` block `(n0, n0', r'0, r''0, UB', U'0, W0, ...)`
and `U0` `uY`-diagonal (`lam`), proves BOTH `U'0` and `W0` are `uY`-diagonal! -/
private lemma rayB2_partner_uY_diag_W
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m r0 r'0 n0 n0' r''0 k0 k'0 : Bus} {s0 t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    {UB' U0 U'0 W0 : CMatrix Qubit Qubit} {L00 L'00 L'10 : CMatrix Qubit Path}
    {sgn' : ℂ} {c0 c1 c0' c1' : ℝ} {lam : Qubit → ℂ}
    (hn0_m : n0 ≠ m) (hn0'_m : n0' ≠ m) (hn0' : n0' ≠ n0) (hr''0 : r''0 ≠ r'0)
    (hUB'L : UB'ᴴ * UB' = 1)
    (hU0_noY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2)
    (hLamNorm : ∀ s, ‖lam s‖ = 1) (hU0_eq : U0 = uYMat * Matrix.diagonal lam * uYMatᴴ)
    (hU'0L : U'0ᴴ * U'0 = 1) (hU'0R : U'0 * U'0ᴴ = 1) (hU'0_noY : ∀ γ : ℂ, U'0 ≠ γ • pauliOp 2)
    (hW0L : W0ᴴ * W0 = 1) (hW0R : W0 * W0ᴴ = 1)
    (hL00_det : (L00 * ctx.ω.matrix * L00ᴴ).det ≠ 0)
    (hL'00 : L'00 * L'00ᴴ = 1) (hL'10 : L'10 * L'10ᴴ = 1) (hL'orth : L'00 * L'10ᴴ = 0)
    (hL'00_eq : L'00 = W0 * L00) (hsgn' : sgn' = 1 ∨ sgn' = -1)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc0' : 0 < c0') (hc1' : 0 < c1')
    (hSuppColN : ∀ r : Bus, r ≠ r'0 → r ≠ r''0 → mediatorBlock W r n0 = 0 ∧ mediatorBlock W r n0' = 0)
    (hSuppRowN : ∀ c : Bus, c ≠ n0 → c ≠ n0' → mediatorBlock W r'0 c = 0 ∧ mediatorBlock W r''0 c = 0)
    (hW'0n0 : ∀ a b c d, W ((c, d), r'0) ((a, b), n0) = UB' d 0 * L'00 c (a, b))
    (hW'0n0' : ∀ a b c d, W ((c, d), r'0) ((a, b), n0') = sgn' * (UB' d 1 * (U'0 * L'00) c (a, b)))
    (hW'1n0 : ∀ a b c d, W ((c, d), r''0) ((a, b), n0) = UB' d 0 * L'10 c (a, b))
    (hW'1n0' : ∀ a b c d, W ((c, d), r''0) ((a, b), n0') = (-sgn') * (UB' d 1 * (U'0 * L'10) c (a, b)))
    (hR0_ne_r''0 : r0 ≠ r''0) (hr'0 : r'0 ≠ r0) (hk0 : k0 ≠ k'0)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hzOrth : z00 * star z01 + z10 * star z11 = 0)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hEqK0' : (c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
      (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) +
      (c0' : ℂ) • ((pauliOp 2 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * W0)) +
      (c1' : ℂ) • ((pauliOp 2 * U'0 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * U'0 * W0)) = 0) :
    (∃ lam' : Qubit → ℂ, (∀ s, ‖lam' s‖ = 1) ∧ U'0 = uYMat * Matrix.diagonal lam' * uYMatᴴ ∧
      (∀ (s : Qubit) (v : Qubit → ℂ),
        ∑ a' : Qubit, star (uY s a') * (∑ b' : Qubit, U'0 a' b' * v b') =
        lam' s * ∑ b' : Qubit, star (uY s b') * v b')) ∧
    (∃ μ : Qubit → ℂ, (∀ s, ‖μ s‖ = 1) ∧ W0 = uYMat * Matrix.diagonal μ * uYMatᴴ ∧
      (∀ (s : Qubit) (v : Qubit → ℂ),
        ∑ a' : Qubit, star (uY s a') * (∑ b' : Qubit, W0 a' b' * v b') =
        μ s * ∑ b' : Qubit, star (uY s b') * v b')) := by
  have _ := hn0_m; have _ := hn0'_m
  -- Step 1: Prove `L'10 * ω * L'10ᴴ = L'00 * ω * L'00ᴴ` (so `det ≠ 0`) from forward matter `(n0, n0')`!
  have hL'10_det : (L'10 * ctx.ω.matrix * L'10ᴴ).det ≠ 0 := by
    have hL'00_det : (L'00 * ctx.ω.matrix * L'00ᴴ).det ≠ 0 := by
      have hEq : L'00 * ctx.ω.matrix * L'00ᴴ = W0 * (L00 * ctx.ω.matrix * L00ᴴ) * W0ᴴ := by
        rw [hL'00_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hEq, Matrix.det_mul, Matrix.det_mul]
      have hWdet : W0.det ≠ 0 := by
        intro h0; have h1 := congrArg Matrix.det hW0R; rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      exact mul_ne_zero (mul_ne_zero hWdet hL00_det) (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hWdet)
    have hAnn := (ctx.hAnn W hW (matUnit n0 n0') (data.hB1 n0 n0' hn0'.symm)).1
    rw [partialTraceRight_mul_matUnit] at hAnn
    have hSub : ∑ r : Bus, mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r n0')ᴴ =
        mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 n0')ᴴ +
        mediatorBlock W r''0 n0 * ctx.ω.matrix * (mediatorBlock W r''0 n0')ᴴ := by
      have h1 : ∑ r : Bus, mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r n0')ᴴ =
          ∑ r ∈ ({r'0, r''0} : Finset Bus), mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r n0')ᴴ := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [(hSuppColN r hr.1 hr.2).1, Matrix.zero_mul, Matrix.zero_mul]
      rw [h1, Finset.sum_pair hr''0.symm]
    rw [hSub] at hAnn
    have hEval : ∀ (r : Bus) (L : CMatrix Qubit Path) (sgn : ℂ),
        (∀ a b c d, W ((c, d), r) ((a, b), n0) = UB' d 0 * L c (a, b)) →
        (∀ a b c d, W ((c, d), r) ((a, b), n0') = sgn * (UB' d 1 * (U'0 * L) c (a, b))) →
        ∀ c1 d1 c2 d2, (mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r n0')ᴴ) (c1, d1) (c2, d2) =
          star sgn * (UB' d1 0 * star (UB' d2 1)) * (L * ctx.ω.matrix * Lᴴ * U'0ᴴ) c1 c2 := by
      intro r L sgn h0 h1 c1 d1 c2 d2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hL : ∀ p2 : Path, (∑ p1 : Path, W ((c1, d1), r) (p1, n0) * ctx.ω.matrix p1 p2) *
            star (W ((c2, d2), r) (p2, n0')) =
          star sgn * (UB' d1 0 * star (UB' d2 1)) *
            ((∑ p1 : Path, L c1 p1 * ctx.ω.matrix p1 p2) * star ((U'0 * L) c2 p2)) := by
        intro ⟨a2, b2⟩; rw [h1 a2 b2 c2 d2, star_mul', star_mul']
        have hIn : ∑ p1 : Path, W ((c1, d1), r) (p1, n0) * ctx.ω.matrix p1 (a2, b2) =
            UB' d1 0 * ∑ p1 : Path, L c1 p1 * ctx.ω.matrix p1 (a2, b2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [h0 a1 b1 c1 d1]; ring
        rw [hIn]; ring
      simp_rw [hL, ← Finset.mul_sum]; congr 1
      have hU : ∀ p2 : Path, star ((U'0 * L) c2 p2) = ∑ c' : Qubit, star (L c' p2) * star (U'0 c2 c') := by
        intro p2; simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
      simp_rw [hU, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p2 _ => by ring
    have hD1 : ∃ d1 : Qubit, UB' d1 0 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h := congrFun (congrFun hUB'L 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
    have hD2 : ∃ d2 : Qubit, UB' d2 1 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h := congrFun (congrFun hUB'L 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
    obtain ⟨d1, hd1⟩ := hD1; obtain ⟨d2, hd2⟩ := hD2
    have hMatEq : L'00 * ctx.ω.matrix * L'00ᴴ = L'10 * ctx.ω.matrix * L'10ᴴ := by
      have hMul : L'00 * ctx.ω.matrix * L'00ᴴ * U'0ᴴ = L'10 * ctx.ω.matrix * L'10ᴴ * U'0ᴴ := by
        ext c1 c2
        have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
        rw [Matrix.add_apply, Matrix.zero_apply, hEval r'0 L'00 sgn' hW'0n0 hW'0n0',
          hEval r''0 L'10 (-sgn') hW'1n0 hW'1n0', star_neg] at hAt
        have hsgn'_nz : star sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> simp
        have hFac : (star sgn' * (UB' d1 0 * star (UB' d2 1))) *
            ((L'00 * ctx.ω.matrix * L'00ᴴ * U'0ᴴ) c1 c2 - (L'10 * ctx.ω.matrix * L'10ᴴ * U'0ᴴ) c1 c2) = 0 := by
          linear_combination hAt
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
          (mul_ne_zero hsgn'_nz (mul_ne_zero hd1 (star_ne_zero.mpr hd2))))
      calc L'00 * ctx.ω.matrix * L'00ᴴ = (L'00 * ctx.ω.matrix * L'00ᴴ * U'0ᴴ) * U'0 := by
            rw [Matrix.mul_assoc _ U'0ᴴ U'0, hU'0L, Matrix.mul_one]
        _ = (L'10 * ctx.ω.matrix * L'10ᴴ * U'0ᴴ) * U'0 := by rw [hMul]
        _ = L'10 * ctx.ω.matrix * L'10ᴴ := by rw [Matrix.mul_assoc _ U'0ᴴ U'0, hU'0L, Matrix.mul_one]
    rw [← hMatEq]; exact hL'00_det
  -- Step 2: Classify `r''0` in `g`: `MonoA` contradicts `rayB2_mixed_false`, so `r''0` is disjoint `PairA`!
  have hU'0_diag : (uYMatᴴ * U'0 * uYMat) 0 1 = 0 ∧ (uYMatᴴ * U'0 * uYMat) 1 0 = 0 := by
    have hzOrth' : z01 * star z00 + z11 * star z10 = 0 := by
      have h := congrArg star hzOrth; simpa [star_add, star_mul', star_star, mul_comm] using h
    have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
    rcases hgDich r''0 with
        hM'' |
        ⟨r'''0, k1, k'1, s1, t1, w00, w10, w01, w11, hr'''0, hk1, hw00, hw10, hw01, hw11, hwOrth,
          hColG1, hColG1', hRowG1, hRowG1'⟩
    · exfalso
      have hP'0 : IsTypeIIPairCol g r'0 :=
        ⟨r0, k0, k'0, 1 - s0, t0, z01, z11, z00, z10, hr'0.symm, hk0, hz01, hz11, hz00, hz10, hzOrth',
          hColG0', fun a c r => by simpa [show 1 - (1 - s0) = s0 by rcases qubit_cases s0 with rfl | rfl <;> decide] using hColG0 a c r,
          fun a c i' h => (hRowG0 a c i' h).symm, fun a c i' h => (hRowG0' a c i' h).symm⟩
      exact rayB2_mixed_false data hW hg hn0' hr''0 hUB'L hU'0R hL'10_det
        (by rcases hsgn' with rfl | rfl <;> simp) hsgn'
        (fun r h1 h2 => hSuppColN r h2 h1) hW'1n0 hW'1n0' hW'0n0 hW'0n0' hM'' hP'0
    · have hr'''0_ne : r'''0 ≠ r'0 := by
        intro hEq; subst r'''0
        have hNZ : g (0, k0) (0, r'0) ≠ 0 ∨ g (1, k0) (0, r'0) ≠ 0 ∨ g (0, k0) (1, r'0) ≠ 0 ∨ g (1, k0) (1, r'0) ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have hNorm : ∑ c : Qubit, ∑ a : Qubit, star (g (c, k0) (a, r'0)) * g (c, k0) (a, r'0) = 1 := by
            have h1 : ∀ a c, g (c, k0) (a, r'0) = uY (1 - s0) c * (z01 * star (uY t0 a)) := fun a c => by
              simpa using hColG0' a c k0
            simp_rw [h1, star_mul', star_star]
            have hFac : ∑ c : Qubit, ∑ a : Qubit,
                star (uY (1 - s0) c) * (star z01 * uY t0 a) * (uY (1 - s0) c * (z01 * star (uY t0 a))) =
                (z01 * star z01) * (∑ c : Qubit, star (uY (1 - s0) c) * uY (1 - s0) c) *
                  (∑ a : Qubit, star (uY t0 a) * uY t0 a) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hFac, norm_one_mul_star hz01, uY_orth (1 - s0) (1 - s0), uY_orth t0 t0]; simp
          simp [Fin.sum_univ_two, hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2] at hNorm
        have hIn : k0 = k1 ∨ k0 = k'1 := by
          by_contra hNe; push_neg at hNe
          have hz : ∀ a c, g (c, k0) (a, r'0) = 0 := fun a c => by rw [hColG1' a c k0, if_neg hNe.1, if_neg hNe.2, mul_zero]
          rcases hNZ with h | h | h | h <;> exact h (hz _ _)
        have hR0_supp : ∃ a c, g (c, k0) (a, r0) ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have hNorm : ∑ c : Qubit, ∑ a : Qubit, star (g (c, k0) (a, r0)) * g (c, k0) (a, r0) = 1 := by
            have h1 : ∀ a c, g (c, k0) (a, r0) = uY s0 c * (z00 * star (uY t0 a)) := fun a c => by
              simpa using hColG0 a c k0
            simp_rw [h1, star_mul', star_star]
            have hFac : ∑ c : Qubit, ∑ a : Qubit,
                star (uY s0 c) * (star z00 * uY t0 a) * (uY s0 c * (z00 * star (uY t0 a))) =
                (z00 * star z00) * (∑ c : Qubit, star (uY s0 c) * uY s0 c) *
                  (∑ a : Qubit, star (uY t0 a) * uY t0 a) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hFac, norm_one_mul_star hz00, uY_orth s0 s0, uY_orth t0 t0]; simp
          simp [hAll] at hNorm
        obtain ⟨a0, c0, hG0_nz⟩ := hR0_supp
        rcases hIn with rfl | rfl
        · rcases hRowG1 a0 c0 r0 hG0_nz with h | h
          · exact hR0_ne_r''0 h
          · exact hr'0.symm h
        · rcases hRowG1' a0 c0 r0 hG0_nz with h | h
          · exact hR0_ne_r''0 h
          · exact hr'0.symm h
      -- Apply `rayB2_disjoint_pairA_uY_diag` to `sgn' • U'0` on `(n0, n0', r'0, r''0)`!
      let U's : CMatrix Qubit Qubit := sgn' • U'0
      have hsgn'_mul : star sgn' * sgn' = 1 := by rcases hsgn' with rfl | rfl <;> simp
      have hU'sL : U'sᴴ * U's = 1 := by
        calc U'sᴴ * U's = (star sgn' * sgn') • (U'0ᴴ * U'0) := by
              simp only [U's, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm sgn']
          _ = 1 := by rw [hsgn'_mul, hU'0L, one_smul]
      have hU's_noY : ∀ γ : ℂ, U's ≠ γ • pauliOp 2 := by
        intro γ hEq
        apply hU'0_noY (sgn' * γ)
        have h1 := congrArg (fun M => sgn' • M) hEq
        have hsgn'_sq : sgn' * sgn' = 1 := by rcases hsgn' with rfl | rfl <;> simp
        simpa [U's, smul_smul, hsgn'_sq] using h1
      have hD := rayB2_disjoint_pairA_uY_diag data hKer hW hAuto hg hn0' hr''0.symm hUB'L hU'sL hU's_noY
        hL'00 hL'10 hL'orth hSuppColN hSuppRowN hW'0n0
        (fun a b c d => by rw [hW'0n0']; simp only [U's, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring)
        hW'1n0
        (fun a b c d => by rw [hW'1n0']; simp only [U's, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring)
        hr'0.symm hR0_ne_r''0 hk0 hz01 hz11 hz00 hz10 hzOrth' hColG0'
        (fun a c r => by simpa [show 1 - (1 - s0) = s0 by rcases qubit_cases s0 with rfl | rfl <;> decide] using hColG0 a c r)
        (fun a c i' h => (hRowG0 a c i' h).symm) (fun a c i' h => (hRowG0' a c i' h).symm)
        hr'''0 hk1 hw00 hw10 hw01 hw11 hwOrth hColG1 hColG1' hRowG1 hRowG1'
      have hsgn'_nz : sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> simp
      have hSc : ∀ i j, (uYMatᴴ * U's * uYMat) i j = sgn' * (uYMatᴴ * U'0 * uYMat) i j := fun i j => by
        simp [U's]
      exact ⟨(mul_eq_zero.mp (by rw [← hSc 0 1]; exact hD.1)).resolve_left hsgn'_nz,
             (mul_eq_zero.mp (by rw [← hSc 1 0]; exact hD.2)).resolve_left hsgn'_nz⟩
  obtain ⟨lam', hLam'Norm, hU'0_eq, hU'0_act⟩ := uY_diag_eigenvalues hU'0L hU'0_diag.1 hU'0_diag.2
  -- Step 3: Plug `U0` (`lam`) and `U'0` (`lam'`) into `hEqK0'` to prove `W0` is `uY`-diagonal!
  have hY_nilp : (pauliOp 2)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * pauliOp 2 =
      -Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) := by
    have hY_eq : pauliOp 2 = uYMat * Matrix.diagonal (![(1 : ℂ), -1]) * uYMatᴴ := by
      have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
        (simp [uYMat, uY, pauliOp, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one];
         try (ring_nf; rw [inv_pow, hsq]; ring))
    have h := uY_diag_conj_nilp t0 hY_eq
    rcases qubit_cases t0 with rfl | rfl <;> simpa using h
  have hU0_nilp := uY_diag_conj_nilp t0 hU0_eq
  have hU'0_nilp := uY_diag_conj_nilp t0 hU'0_eq
  let E : CMatrix Qubit Qubit := Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))
  have hT3 : (pauliOp 2 * W0)ᴴ * E * (pauliOp 2 * W0) = -(W0ᴴ * E * W0) := by
    calc (pauliOp 2 * W0)ᴴ * E * (pauliOp 2 * W0)
        = W0ᴴ * ((pauliOp 2)ᴴ * E * pauliOp 2) * W0 := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W0ᴴ * (-E) * W0 := by rw [hY_nilp]
      _ = -(W0ᴴ * E * W0) := by simp
  have hT4 : (pauliOp 2 * U'0 * W0)ᴴ * E * (pauliOp 2 * U'0 * W0) =
      -(star (lam' t0) * lam' (1 - t0)) • (W0ᴴ * E * W0) := by
    calc (pauliOp 2 * U'0 * W0)ᴴ * E * (pauliOp 2 * U'0 * W0)
        = W0ᴴ * (U'0ᴴ * ((pauliOp 2)ᴴ * E * pauliOp 2) * U'0) * W0 := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W0ᴴ * (U'0ᴴ * (-E) * U'0) * W0 := by rw [hY_nilp]
      _ = W0ᴴ * (-(U'0ᴴ * E * U'0)) * W0 := by simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = W0ᴴ * (-((star (lam' t0) * lam' (1 - t0)) • E)) * W0 := by rw [hU'0_nilp]
      _ = -(star (lam' t0) * lam' (1 - t0)) • (W0ᴴ * E * W0) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
  rw [hU0_nilp, hT3, hT4] at hEqK0'
  let α : ℂ := (c0 : ℂ) + (c1 : ℂ) * (star (lam t0) * lam (1 - t0))
  let β : ℂ := (c0' : ℂ) + (c1' : ℂ) * (star (lam' t0) * lam' (1 - t0))
  have hα_nz : α ≠ 0 := pos_add_unit_ne_zero hc0 hc1
    (by rw [norm_mul, norm_star, hLamNorm, hLamNorm, mul_one])
    (uY_diag_no_neg_one t0 hLamNorm hU0_eq hU0_noY)
  have hβ_nz : β ≠ 0 := pos_add_unit_ne_zero hc0' hc1'
    (by rw [norm_mul, norm_star, hLam'Norm, hLam'Norm, mul_one])
    (uY_diag_no_neg_one t0 hLam'Norm hU'0_eq hU'0_noY)
  have hW0_conj : W0ᴴ * E * W0 = (α / β) • E := by
    have h1 : β • (W0ᴴ * E * W0) = α • E := by
      have hSimp : α • E - β • (W0ᴴ * E * W0) = 0 := by
        calc α • E - β • (W0ᴴ * E * W0)
            = (c0 : ℂ) • E + (c1 : ℂ) • ((star (lam t0) * lam (1 - t0)) • E) +
              (c0' : ℂ) • -(W0ᴴ * E * W0) +
              (c1' : ℂ) • (-(star (lam' t0) * lam' (1 - t0)) • (W0ᴴ * E * W0)) := by
                dsimp only [α, β]; module
          _ = 0 := hEqK0'
      exact (sub_eq_zero.mp hSimp).symm
    calc W0ᴴ * E * W0 = β⁻¹ • (β • (W0ᴴ * E * W0)) := by rw [inv_smul_smul₀ hβ_nz]
      _ = β⁻¹ • (α • E) := by rw [h1]
      _ = (α / β) • E := by rw [smul_smul, div_eq_inv_mul]
  have hW0_diag := uY_diag_of_conj_nilp_smul (div_ne_zero hα_nz hβ_nz) hW0L hW0_conj
  exact ⟨⟨lam', hLam'Norm, hU'0_eq, hU'0_act⟩, uY_diag_eigenvalues hW0L hW0_diag.1 hW0_diag.2⟩

/-- **Section 5 Master Transition (`colRayB2_stepA`):**
Every `ColRayB2 W m` column under `localLiftA g ∈ ctx.G` transitions to
`ColRayB2 (localLiftA g * W) m ∨ ColRayAB4 (localLiftA g * W) m` on Cell 1 (`dim ker(ω) ≤ 1`)! -/
theorem colRayB2_stepA
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G) {m : Bus}
    (hCol : ColRayB2 W m) :
    ColRayB2 (localLiftA g * W) m ∨ ColRayAB4 (localLiftA g * W) m := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, hgUnitL⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  obtain ⟨m1, r0, r1, UB, U0, L00, L10, hm1, hr01, hUBL, hUBR, hU0L, hU0R,
    hL00, hL10, hLorth, hL_eq, hL0_det, hNoY, hSuppCol, hSuppRow, hW00, hW01, hW10, hW11⟩ :=
    colRayB2_unpack data hKer hW hCol
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  rcases hgDich r0 with hM0 | hP0 <;> rcases hgDich r1 with hM1 | hP1
  · -- **Case 1: Both `r0, r1` are `MonoA` → `ColRayB2 W' m`!**
    obtain ⟨l0, A0, hA0L, hA0R, hColG0⟩ := hM0
    obtain ⟨l1, A1, hA1L, hA1R, hColG1⟩ := hM1
    left
    have hl01 : l0 ≠ l1 := by
      intro hEq; subst hEq
      have hAll0 : ∀ c a, A1 c a = 0 := fun c a => by
        have hz := isMonomialCol_row_zero hgUnitR hA0R hColG0 a c r1 hr01.symm
        simpa [hColG1] using hz
      have h1 := congrFun (congrFun hA1L 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll0] at h1
    have hRowM0 : ∀ a c i', g (c, l0) (a, i') ≠ 0 → i' = r0 := fun a c i' hne => by
      by_contra hi'; exact hne (isMonomialCol_row_zero hgUnitR hA0R hColG0 a c i' hi')
    have hRowM1 : ∀ a c i', g (c, l1) (a, i') ≠ 0 → i' = r1 := fun a c i' hne => by
      by_contra hi'; exact hne (isMonomialCol_row_zero hgUnitR hA1R hColG1 a c i' hi')
    let V0' : CMatrix Qubit Qubit := A0 * U0 * A0ᴴ
    let V1' : CMatrix Qubit Qubit := A1 * U0 * A1ᴴ
    let R00' : CMatrix Qubit Path := fun c p => (A0 * L00) c p.swap
    let R10' : CMatrix Qubit Path := fun c p => (A1 * L10) c p.swap
    have hV0'L : V0'ᴴ * V0' = 1 := by
      calc V0'ᴴ * V0' = A0 * U0ᴴ * (A0ᴴ * A0) * U0 * A0ᴴ := by
            simp only [V0', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = A0 * (U0ᴴ * U0) * A0ᴴ := by rw [hA0L]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hU0L, Matrix.mul_one, hA0R]
    have hV0'R : V0' * V0'ᴴ = 1 := mul_eq_one_comm.mp hV0'L
    have hV1'L : V1'ᴴ * V1' = 1 := by
      calc V1'ᴴ * V1' = A1 * U0ᴴ * (A1ᴴ * A1) * U0 * A1ᴴ := by
            simp only [V1', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = A1 * (U0ᴴ * U0) * A1ᴴ := by rw [hA1L]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hU0L, Matrix.mul_one, hA1R]
    have hV1'R : V1' * V1'ᴴ = 1 := mul_eq_one_comm.mp hV1'L
    have hSwapMul : ∀ (M1 M2 : CMatrix Qubit Path),
        (Matrix.of fun c (p : Path) => M1 c p.swap) * (Matrix.of fun c (p : Path) => M2 c p.swap)ᴴ = M1 * M2ᴴ := by
      intro M1 M2; ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => M1 i p * star (M2 j p))
    have hR00' : R00' * R00'ᴴ = 1 := by
      change (Matrix.of fun c (p : Path) => (A0 * L00) c p.swap) * (Matrix.of fun c (p : Path) => (A0 * L00) c p.swap)ᴴ = 1
      rw [hSwapMul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L00, hL00, Matrix.one_mul, hA0R]
    have hR10' : R10' * R10'ᴴ = 1 := by
      change (Matrix.of fun c (p : Path) => (A1 * L10) c p.swap) * (Matrix.of fun c (p : Path) => (A1 * L10) c p.swap)ᴴ = 1
      rw [hSwapMul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L10, hL10, Matrix.one_mul, hA1R]
    have hRorth' : R00' * R10'ᴴ = 0 := by
      change (Matrix.of fun c (p : Path) => (A0 * L00) c p.swap) * (Matrix.of fun c (p : Path) => (A1 * L10) c p.swap)ᴴ = 0
      rw [hSwapMul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L00, hLorth, Matrix.zero_mul, Matrix.mul_zero]
    have hMulMono : ∀ (l r : Bus) (A : CMatrix Qubit Qubit),
        (∀ a c i', g (c, l) (a, i') ≠ 0 → i' = r) →
        (∀ a c m', g (c, m') (a, r) = if m' = l then A c a else 0) →
        ∀ a b c d q, W' ((c, d), l) ((a, b), q) = ∑ a' : Qubit, A c a' * W ((a', d), r) ((a, b), q) := by
      intro l r A hRow hCol' a b c d q
      change (localLiftA g * W) ((c, d), l) ((a, b), q) = _
      rw [localLiftA_mul_apply, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun a' _ => by rw [hCol' a' c l, if_pos rfl]
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
        have hz : g (c, l) (a', r') = 0 := by by_contra hne; exact hr' (hRow a' c r' hne)
        rw [hz, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ r)).elim
    refine ⟨m1, l0, l1, UB, V0', V1', R00', R10', hm1, hl01, hUBL, hUBR, hV0'L, hV0'R, hV1'L, hV1'R,
      hR00', hR10', hRorth', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr0 hr1
      constructor
      · apply mediatorBlock_swapWholeMatrix_zero
        ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r' _
        by_cases h0 : r' = r0
        · subst h0; apply Finset.sum_eq_zero; intro a' _; rw [hColG0 a' c r, if_neg hr0, zero_mul]
        · by_cases h1 : r' = r1
          · subst h1; apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c r, if_neg hr1, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r') ((a, b), m) = 0 := congrFun (congrFun (hSuppCol r' h0 h1).1 (a', d)) (a, b)
            rw [hz, mul_zero]
      · apply mediatorBlock_swapWholeMatrix_zero
        ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m1) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r' _
        by_cases h0 : r' = r0
        · subst h0; apply Finset.sum_eq_zero; intro a' _; rw [hColG0 a' c r, if_neg hr0, zero_mul]
        · by_cases h1 : r' = r1
          · subst h1; apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c r, if_neg hr1, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r') ((a, b), m1) = 0 := congrFun (congrFun (hSuppCol r' h0 h1).2 (a', d)) (a, b)
            rw [hz, mul_zero]
    · intro c hcm hcm1
      constructor
      · apply mediatorBlock_swapWholeMatrix_zero
        ext ⟨c1, d1⟩ ⟨a, b⟩; change W' ((c1, d1), l0) ((a, b), c) = 0
        rw [hMulMono l0 r0 A0 hRowM0 hColG0]; apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d1), r0) ((a, b), c) = 0 := congrFun (congrFun (hSuppRow c hcm hcm1).1 (a', d1)) (a, b)
        rw [hz, mul_zero]
      · apply mediatorBlock_swapWholeMatrix_zero
        ext ⟨c1, d1⟩ ⟨a, b⟩; change W' ((c1, d1), l1) ((a, b), c) = 0
        rw [hMulMono l1 r1 A1 hRowM1 hColG1]; apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d1), r1) ((a, b), c) = 0 := congrFun (congrFun (hSuppRow c hcm hcm1).2 (a', d1)) (a, b)
        rw [hz, mul_zero]
    · intro a b c d
      change W' ((d, c), l0) ((b, a), m) = UB c 0 * (A0 * L00) d (b, a)
      rw [hMulMono l0 r0 A0 hRowM0 hColG0]; simp_rw [hW00]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · intro a b c d
      change W' ((d, c), l0) ((b, a), m1) = UB c 1 * (V0' * R00') d (a, b)
      rw [hMulMono l0 r0 A0 hRowM0 hColG0]; simp_rw [hW01]
      have hVR : (V0' * R00') d (a, b) = (A0 * (U0 * L00)) d (b, a) := by
        have h : V0' * (A0 * L00) = A0 * (U0 * L00) := by
          calc V0' * (A0 * L00) = A0 * U0 * (A0ᴴ * A0) * L00 := by simp only [V0', Matrix.mul_assoc]
            _ = A0 * (U0 * L00) := by rw [hA0L, Matrix.mul_one, Matrix.mul_assoc]
        simpa [R00', Matrix.mul_apply] using congrFun (congrFun h d) (b, a)
      rw [hVR]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · intro a b c d
      change W' ((d, c), l1) ((b, a), m) = UB c 0 * (A1 * L10) d (b, a)
      rw [hMulMono l1 r1 A1 hRowM1 hColG1]; simp_rw [hW10]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · intro a b c d
      change W' ((d, c), l1) ((b, a), m1) = -(UB c 1 * (V1' * R10') d (a, b))
      rw [hMulMono l1 r1 A1 hRowM1 hColG1]; simp_rw [hW11]
      have hVR : (V1' * R10') d (a, b) = (A1 * (U0 * L10)) d (b, a) := by
        have h : V1' * (A1 * L10) = A1 * (U0 * L10) := by
          calc V1' * (A1 * L10) = A1 * U0 * (A1ᴴ * A1) * L10 := by simp only [V1', Matrix.mul_assoc]
            _ = A1 * (U0 * L10) := by rw [hA1L, Matrix.mul_one, Matrix.mul_assoc]
        simpa [R10', Matrix.mul_apply] using congrFun (congrFun h d) (b, a)
      rw [hVR]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · -- **Case 2: `r0` MonoA, `r1` PairA → `False` via `rayB2_mixed_false`!**
    exfalso
    exact rayB2_mixed_false data hW hg hm1 hr01 hUBL hU0R hL0_det (Or.inl rfl) (Or.inr rfl)
      hSuppCol hW00 (fun a b c d => by rw [hW01, one_mul]) hW10 (fun a b c d => by rw [hW11]; ring) hM0 hP1
  · -- **Case 3: `r0` PairA, `r1` MonoA → `False` via `rayB2_mixed_false`!**
    exfalso
    exact rayB2_mixed_false data hW hg hm1 hr01.symm hUBL hU0R (hL_eq ▸ hL0_det) (Or.inr rfl) (Or.inl rfl)
      (fun r h1 h2 => hSuppCol r h2 h1) hW10 (fun a b c d => by rw [hW11]; ring) hW00
      (fun a b c d => by rw [hW01, one_mul]) hM1 hP0
  · -- **Case 4: Both `r0, r1` are `PairA`!**
    obtain ⟨r'0, k0, k'0, s0, t0, z00, z10, z01, z11, hr'0, hk0, hz00, hz10, hz01, hz11, hzOrth,
      hColG0, hColG0', hRowG0, hRowG0'⟩ := hP0
    obtain ⟨r'1, k1, k'1, s1, t1, w00, w10, w01, w11, hr'1, hk1, hw00, hw10, hw01, hw11, hwOrth,
      hColG1, hColG1', hRowG1, hRowG1'⟩ := hP1
    by_cases hShared : r'0 = r1
    · -- **Case 4a: Shared `PairA` (`r'0 = r1`) → `False` via `rayB2_shared_pairA_false`!**
      exfalso
      subst hShared
      exact rayB2_shared_pairA_false data hW hg hm1 hr01 hUBL hU0L hNoY hL00 hLorth hSuppRow
        hW00 hW01 hW10 hW11 hk0 hz00 hz10 hColG0 hColG0' hRowG0 hRowG0'
    · -- **Case 4b: Both Disjoint `PairA` (`r'0 ≠ r1`) → `ColRayAB4 W' m`!**
      right
      obtain ⟨hr'1_ne0, hr'0_ner'1, hk0_ne1, hk0_ne1', hk0'_ne1, hk0'_ne1'⟩ :=
        pair_pair_disjoint_rows_cols hr01 hShared hk1 hz01 hw00 hw10 hw01
          hColG0 hColG0' hRowG0 hRowG0' hColG1 hColG1'
      -- Step 1: `L6-Master` proves `U0` is `uY`-diagonal (`lam`)!
      have hU0_diag := rayB2_disjoint_pairA_uY_diag data hKer hW hAuto hg hm1 hr01 hUBL hU0L hNoY
        hL00 hL10 hLorth hSuppCol hSuppRow hW00 hW01 hW10 hW11
        hr'0 hShared hk0 hz00 hz10 hz01 hz11 hzOrth hColG0 hColG0' hRowG0 hRowG0'
        hr'1 hk1 hw00 hw10 hw01 hw11 hwOrth hColG1 hColG1' hRowG1 hRowG1'
      obtain ⟨lam, hLamNorm, hU0_eq, hU0_act⟩ := uY_diag_eigenvalues hU0L hU0_diag.1 hU0_diag.2
      obtain ⟨hK0_eq, hK'0_eq⟩ := localLiftA_mul_row_pair g W hk0 hr'0 hColG0 hColG0' hRowG0 hRowG0'
      obtain ⟨hK1_eq, hK'1_eq⟩ := localLiftA_mul_row_pair g W hk1 hr'1 hColG1 hColG1' hRowG1 hRowG1'
      -- Step 2: Forward matter `(m, m1)` + `trace_posDef_mul_uY_diag_ne_zero` forces `s0 = s1`!
      have hs01 : s0 = s1 := by
        have hAnn := (ctx.hAnn W' hW'mem (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
        rw [partialTraceRight_mul_matUnit] at hAnn
        have hSuppW' : ∀ r : Bus, r ≠ k0 → r ≠ k'0 → r ≠ k1 → r ≠ k'1 → mediatorBlock W' r m = 0 := by
          intro r h1 h2 h3 h4; ext ⟨c, d⟩ ⟨a, b⟩
          change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
          rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r' _
          by_cases hr0' : r' = r0
          · subst hr0'; apply Finset.sum_eq_zero; intro a' _; rw [hColG0 a' c r, if_neg h1, if_neg h2, mul_zero, zero_mul]
          · by_cases hr1' : r' = r1
            · subst hr1'; apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c r, if_neg h3, if_neg h4, mul_zero, zero_mul]
            · apply Finset.sum_eq_zero; intro a' _
              have hz : W ((a', d), r') ((a, b), m) = 0 := congrFun (congrFun (hSuppCol r' hr0' hr1').1 (a', d)) (a, b)
              rw [hz, mul_zero]
        have hSub : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
            (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 m1)ᴴ +
             mediatorBlock W' k'0 m * ctx.ω.matrix * (mediatorBlock W' k'0 m1)ᴴ) +
            (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 m1)ᴴ +
             mediatorBlock W' k'1 m * ctx.ω.matrix * (mediatorBlock W' k'1 m1)ᴴ) := by
          have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
              ∑ r ∈ ({k0, k'0, k1, k'1} : Finset Bus),
                mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            rw [hSuppW' r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2, Matrix.zero_mul, Matrix.zero_mul]
          rw [h1, Finset.sum_insert (by simp [hk0, hk0_ne1, hk0_ne1']),
            Finset.sum_insert (by simp [hk0'_ne1, hk0'_ne1']), Finset.sum_pair hk1]; abel
        rw [hSub] at hAnn
        have hEvalPair : ∀ (k k' : Bus) (s t : Qubit) (z0 z1 sgn : ℂ) (L : CMatrix Qubit Path),
            ‖z0‖ = 1 → ‖z1‖ = 1 →
            (∀ c d a b, W' ((c, d), k) ((a, b), m) = uY s c * z0 * UB d 0 * ∑ a', star (uY t a') * L a' (a, b)) →
            (∀ c d a b, W' ((c, d), k) ((a, b), m1) = sgn * (uY s c * z0 * UB d 1 * (lam t * ∑ a', star (uY t a') * L a' (a, b)))) →
            (∀ c d a b, W' ((c, d), k') ((a, b), m) = uY s c * z1 * UB d 0 * ∑ a', star (uY (1 - t) a') * L a' (a, b)) →
            (∀ c d a b, W' ((c, d), k') ((a, b), m1) = sgn * (uY s c * z1 * UB d 1 * (lam (1 - t) * ∑ a', star (uY (1 - t) a') * L a' (a, b)))) →
            ∀ c1 d1 c2 d2,
              (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k m1)ᴴ +
               mediatorBlock W' k' m * ctx.ω.matrix * (mediatorBlock W' k' m1)ᴴ) (c1, d1) (c2, d2) =
              star sgn * (UB d1 0 * star (UB d2 1)) * (uY s c1 * star (uY s c2)) *
                Matrix.trace (L * ctx.ω.matrix * Lᴴ * U0ᴴ) := by
          intro k k' s t z0 z1 sgn L hz0 hz1 hk_m hk_m1 hk'_m hk'_m1 c1 d1 c2 d2
          have hOne : ∀ (row : Bus) (z : ℂ) (u : Qubit), ‖z‖ = 1 →
              (∀ c d a b, W' ((c, d), row) ((a, b), m) = uY s c * z * UB d 0 * ∑ a', star (uY u a') * L a' (a, b)) →
              (∀ c d a b, W' ((c, d), row) ((a, b), m1) = sgn * (uY s c * z * UB d 1 * (lam u * ∑ a', star (uY u a') * L a' (a, b)))) →
              (mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row m1)ᴴ) (c1, d1) (c2, d2) =
                star sgn * (UB d1 0 * star (UB d2 1)) * (uY s c1 * star (uY s c2)) *
                  (star (lam u) * (uYMatᴴ * (L * ctx.ω.matrix * Lᴴ) * uYMat) u u) := by
            intro row z u hz hr_m hr_m1
            have hCore : (uYMatᴴ * (L * ctx.ω.matrix * Lᴴ) * uYMat) u u =
                ∑ p2 : Path, (∑ p1 : Path, (∑ a' : Qubit, star (uY u a') * L a' p1) * ctx.ω.matrix p1 p2) *
                  star (∑ a' : Qubit, star (uY u a') * L a' p2) := by
              simp only [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
                Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            rw [hCore]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
            have hT : ∀ p2 : Path,
                (∑ p1 : Path, W' ((c1, d1), row) (p1, m) * ctx.ω.matrix p1 p2) * star (W' ((c2, d2), row) (p2, m1)) =
                (star sgn * (UB d1 0 * star (UB d2 1)) * (uY s c1 * star (uY s c2)) * star (lam u) * (z * star z)) *
                  ((∑ p1 : Path, (∑ a' : Qubit, star (uY u a') * L a' p1) * ctx.ω.matrix p1 p2) *
                    star (∑ a' : Qubit, star (uY u a') * L a' p2)) := by
              intro ⟨a2, b2⟩
              rw [hr_m1 c2 d2 a2 b2, star_mul', star_mul', star_mul', star_mul', star_mul']
              have hIn : ∑ p1 : Path, W' ((c1, d1), row) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
                  (uY s c1 * z * UB d1 0) * ∑ p1 : Path, (∑ a' : Qubit, star (uY u a') * L a' p1) * ctx.ω.matrix p1 (a2, b2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hr_m c1 d1 a1 b1]; ring
              rw [hIn]; ring
            simp_rw [hT, norm_one_mul_star hz, mul_one, ← Finset.mul_sum]; ring
          rw [Matrix.add_apply, hOne k z0 t hz0 hk_m hk_m1, hOne k' z1 (1 - t) hz1 hk'_m hk'_m1]
          have hTr : Matrix.trace (L * ctx.ω.matrix * Lᴴ * U0ᴴ) =
              star (lam t) * (uYMatᴴ * (L * ctx.ω.matrix * Lᴴ) * uYMat) t t +
              star (lam (1 - t)) * (uYMatᴴ * (L * ctx.ω.matrix * Lᴴ) * uYMat) (1 - t) (1 - t) := by
            have hU0H : U0ᴴ = uYMat * (Matrix.diagonal lam)ᴴ * uYMatᴴ := by
              rw [hU0_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [hU0H]
            calc Matrix.trace (L * ctx.ω.matrix * Lᴴ * (uYMat * (Matrix.diagonal lam)ᴴ * uYMatᴴ))
                = Matrix.trace ((L * ctx.ω.matrix * Lᴴ * uYMat * (Matrix.diagonal lam)ᴴ) * uYMatᴴ) := by
                    simp only [Matrix.mul_assoc]
              _ = Matrix.trace (uYMatᴴ * (L * ctx.ω.matrix * Lᴴ * uYMat * (Matrix.diagonal lam)ᴴ)) :=
                    Matrix.trace_mul_comm _ _
              _ = Matrix.trace ((uYMatᴴ * (L * ctx.ω.matrix * Lᴴ) * uYMat) * (Matrix.diagonal lam)ᴴ) := by
                    simp only [Matrix.mul_assoc]
              _ = _ := by
                    rcases qubit_cases t with rfl | rfl <;>
                      (simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; ring)
          rw [hTr]; ring
        have hK0_m : ∀ c d a b, W' ((c, d), k0) ((a, b), m) = uY s0 c * z00 * UB d 0 * ∑ a', star (uY t0 a') * L00 a' (a, b) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k0) ((a, b), m) = _; rw [hK0_eq]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).1 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring
        have hK0_m1 : ∀ c d a b, W' ((c, d), k0) ((a, b), m1) = 1 * (uY s0 c * z00 * UB d 1 * (lam t0 * ∑ a', star (uY t0 a') * L00 a' (a, b))) := by
          intro c d a b; rw [one_mul]; change (localLiftA g * W) ((c, d), k0) ((a, b), m1) = _; rw [hK0_eq]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).2 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW01]
          have hA := hU0_act t0 (fun b' => L00 b' (a, b))
          have hIn : ∑ a', star (uY t0 a') * (UB d 1 * (U0 * L00) a' (a, b)) =
              UB d 1 * (lam t0 * ∑ b', star (uY t0 b') * L00 b' (a, b)) := by
            rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
          rw [hIn]; ring
        have hK'0_m : ∀ c d a b, W' ((c, d), k'0) ((a, b), m) = uY s0 c * z10 * UB d 0 * ∑ a', star (uY (1 - t0) a') * L00 a' (a, b) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k'0) ((a, b), m) = _; rw [hK'0_eq]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).1 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring
        have hK'0_m1 : ∀ c d a b, W' ((c, d), k'0) ((a, b), m1) = 1 * (uY s0 c * z10 * UB d 1 * (lam (1 - t0) * ∑ a', star (uY (1 - t0) a') * L00 a' (a, b))) := by
          intro c d a b; rw [one_mul]; change (localLiftA g * W) ((c, d), k'0) ((a, b), m1) = _; rw [hK'0_eq]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).2 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW01]
          have hA := hU0_act (1 - t0) (fun b' => L00 b' (a, b))
          have hIn : ∑ a', star (uY (1 - t0) a') * (UB d 1 * (U0 * L00) a' (a, b)) =
              UB d 1 * (lam (1 - t0) * ∑ b', star (uY (1 - t0) b') * L00 b' (a, b)) := by
            rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
          rw [hIn]; ring
        have hK1_m : ∀ c d a b, W' ((c, d), k1) ((a, b), m) = uY s1 c * w00 * UB d 0 * ∑ a', star (uY t1 a') * L10 a' (a, b) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k1) ((a, b), m) = _; rw [hK1_eq]
          have hz : ∀ a', W ((a', d), r'1) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW10]; simp only [Fin.sum_univ_two]; ring
        have hK1_m1 : ∀ c d a b, W' ((c, d), k1) ((a, b), m1) = (-1) * (uY s1 c * w00 * UB d 1 * (lam t1 * ∑ a', star (uY t1 a') * L10 a' (a, b))) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k1) ((a, b), m1) = _; rw [hK1_eq]
          have hz : ∀ a', W ((a', d), r'1) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).2 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW11]
          have hA := hU0_act t1 (fun b' => L10 b' (a, b))
          have hIn : ∑ a', star (uY t1 a') * -(UB d 1 * (U0 * L10) a' (a, b)) =
              -(UB d 1 * (lam t1 * ∑ b', star (uY t1 b') * L10 b' (a, b))) := by
            rw [← hA, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
          rw [hIn]; ring
        have hK'1_m : ∀ c d a b, W' ((c, d), k'1) ((a, b), m) = uY s1 c * w10 * UB d 0 * ∑ a', star (uY (1 - t1) a') * L10 a' (a, b) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k'1) ((a, b), m) = _; rw [hK'1_eq]
          have hz : ∀ a', W ((a', d), r'1) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW10]; simp only [Fin.sum_univ_two]; ring
        have hK'1_m1 : ∀ c d a b, W' ((c, d), k'1) ((a, b), m1) = (-1) * (uY s1 c * w10 * UB d 1 * (lam (1 - t1) * ∑ a', star (uY (1 - t1) a') * L10 a' (a, b))) := by
          intro c d a b; change (localLiftA g * W) ((c, d), k'1) ((a, b), m1) = _; rw [hK'1_eq]
          have hz : ∀ a', W ((a', d), r'1) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).2 (a', d)) (a, b)
          simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW11]
          have hA := hU0_act (1 - t1) (fun b' => L10 b' (a, b))
          have hIn : ∑ a', star (uY (1 - t1) a') * -(UB d 1 * (U0 * L10) a' (a, b)) =
              -(UB d 1 * (lam (1 - t1) * ∑ b', star (uY (1 - t1) b') * L10 b' (a, b))) := by
            rw [← hA, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
          rw [hIn]; ring
        have hD1 : ∃ d1 : Qubit, UB d1 0 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
        have hD2 : ∃ d2 : Qubit, UB d2 1 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h := congrFun (congrFun hUBL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
        obtain ⟨d1, hd1⟩ := hD1; obtain ⟨d2, hd2⟩ := hD2
        have hTr_nz : Matrix.trace (L00 * ctx.ω.matrix * L00ᴴ * U0ᴴ) ≠ 0 :=
          trace_posDef_mul_uY_diag_ne_zero (ctx.ω.positive.mul_mul_conjTranspose_same L00) hL0_det
            hLamNorm hU0_eq hNoY
        have hOuterEq : ∀ c1 c2, uY s0 c1 * star (uY s0 c2) = uY s1 c1 * star (uY s1 c2) := by
          intro c1 c2
          have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
          rw [Matrix.add_apply, Matrix.zero_apply,
            hEvalPair k0 k'0 s0 t0 z00 z10 1 L00 hz00 hz10 hK0_m hK0_m1 hK'0_m hK'0_m1,
            hEvalPair k1 k'1 s1 t1 w00 w10 (-1) L10 hw00 hw10 hK1_m hK1_m1 hK'1_m hK'1_m1,
            ← hL_eq] at hAt
          simp only [star_one, star_neg] at hAt
          have hFac : (UB d1 0 * star (UB d2 1) * Matrix.trace (L00 * ctx.ω.matrix * L00ᴴ * U0ᴴ)) *
              (uY s0 c1 * star (uY s0 c2) - uY s1 c1 * star (uY s1 c2)) = 0 := by linear_combination hAt
          exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
            (mul_ne_zero (mul_ne_zero hd1 (star_ne_zero.mpr hd2)) hTr_nz))
        by_contra hne
        have hAt := hOuterEq 0 1
        have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
        have hDiff : uY 0 0 * star (uY 0 1) - uY 1 0 * star (uY 1 1) = -Complex.I := by
          simp [uY]; ring_nf; rw [inv_pow, hsq]; ring
        rcases qubit_cases s0 with rfl | rfl <;> rcases qubit_cases s1 with rfl | rfl
        · exact hne rfl
        · rw [hAt, sub_self] at hDiff; exact Complex.I_ne_zero (by linear_combination hDiff)
        · rw [← hAt, sub_self] at hDiff; exact Complex.I_ne_zero (by linear_combination hDiff)
        · exact hne rfl
      subst hs01
      -- Step 3: Get partner `RayB2` blocks for BOTH `r'0` and `r'1` via `rayB2_disjoint_pairA_partner`,
      -- and prove `U'0, W0, U'1, W1` are ALL `uY`-diagonal via `rayB2_partner_uY_diag_W`!
      obtain ⟨n0, n0', r''0, UB', U'0, W0, L'00, L'10, sgn', c0, c1, c0', c1',
        hn0_m, hn0_m1, hn0'_m, hn0'_m1, hn0', hr''0, hUB'L, hUB'R, hU'0L, hU'0R, hU'0_noY,
        hW0L, hW0R, hL'00, hL'10, hL'orth, hL'00_eq, hsgn', hc0, hc1, hc0', hc1',
        hSuppColN0, hSuppRowN0, hW'0n0, hW'0n0', hW'1n0, hW'1n0', hEqK0'⟩ :=
        rayB2_disjoint_pairA_partner data hKer hW hAuto hg hm1 hr01 hUBL hU0L hNoY hL00 hL10 hLorth
          hSuppCol hSuppRow hW00 hW01 hr'0 hShared hk0 hz00 hz10 hz01 hz11 hzOrth hColG0 hColG0' hRowG0 hRowG0'
      have hr0_ne_r''0 : r0 ≠ r''0 := by
        intro hEq; subst hEq
        have hz : mediatorBlock W r0 m = 0 := (hSuppRowN0 m hn0_m.symm hn0'_m.symm).2
        have h1 : ∀ a b c d, UB d 0 * L00 c (a, b) = 0 := fun a b c d => by
          rw [← hW00]; exact congrFun (congrFun hz (c, d)) (a, b)
        have hD : ∃ d, UB d 0 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
        obtain ⟨d, hd⟩ := hD
        have hL0 : L00 = 0 := by ext c ⟨a, b⟩; exact (mul_eq_zero.mp (h1 a b c d)).resolve_left hd
        have h10 := congrFun (congrFun hL00 0) 0; simp [hL0] at h10
      obtain ⟨⟨lam', hLam'Norm, hU'0_eq, hU'0_act⟩, ⟨μ, hμNorm, hW0_eq, hW0_act⟩⟩ :=
        rayB2_partner_uY_diag_W data hKer hW hAuto hg hn0_m hn0'_m hn0' hr''0 hUB'L hNoY hLamNorm hU0_eq
          hU'0L hU'0R hU'0_noY hW0L hW0R hL0_det hL'00 hL'10 hL'orth hL'00_eq hsgn' hc0 hc1 hc0' hc1'
          hSuppColN0 hSuppRowN0 hW'0n0 hW'0n0' hW'1n0 hW'1n0' hr0_ne_r''0 hr'0 hk0
          hz00 hz10 hz01 hz11 hzOrth hColG0 hColG0' hRowG0 hRowG0' hEqK0'
      -- Now apply the exact same partner lemma to `r1` (using `-U0`)!
      have hNegU0L : (-U0)ᴴ * (-U0) = 1 := by simpa using hU0L
      have hNegNoY : ∀ γ : ℂ, -U0 ≠ γ • pauliOp 2 := fun γ hEq =>
        hNoY (-γ) (by rw [neg_smul, ← hEq, neg_neg])
      obtain ⟨n1, n1', r''1, UB'', U'1, W1, L''00, L''10, sgn'', d0r, d1r, d0r', d1r',
        hn1_m, hn1_m1, hn1'_m, hn1'_m1, hn1', hr''1, hUB''L, hUB''R, hU'1L, hU'1R, hU'1_noY,
        hW1L, hW1R, hL''00, hL''10, hL''orth, hL''00_eq, hsgn'', hd0r, hd1r, hd0r', hd1r',
        hSuppColN1, hSuppRowN1, hW''0n1, hW''0n1', hW''1n1, hW''1n1', hEqK1'⟩ :=
        rayB2_disjoint_pairA_partner data hKer hW hAuto hg hm1 hr01.symm hUBL hNegU0L hNegNoY hL10 hL00
          (by have h := congrArg Matrix.conjTranspose hLorth; simpa [Matrix.conjTranspose_mul] using h)
          (fun r h1 h2 => hSuppCol r h2 h1) (fun c h1 h2 => (hSuppRow c h1 h2).symm)
          hW10 (fun a b c d => by rw [hW11]; simp only [Matrix.neg_mul, Matrix.neg_apply]; ring)
          hr'1 hr'1_ne0 hk1 hw00 hw10 hw01 hw11 hwOrth hColG1 hColG1' hRowG1 hRowG1'
      have hr1_ne_r''1 : r1 ≠ r''1 := by
        intro hEq; subst hEq
        have hz : mediatorBlock W r1 m = 0 := (hSuppRowN1 m hn1_m.symm hn1'_m.symm).2
        have h1 : ∀ a b c d, UB d 0 * L10 c (a, b) = 0 := fun a b c d => by
          rw [← hW10]; exact congrFun (congrFun hz (c, d)) (a, b)
        have hD : ∃ d, UB d 0 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
        obtain ⟨d, hd⟩ := hD
        have hL0 : L10 = 0 := by ext c ⟨a, b⟩; exact (mul_eq_zero.mp (h1 a b c d)).resolve_left hd
        have h10 := congrFun (congrFun hL10 0) 0; simp [hL0] at h10
      have hNegLamEq : -U0 = uYMat * Matrix.diagonal (fun s => -lam s) * uYMatᴴ := by
        rw [hU0_eq]; ext i j
        simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
        split_ifs <;> ring
      obtain ⟨⟨lam'', hLam''Norm, hU'1_eq, hU'1_act⟩, ⟨ν, hνNorm, hW1_eq, hW1_act⟩⟩ :=
        rayB2_partner_uY_diag_W data hKer hW hAuto hg hn1_m hn1'_m hn1' hr''1 hUB''L hNegNoY
          (fun s => by rw [norm_neg]; exact hLamNorm s) hNegLamEq
          hU'1L hU'1R hU'1_noY hW1L hW1R (hL_eq ▸ hL0_det) hL''00 hL''10 hL''orth hL''00_eq hsgn''
          hd0r hd1r hd0r' hd1r' hSuppColN1 hSuppRowN1 hW''0n1 hW''0n1' hW''1n1 hW''1n1'
          hr1_ne_r''1 hr'1 hk1 hw00 hw10 hw01 hw11 hwOrth hColG1 hColG1' hRowG1 hRowG1' hEqK1'
      -- Step 4: Align `t1` with `t0` so `r a 0 = kA a`, `r a 1 = kB a` share `uA a = if a = 0 then t0 else 1 - t0`!
      let uA : Qubit → Qubit := fun a => if a = 0 then t0 else 1 - t0
      let kA : Qubit → Bus := fun a => if a = 0 then k0 else k'0
      let zA : Qubit → ℂ := fun a => if a = 0 then z00 else z10
      let zA' : Qubit → ℂ := fun a => if a = 0 then z01 else z11
      let kB : Qubit → Bus := fun a => if uA a = t1 then k1 else k'1
      let wB : Qubit → ℂ := fun a => if uA a = t1 then w00 else w10
      let wB' : Qubit → ℂ := fun a => if uA a = t1 then w01 else w11
      have huA_ne : uA 0 ≠ uA 1 := by dsimp only [uA]; rcases qubit_cases t0 with rfl | rfl <;> decide
      have huA_sub : ∀ a, uA (1 - a) = 1 - uA a := fun a => by
        dsimp only [uA]; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases t0 with rfl | rfl <;> decide
      have hkB_ne : kB 0 ≠ kB 1 := by
        dsimp only [kB, uA]; rcases qubit_cases t0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
          simp [hk1, hk1.symm]
      have hzA_norm : ∀ a, ‖zA a‖ = 1 := fun a => by rcases qubit_cases a with rfl | rfl <;> assumption
      have hzA'_norm : ∀ a, ‖zA' a‖ = 1 := fun a => by rcases qubit_cases a with rfl | rfl <;> assumption
      have hwB_norm : ∀ a, ‖wB a‖ = 1 := fun a => by
        dsimp only [wB]; split_ifs <;> assumption
      have hwB'_norm : ∀ a, ‖wB' a‖ = 1 := fun a => by
        dsimp only [wB']; split_ifs <;> assumption
      have hzA_orth : zA 0 * star (zA' 0) + zA 1 * star (zA' 1) = 0 := hzOrth
      have hwB_orth : wB 0 * star (wB' 0) + wB 1 * star (wB' 1) = 0 := by
        dsimp only [wB, wB', uA]
        rcases qubit_cases t0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
          simp only [ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            sub_zero, sub_self] <;> linear_combination hwOrth
      -- Define ONB input kets `ψ a b`: `ψ a 0 p = star (∑ a', star (uY (uA a) a') * L00 a' p)`,
      -- `ψ a 1 p = star (∑ a', star (uY (uA a) a') * L10 a' p)`!
      let ψ : Qubit → Qubit → Path → ℂ := fun a b p =>
        star (∑ a' : Qubit, star (uY (uA a) a') * (if b = 0 then L00 else L10) a' p)
      have hψ_orth : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p =
          if a1 = a2 ∧ b1 = b2 then 1 else 0 := by
        intro a1 b1 a2 b2
        let La := if b1 = 0 then L00 else L10
        let Lb := if b2 = 0 then L00 else L10
        have hIP : ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p =
            ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (uA a1) c1) * (La * Lbᴴ) c1 c2 * uY (uA a2) c2 := by
          simp only [ψ, La, Lb, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, Finset.sum_mul, Finset.mul_sum, star_add, star_mul']
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hIP]
        rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
        · have hLL : La * Lbᴴ = 1 := hL00
          rw [hLL]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, and_true]
          simpa [show uA a1 = uA a2 ↔ a1 = a2 by
            rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
              simp [huA_ne, huA_ne.symm]] using uY_orth (uA a1) (uA a2)
        · have hLL : La * Lbᴴ = 0 := hLorth
          rw [hLL]; simp
        · have hLL : La * Lbᴴ = 0 := by
            have h := congrArg Matrix.conjTranspose hLorth; simpa [Matrix.conjTranspose_mul] using h
          rw [hLL]; simp
        · have hLL : La * Lbᴴ = 1 := hL10
          rw [hLL]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, and_true]
          simpa [show uA a1 = uA a2 ↔ a1 = a2 by
            rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
              simp [huA_ne, huA_ne.symm]] using uY_orth (uA a1) (uA a2)
      -- Exact block evaluations for `kA a` and `kB a` on their 4 active columns!
      have hKA_col : ∀ a c d x y q, W' ((c, d), kA a) ((x, y), q) =
          uY s0 c * zA a * (∑ a', star (uY (uA a) a') * W ((a', d), r0) ((x, y), q)) +
          uY (1 - s0) c * zA' a * (∑ a', star (uY (uA a) a') * W ((a', d), r'0) ((x, y), q)) := by
        intro a c d x y q; rcases qubit_cases a with rfl | rfl
        · exact hK0_eq c d x y q
        · exact hK'0_eq c d x y q
      have hKB_col : ∀ a c d x y q, W' ((c, d), kB a) ((x, y), q) =
          uY s0 c * wB a * (∑ a', star (uY (uA a) a') * W ((a', d), r1) ((x, y), q)) +
          uY (1 - s0) c * wB' a * (∑ a', star (uY (uA a) a') * W ((a', d), r'1) ((x, y), q)) := by
        intro a c d x y q
        dsimp only [kB, wB, wB']
        by_cases hu : uA a = t1
        · rw [if_pos hu, if_pos hu, if_pos hu, hu]; exact hK1_eq c d x y q
        · have hu' : uA a = 1 - t1 := by
            rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases t0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
              simp [uA] at hu ⊢
          rw [if_neg hu, if_neg hu, if_neg hu, hu']; exact hK'1_eq c d x y q
      have hKA_m : ∀ a x y c d, W' ((c, d), kA a) ((x, y), m) = zA a * uY s0 c * UB d 0 * star (ψ a 0 (x, y)) := by
        intro a x y c d; rw [hKA_col]
        have hz : ∀ a', W ((a', d), r'0) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, ψ, ite_true, star_star]
        simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring
      have hKA_m1 : ∀ a x y c d, W' ((c, d), kA a) ((x, y), m1) =
          (zA a * lam (uA a)) * uY s0 c * UB d 1 * star (ψ a 0 (x, y)) := by
        intro a x y c d; rw [hKA_col]
        have hz : ∀ a', W ((a', d), r'0) ((x, y), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'0 hr'0 hShared).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, ψ, ite_true, star_star]
        simp_rw [hW01]
        have hA := hU0_act (uA a) (fun b' => L00 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * (UB d 1 * (U0 * L00) a' (x, y)) =
            UB d 1 * (lam (uA a) * ∑ b', star (uY (uA a) b') * L00 b' (x, y)) := by
          rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      have hKA_n0 : ∀ a x y c d, W' ((c, d), kA a) ((x, y), n0) =
          (zA' a * μ (uA a)) * uY (1 - s0) c * UB' d 0 * star (ψ a 0 (x, y)) := by
        intro a x y c d; rw [hKA_col]
        have hz : ∀ a', W ((a', d), r0) ((x, y), n0) = 0 := fun a' => congrFun (congrFun (hSuppRow n0 hn0_m hn0_m1).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, ite_true, star_star]
        simp_rw [hW'0n0, hL'00_eq]
        have hA := hW0_act (uA a) (fun b' => L00 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * (UB' d 0 * (W0 * L00) a' (x, y)) =
            UB' d 0 * (μ (uA a) * ∑ b', star (uY (uA a) b') * L00 b' (x, y)) := by
          rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      have hKA_n0' : ∀ a x y c d, W' ((c, d), kA a) ((x, y), n0') =
          (sgn' * zA' a * lam' (uA a) * μ (uA a)) * uY (1 - s0) c * UB' d 1 * star (ψ a 0 (x, y)) := by
        intro a x y c d; rw [hKA_col]
        have hz : ∀ a', W ((a', d), r0) ((x, y), n0') = 0 := fun a' => congrFun (congrFun (hSuppRow n0' hn0'_m hn0'_m1).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, ite_true, star_star]
        simp_rw [hW'0n0', hL'00_eq]
        have hA1 := hU'0_act (uA a) (fun b' => (W0 * L00) b' (x, y))
        simp only [Matrix.mul_apply] at hA1
        have hA2 := hW0_act (uA a) (fun b' => L00 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * (sgn' * (UB' d 1 * (U'0 * (W0 * L00)) a' (x, y))) =
            sgn' * UB' d 1 * (lam' (uA a) * (μ (uA a) * ∑ b', star (uY (uA a) b') * L00 b' (x, y))) := by
          rw [← hA2, ← hA1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      have hKB_m : ∀ a x y c d, W' ((c, d), kB a) ((x, y), m) = wB a * uY s0 c * UB d 0 * star (ψ a 1 (x, y)) := by
        intro a x y c d; rw [hKB_col]
        have hz : ∀ a', W ((a', d), r'1) ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
        simp_rw [hW10]; simp only [Fin.sum_univ_two]; ring
      have hKB_m1 : ∀ a x y c d, W' ((c, d), kB a) ((x, y), m1) =
          (-wB a * lam (uA a)) * uY s0 c * UB d 1 * star (ψ a 1 (x, y)) := by
        intro a x y c d; rw [hKB_col]
        have hz : ∀ a', W ((a', d), r'1) ((x, y), m1) = 0 := fun a' => congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
        simp_rw [hW11]
        have hA := hU0_act (uA a) (fun b' => L10 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * -(UB d 1 * (U0 * L10) a' (x, y)) =
            -(UB d 1 * (lam (uA a) * ∑ b', star (uY (uA a) b') * L10 b' (x, y))) := by
          rw [← hA, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      have hKB_n1 : ∀ a x y c d, W' ((c, d), kB a) ((x, y), n1) =
          (wB' a * ν (uA a)) * uY (1 - s0) c * UB'' d 0 * star (ψ a 1 (x, y)) := by
        intro a x y c d; rw [hKB_col]
        have hz : ∀ a', W ((a', d), r1) ((x, y), n1) = 0 := fun a' => congrFun (congrFun (hSuppRow n1 hn1_m hn1_m1).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
        simp_rw [hW''0n1, hL''00_eq]
        have hA := hW1_act (uA a) (fun b' => L10 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * (UB'' d 0 * (W1 * L10) a' (x, y)) =
            UB'' d 0 * (ν (uA a) * ∑ b', star (uY (uA a) b') * L10 b' (x, y)) := by
          rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      have hKB_n1' : ∀ a x y c d, W' ((c, d), kB a) ((x, y), n1') =
          (sgn'' * wB' a * lam'' (uA a) * ν (uA a)) * uY (1 - s0) c * UB'' d 1 * star (ψ a 1 (x, y)) := by
        intro a x y c d; rw [hKB_col]
        have hz : ∀ a', W ((a', d), r1) ((x, y), n1') = 0 := fun a' => congrFun (congrFun (hSuppRow n1' hn1'_m hn1'_m1).2 (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
        simp_rw [hW''0n1', hL''00_eq]
        have hA1 := hU'1_act (uA a) (fun b' => (W1 * L10) b' (x, y))
        simp only [Matrix.mul_apply] at hA1
        have hA2 := hW1_act (uA a) (fun b' => L10 b' (x, y))
        have hIn : ∑ a', star (uY (uA a) a') * (sgn'' * (UB'' d 1 * (U'1 * (W1 * L10)) a' (x, y))) =
            sgn'' * UB'' d 1 * (lam'' (uA a) * (ν (uA a) * ∑ b', star (uY (uA a) b') * L10 b' (x, y))) := by
          rw [← hA2, ← hA1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
        rw [hIn]; ring
      -- Step 5: Assemble the `RowRayAB4 W'` witness for all 4 rows `r a b`!
      let rGrid : Qubit → Qubit → Bus := fun a b => if b = 0 then kA a else kB a
      let ηGrid : Qubit → Qubit → ℂ := fun a b => if b = 0 then zA a else wB a
      let ηBGrid : Qubit → Qubit → ℂ := fun a b => if b = 0 then zA a * lam (uA a) else -wB a * lam (uA a)
      have hrGrid_inj : ∀ a1 b1 a2 b2, rGrid a1 b1 = rGrid a2 b2 → a1 = a2 ∧ b1 = b2 := by
        intro a1 b1 a2 b2 hEq
        rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
        · simp only [rGrid, ite_true] at hEq
          rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
          · exact ⟨rfl, rfl⟩
          · exact (hk0 hEq).elim
          · exact (hk0 hEq.symm).elim
          · exact ⟨rfl, rfl⟩
        · exfalso; simp only [rGrid, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hEq
          rcases qubit_cases a1 with rfl | rfl <;> (dsimp only [kA, kB] at hEq; split_ifs at hEq)
          all_goals first | exact hk0_ne1 hEq | exact hk0_ne1' hEq | exact hk0'_ne1 hEq | exact hk0'_ne1' hEq
        · exfalso; simp only [rGrid, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hEq
          rcases qubit_cases a2 with rfl | rfl <;> (dsimp only [kA, kB] at hEq; split_ifs at hEq)
          all_goals first | exact hk0_ne1 hEq.symm | exact hk0_ne1' hEq.symm | exact hk0'_ne1 hEq.symm | exact hk0'_ne1' hEq.symm
        · simp only [rGrid, show (1 : Qubit) ≠ 0 by decide, ite_false] at hEq
          rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
          · exact ⟨rfl, rfl⟩
          · exact (hkB_ne hEq).elim
          · exact (hkB_ne hEq.symm).elim
          · exact ⟨rfl, rfl⟩
      have hSuppGrid : ∀ k : Bus, (∀ a b, k ≠ rGrid a b) → mediatorBlock W' k m = 0 := by
        intro k hk; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
        have hk0_ne : k ≠ k0 := hk 0 0
        have hk'0_ne : k ≠ k'0 := hk 1 0
        have hk1_ne : k ≠ k1 := by
          by_cases hu : uA 0 = t1
          · simpa [rGrid, kB, hu] using hk 0 1
          · have hu1 : uA 1 = t1 := by
              rcases qubit_cases t0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;> simp [uA] at hu ⊢
            simpa [rGrid, kB, hu1] using hk 1 1
        have hk'1_ne : k ≠ k'1 := by
          by_cases hu : uA 0 = t1
          · have hu1 : uA 1 ≠ t1 := by rw [← hu]; exact huA_ne.symm
            simpa [rGrid, kB, hu1] using hk 1 1
          · simpa [rGrid, kB, hu] using hk 0 1
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r' _
        by_cases h0 : r' = r0
        · subst h0; apply Finset.sum_eq_zero; intro a' _; rw [hColG0 a' c k, if_neg hk0_ne, if_neg hk'0_ne, mul_zero, zero_mul]
        · by_cases h1 : r' = r1
          · subst h1; apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c k, if_neg hk1_ne, if_neg hk'1_ne, mul_zero, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r') ((x, y), m) = 0 := congrFun (congrFun (hSuppCol r' h0 h1).1 (a', d)) (x, y)
            rw [hz, mul_zero]
      let UAs0 : CMatrix Qubit Qubit := fun c i => if i = 0 then uY s0 c else uY (1 - s0) c
      have hUAs0L : UAs0ᴴ * UAs0 = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UAs0]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
          rcases qubit_cases s0 with rfl | rfl
        · simpa using uY_orth 0 0
        · simpa using uY_orth 1 1
        · simpa using uY_orth 0 1
        · simpa using uY_orth 1 0
        · simpa using uY_orth 1 0
        · simpa using uY_orth 0 1
        · simpa using uY_orth 1 1
        · simpa using uY_orth 0 0
      have hUAs0R : UAs0 * UAs0ᴴ = 1 := mul_eq_one_comm.mp hUAs0L
      have hRowsGrid : ∀ a b, RowRayAB4 W' (rGrid a b) := by
        intro a b; left
        rcases qubit_cases b with rfl | rfl
        · refine ⟨fun i j => if i = 0 then (if j = 0 then m else m1) else (if j = 0 then n0 else n0'),
            UAs0, fun i => if i = 0 then UB else UB',
            fun i j => if i = 0 then (if j = 0 then zA a else zA a * lam (uA a))
                       else (if j = 0 then zA' a * μ (uA a) else sgn' * zA' a * lam' (uA a) * μ (uA a)),
            ψ a 0, ?_, hUAs0L, hUAs0R, ?_, ?_, ?_, ?_, ?_⟩
          · intro i1 j1 i2 j2 hEq
            rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases j1 with rfl | rfl <;>
            rcases qubit_cases i2 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl <;>
            (simp only [ite_true, ite_false, show (1 : Qubit) ≠ 0 by decide] at hEq;
             first | exact ⟨rfl, rfl⟩ | exact (hm1 hEq.symm).elim | exact (hm1 hEq).elim |
               exact (hn0_m hEq.symm).elim | exact (hn0_m hEq).elim |
               exact (hn0_m1 hEq.symm).elim | exact (hn0_m1 hEq).elim |
               exact (hn0'_m hEq.symm).elim | exact (hn0'_m hEq).elim |
               exact (hn0'_m1 hEq.symm).elim | exact (hn0'_m1 hEq).elim |
               exact (hn0' hEq.symm).elim | exact (hn0' hEq).elim)
          · intro i; rcases qubit_cases i with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
          · intro i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
              simp [hzA_norm, hzA'_norm, hLamNorm, hLam'Norm, hμNorm,
                show ‖sgn'‖ = 1 by rcases hsgn' with rfl | rfl <;> simp]
          · simpa using hψ_orth a 0 a 0
          · intro q hq; ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kA a) ((x, y), q) = 0; rw [hKA_col]
            have hz0 : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRow q (hq 0 0) (hq 0 1)).1 (a', d)) (x, y)
            have hz1 : ∀ a', W ((a', d), r'0) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRowN0 q (hq 1 0) (hq 1 1)).1 (a', d)) (x, y)
            simp [hz0, hz1]
          · intro i j x y c d
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa [rGrid, UAs0] using hKA_m a x y c d
            · simpa [rGrid, UAs0] using hKA_m1 a x y c d
            · simpa [rGrid, UAs0] using hKA_n0 a x y c d
            · simpa [rGrid, UAs0] using hKA_n0' a x y c d
        · refine ⟨fun i j => if i = 0 then (if j = 0 then m else m1) else (if j = 0 then n1 else n1'),
            UAs0, fun i => if i = 0 then UB else UB'',
            fun i j => if i = 0 then (if j = 0 then wB a else -wB a * lam (uA a))
                       else (if j = 0 then wB' a * ν (uA a) else sgn'' * wB' a * lam'' (uA a) * ν (uA a)),
            ψ a 1, ?_, hUAs0L, hUAs0R, ?_, ?_, ?_, ?_, ?_⟩
          · intro i1 j1 i2 j2 hEq
            rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases j1 with rfl | rfl <;>
            rcases qubit_cases i2 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl <;>
            (simp only [ite_true, ite_false, show (1 : Qubit) ≠ 0 by decide] at hEq;
             first | exact ⟨rfl, rfl⟩ | exact (hm1 hEq.symm).elim | exact (hm1 hEq).elim |
               exact (hn1_m hEq.symm).elim | exact (hn1_m hEq).elim |
               exact (hn1_m1 hEq.symm).elim | exact (hn1_m1 hEq).elim |
               exact (hn1'_m hEq.symm).elim | exact (hn1'_m hEq).elim |
               exact (hn1'_m1 hEq.symm).elim | exact (hn1'_m1 hEq).elim |
               exact (hn1' hEq.symm).elim | exact (hn1' hEq).elim)
          · intro i; rcases qubit_cases i with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
          · intro i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
              simp [hwB_norm, hwB'_norm, hLamNorm, hLam''Norm, hνNorm,
                show ‖sgn''‖ = 1 by rcases hsgn'' with rfl | rfl <;> simp]
          · simpa using hψ_orth a 1 a 1
          · intro q hq; ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kB a) ((x, y), q) = 0; rw [hKB_col]
            have hz0 : ∀ a', W ((a', d), r1) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRow q (hq 0 0) (hq 0 1)).2 (a', d)) (x, y)
            have hz1 : ∀ a', W ((a', d), r'1) ((x, y), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRowN1 q (hq 1 0) (hq 1 1)).1 (a', d)) (x, y)
            simp [hz0, hz1]
          · intro i j x y c d
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa [rGrid, UAs0] using hKB_m a x y c d
            · simpa [rGrid, UAs0] using hKB_m1 a x y c d
            · simpa [rGrid, UAs0] using hKB_n1 a x y c d
            · simpa [rGrid, UAs0] using hKB_n1' a x y c d
      -- Positive diagonal weights `p a = (uYMatᴴ * (L00 * ω * L00ᴴ) * uYMat) (uA a) (uA a) > 0`!
      have hP_pos : ∀ a : Qubit, ∃ pa : ℝ, 0 < pa ∧
          ∑ x1 : Path, ∑ x2 : Path, star (ψ a 0 x1) * ctx.ω.matrix x1 x2 * ψ a 0 x2 = (pa : ℂ) ∧
          ∑ x1 : Path, ∑ x2 : Path, star (ψ a 1 x1) * ctx.ω.matrix x1 x2 * ψ a 1 x2 = (pa : ℂ) := by
        intro a
        have hL0_pos : (L00 * ctx.ω.matrix * L00ᴴ).PosDef := by
          have hPsd := ctx.ω.positive.mul_mul_conjTranspose_same L00
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨hPsd.1, fun v hv => ?_⟩
          have hGe := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPsd).2 v
          refine lt_of_le_of_ne hGe fun h0 => ?_
          have hKer0 : (L00 * ctx.ω.matrix * L00ᴴ).mulVec v = 0 := by
            have hSub := Matrix.posSemidef_iff_dotProduct_mulVec.mp hPsd
            -- If `vᴴ A v = 0` for PSD `A`, then `A v = 0`, contradicting `det A ≠ 0`!
            by_contra hAv
            let y := (L00 * ctx.ω.matrix * L00ᴴ).mulVec v
            have hy_pos : 0 < (star y ⬝ᵥ y).re := by
              have hSum : (star y ⬝ᵥ y).re = ∑ i : Qubit, ‖y i‖ ^ 2 := by
                simp only [dotProduct, Pi.star_apply, Complex.re_sum]
                refine Finset.sum_congr rfl fun i _ => by
                  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              rw [hSum]; by_contra hLe; push_neg at hLe
              have h0i : ∀ i : Qubit, y i = 0 := fun i => by
                have h2 : ‖y i‖ ^ 2 = 0 := by
                  simp only [Fin.sum_univ_two] at hLe
                  rcases qubit_cases i with rfl | rfl <;> nlinarith [sq_nonneg ‖y 0‖, sq_nonneg ‖y 1‖]
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
              exact hAv (funext h0i)
            have hAyy_ge : 0 ≤ (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re :=
              (Complex.nonneg_iff.mp (hSub.2 y)).1
            let t : ℝ := -((star y ⬝ᵥ y).re) / ((star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 1)
            have hQuad := (Complex.nonneg_iff.mp (hSub.2 (v + (t : ℂ) • y))).1
            have hCross : star v ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y = star y ⬝ᵥ y := by
              have hH : ∀ i j, star ((L00 * ctx.ω.matrix * L00ᴴ) j i) = (L00 * ctx.ω.matrix * L00ᴴ) i j :=
                fun i j => congrFun (congrFun hPsd.1.eq i) j
              simp only [y, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Fin.sum_univ_two, hH]; ring
            have hExp : star (v + (t : ℂ) • y) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (v + (t : ℂ) • y) =
                (2 * (t : ℂ)) * (star y ⬝ᵥ y) + ((t : ℂ) ^ 2) * (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y) := by
              simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add,
                Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, ← h0, hCross]; ring
            rw [hExp, Complex.add_re] at hQuad
            have hR1 : ((2 * (t : ℂ)) * (star y ⬝ᵥ y)).re = 2 * t * (star y ⬝ᵥ y).re := by
              have : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
              rw [this, Complex.re_ofReal_mul]
            have hR2 : (((t : ℂ) ^ 2) * (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y)).re =
                t ^ 2 * (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re := by
              have : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [this, Complex.re_ofReal_mul]
            rw [hR1, hR2] at hQuad
            have hDen : 0 < (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 1 := by linarith
            have hVal : 2 * t * (star y ⬝ᵥ y).re + t ^ 2 * (star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re =
                -((star y ⬝ᵥ y).re ^ 2 * ((star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 2)) /
                  ((star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 1) ^ 2 := by
              dsimp only [t]; field_simp [hDen.ne']; ring
            rw [hVal] at hQuad
            have hNeg : -((star y ⬝ᵥ y).re ^ 2 * ((star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 2)) /
                ((star y ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec y).re + 1) ^ 2 < 0 :=
              div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hDen)
            linarith
          exact hL0_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hKer0⟩)
        have hP := (Matrix.posDef_iff_dotProduct_mulVec.mp hL0_pos).2 (x := uY (uA a))
          (fun h0 => uY_ne_zero (uA a) 0 (congrFun h0 0))
        have hReal : (star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a))).im = 0 := by
          have hH := (ctx.ω.positive.mul_mul_conjTranspose_same L00).1.eq
          have hConj : star (star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a))) =
              star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hE := congrFun (congrFun hH i) j; simp only [Matrix.conjTranspose_apply] at hE; rw [hE]; ring
          exact Complex.conj_eq_iff_im.mp hConj
        have hRe : 0 < (star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a))).re := by
          rw [Complex.lt_def] at hP; exact hP.1
        have hEvalL : ∀ (L : CMatrix Qubit Path),
            ∑ x1 : Path, ∑ x2 : Path, (∑ a' : Qubit, star (uY (uA a) a') * L a' x1) * ctx.ω.matrix x1 x2 *
              star (∑ a' : Qubit, star (uY (uA a) a') * L a' x2) =
            star (uY (uA a)) ⬝ᵥ (L * ctx.ω.matrix * Lᴴ).mulVec (uY (uA a)) := by
          intro L
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        have hC : ((star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a))).re : ℂ) =
            star (uY (uA a)) ⬝ᵥ (L00 * ctx.ω.matrix * L00ᴴ).mulVec (uY (uA a)) :=
          Complex.ext rfl hReal.symm
        refine ⟨_, hRe, ?_, ?_⟩
        · simp only [ψ, ite_true, star_star]; rw [hEvalL L00, hC]
        · simp only [ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]; rw [hEvalL L10, ← hL_eq, hC]
      obtain ⟨p0, hp0, hp0_0, hp0_1⟩ := hP_pos 0
      obtain ⟨p1, hp1, hp1_0, hp1_1⟩ := hP_pos 1
      -- Helper to evaluate a single-row rank-1 product forward matter term!
      have hRank1Term : ∀ (row col1 col2 : Bus) (c1 c2 : ℂ) (u1 u2 v1 v2 : Qubit → ℂ) (b : Qubit) (a : Qubit),
          (∀ x y p q, W' ((p, q), row) ((x, y), col1) = c1 * u1 p * v1 q * star (ψ a b (x, y))) →
          (∀ x y p q, W' ((p, q), row) ((x, y), col2) = c2 * u2 p * v2 q * star (ψ a b (x, y))) →
          ∀ p1' q1' p2' q2', (mediatorBlock W' row col1 * ctx.ω.matrix * (mediatorBlock W' row col2)ᴴ) (p1', q1') (p2', q2') =
            (c1 * star c2) * (u1 p1' * star (u2 p2')) * (v1 q1' * star (v2 q2')) *
              (if a = 0 then (p0 : ℂ) else (p1 : ℂ)) := by
        intro row col1 col2 c1 c2 u1 u2 v1 v2 b a h1 h2 p1' q1' p2' q2'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        have hPeq : ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 =
            if a = 0 then (p0 : ℂ) else (p1 : ℂ) := by
          rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
          · simpa using hp0_0
          · simpa using hp0_1
          · simpa using hp1_0
          · simpa using hp1_1
        rw [← hPeq]
        have hStep : ∀ x2 : Path,
            (∑ x1 : Path, W' ((p1', q1'), row) (x1, col1) * ctx.ω.matrix x1 x2) * star (W' ((p2', q2'), row) (x2, col2)) =
            ((c1 * star c2) * (u1 p1' * star (u2 p2')) * (v1 q1' * star (v2 q2'))) *
              (∑ x1 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2) := by
          intro ⟨x2a, x2b⟩; rw [h2 x2a x2b p2' q2', star_mul', star_mul', star_mul', star_star]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨x1a, x1b⟩ _ => by rw [h1 x1a x1b p1' q1']; ring
        simp_rw [hStep, ← Finset.mul_sum]; rw [Finset.sum_comm]
      -- Step 6: Find the Alice partner `(mA, vBA, ηA)` by splitting on `r'1 = r''0` (same vs different `RayB2` block)!
      have hAlicePartner :
          ∃ (mA : Qubit → Bus) (vBA : Qubit → Qubit → ℂ) (ηA : Qubit → Qubit → ℂ),
            (∀ b, mA b ≠ m) ∧
            (∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1) ∧
            (∀ a b, ‖ηA a b‖ = 1) ∧
            (∀ b, ηGrid 0 b * star (ηA 0 b) + ηGrid 1 b * star (ηA 1 b) = 0) ∧
            (∀ a b x y c d, W' ((c, d), rGrid a b) ((x, y), mA b) =
              ηA a b * uY (1 - s0) c * vBA b d * star (ψ a b (x, y))) ∧
            ((mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W' (rGrid a (1 - b)) (mA b) = 0) ∧
            (∀ b, m1 ≠ mA b) := by
        have hD_ex : ∀ (U : CMatrix Qubit Qubit), Uᴴ * U = 1 → ∀ j : Qubit, ∃ d : Qubit, U d j ≠ 0 := by
          intro U hUL j; by_contra hAll; push_neg at hAll
          have h := congrFun (congrFun hUL j) j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
        have hUY_ex : ∀ s : Qubit, ∃ c : Qubit, uY s c ≠ 0 := fun s => ⟨0, uY_ne_zero s 0⟩
        obtain ⟨cA0, hcA0⟩ := hUY_ex s0
        obtain ⟨cA1, hcA1⟩ := hUY_ex (1 - s0)
        obtain ⟨dB0, hdB0⟩ := hD_ex UB hUBL 0
        obtain ⟨dB1, hdB1⟩ := hD_ex UB hUBL 1
        by_cases hSameBlk : r'1 = r''0
        · -- **Subcase II (`r'1 = r''0`, SAME `RayB2` block `{n0, n0'}`):**
          -- First identify `n1, n1'` with `{n0, n0'}` and directly express `kB a` on `n0, n0'` using `W1' := L'10 * L10ᴴ`!
          subst r'1
          have hL'10_L00 : L'10 * L00ᴴ = 0 := by
            have h10 : L'10 * L'00ᴴ = 0 := by
              have h := congrArg Matrix.conjTranspose hL'orth; simpa [Matrix.conjTranspose_mul] using h
            calc L'10 * L00ᴴ = L'10 * ((W0ᴴ * W0) * L00)ᴴ := by rw [hW0L, Matrix.one_mul]
              _ = (L'10 * (W0 * L00)ᴴ) * W0 := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              _ = (L'10 * L'00ᴴ) * W0 := by rw [← hL'00_eq]
              _ = 0 := by rw [h10, Matrix.zero_mul]
          let W1' : CMatrix Qubit Qubit := L'10 * L10ᴴ
          have hCompL := coisom_pair_complete hL00 hL10 hLorth
          have hL'10_eq : L'10 = W1' * L10 := by
            calc L'10 = L'10 * (L00ᴴ * L00 + L10ᴴ * L10) := by rw [hCompL, Matrix.mul_one]
              _ = (L'10 * L00ᴴ) * L00 + (L'10 * L10ᴴ) * L10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
              _ = W1' * L10 := by rw [hL'10_L00, Matrix.zero_mul, zero_add]
          have hW1'R : W1' * W1'ᴴ = 1 := by
            calc W1' * W1'ᴴ = L'10 * (L10ᴴ * L10) * L'10ᴴ := by
                  simp only [W1', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              _ = L'10 * (L00ᴴ * L00 + L10ᴴ * L10) * L'10ᴴ := by
                  rw [Matrix.mul_add, Matrix.add_mul]
                  have h0 : L'10 * (L00ᴴ * L00) * L'10ᴴ = (L'10 * L00ᴴ) * (L00 * L'10ᴴ) := by simp only [Matrix.mul_assoc]
                  rw [h0, hL'10_L00, Matrix.zero_mul, zero_add]
              _ = 1 := by rw [hCompL, Matrix.mul_one, hL'10]
          have hW1'L : W1'ᴴ * W1' = 1 := mul_eq_one_comm.mp hW1'R
          -- Wait: relate `W1'` to `W1`: since `n1 ∈ {n0, n0'}` (as `W` on `r''0, n1` is nonzero!), `W1'` is a scalar multiple of `W1` or `U'0 * W1`, hence `W1'` is ALSO `uY`-diagonal!
          have hn1_in : n1 = n0 ∨ n1 = n0' := by
            by_contra hNe; push_neg at hNe
            have hz : mediatorBlock W r''0 n1 = 0 := (hSuppRowN0 n1 hNe.1 hNe.2).2
            obtain ⟨d, hd⟩ := hD_ex UB'' hUB''L 0
            have hL0 : L''00 = 0 := by
              ext c ⟨x, y⟩; have h1 := congrFun (congrFun hz (c, d)) (x, y)
              change W ((c, d), r''0) ((x, y), n1) = 0 at h1; rw [hW''0n1] at h1
              exact (mul_eq_zero.mp h1).resolve_left hd
            have h1 := congrFun (congrFun hL''00 0) 0; simp [hL0] at h1
          have hW1'_diag : ∃ ν' : Qubit → ℂ, (∀ s, ‖ν' s‖ = 1) ∧ W1' = uYMat * Matrix.diagonal ν' * uYMatᴴ ∧
              (∀ (s : Qubit) (v : Qubit → ℂ),
                ∑ a' : Qubit, star (uY s a') * (∑ b' : Qubit, W1' a' b' * v b') =
                ν' s * ∑ b' : Qubit, star (uY s b') * v b') := by
            rcases hn1_in with hEq | hEq
            · subst hEq
              -- Compare `hW'1n0` and `hW''0n1`: `UB' d 0 * (W1' * L10) c p = UB'' d 0 * (W1 * L10) c p`!
              obtain ⟨d, hd⟩ := hD_ex UB' hUB'L 0
              have hSc : W1' = (UB'' d 0 / UB' d 0) • W1 := by
                have hL : W1' * L10 = (UB'' d 0 / UB' d 0) • (W1 * L10) := by
                  ext c ⟨x, y⟩
                  have h1 := hW'1n0 x y c d; rw [hW''0n1, hL'10_eq, hL''00_eq] at h1
                  simp only [Matrix.smul_apply, smul_eq_mul]
                  calc (W1' * L10) c (x, y) = (UB' d 0)⁻¹ * (UB' d 0 * (W1' * L10) c (x, y)) := by
                        rw [inv_mul_cancel_left₀ hd]
                    _ = (UB' d 0)⁻¹ * (UB'' d 0 * (W1 * L10) c (x, y)) := by rw [← h1]
                    _ = (UB'' d 0 / UB' d 0) * (W1 * L10) c (x, y) := by ring
                calc W1' = (W1' * L10) * L10ᴴ := by rw [Matrix.mul_assoc, hL10, Matrix.mul_one]
                  _ = ((UB'' d 0 / UB' d 0) • (W1 * L10)) * L10ᴴ := by rw [hL]
                  _ = (UB'' d 0 / UB' d 0) • W1 := by rw [Matrix.smul_mul, Matrix.mul_assoc, hL10, Matrix.mul_one]
              have hD01 : (uYMatᴴ * W1' * uYMat) 0 1 = 0 ∧ (uYMatᴴ * W1' * uYMat) 1 0 = 0 := by
                rw [hSc, hW1_eq]; obtain ⟨huL, _⟩ := uYMat_unitary
                have hM : uYMatᴴ * ((UB'' d 0 / UB' d 0) • (uYMat * Matrix.diagonal ν * uYMatᴴ)) * uYMat =
                    (UB'' d 0 / UB' d 0) • Matrix.diagonal ν := by
                  simp only [Matrix.mul_smul, Matrix.smul_mul]
                  congr 1; calc uYMatᴴ * (uYMat * Matrix.diagonal ν * uYMatᴴ) * uYMat
                      = (uYMatᴴ * uYMat) * Matrix.diagonal ν * (uYMatᴴ * uYMat) := by simp only [Matrix.mul_assoc]
                    _ = Matrix.diagonal ν := by rw [huL, Matrix.one_mul, Matrix.mul_one]
                rw [hM]; simp
              exact uY_diag_eigenvalues hW1'L hD01.1 hD01.2
            · subst hEq
              -- Compare `hW'1n0'` and `hW''0n1`: `(-sgn') * UB' d 1 * (U'0 * W1' * L10) = UB'' d 0 * (W1 * L10)`!
              obtain ⟨d, hd⟩ := hD_ex UB' hUB'L 1
              have hsgn'_nz : -sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> simp
              have hSc : U'0 * W1' = (UB'' d 0 / ((-sgn') * UB' d 1)) • W1 := by
                have hL : (U'0 * W1') * L10 = (UB'' d 0 / ((-sgn') * UB' d 1)) • (W1 * L10) := by
                  ext c ⟨x, y⟩
                  have h1 := hW'1n0' x y c d; rw [hW''0n1, hL'10_eq, hL''00_eq, ← Matrix.mul_assoc] at h1
                  simp only [Matrix.smul_apply, smul_eq_mul]
                  have hDen : (-sgn') * UB' d 1 ≠ 0 := mul_ne_zero hsgn'_nz hd
                  calc ((U'0 * W1') * L10) c (x, y) = ((-sgn') * UB' d 1)⁻¹ * (((-sgn') * UB' d 1) * ((U'0 * W1') * L10) c (x, y)) := by
                        rw [inv_mul_cancel_left₀ hDen]
                    _ = ((-sgn') * UB' d 1)⁻¹ * (UB'' d 0 * (W1 * L10) c (x, y)) := by
                        rw [show (-sgn') * UB' d 1 * ((U'0 * W1') * L10) c (x, y) = (-sgn') * (UB' d 1 * ((U'0 * W1') * L10) c (x, y)) by ring, ← h1]
                    _ = (UB'' d 0 / ((-sgn') * UB' d 1)) * (W1 * L10) c (x, y) := by ring
                calc U'0 * W1' = ((U'0 * W1') * L10) * L10ᴴ := by rw [Matrix.mul_assoc, hL10, Matrix.mul_one]
                  _ = ((UB'' d 0 / ((-sgn') * UB' d 1)) • (W1 * L10)) * L10ᴴ := by rw [hL]
                  _ = (UB'' d 0 / ((-sgn') * UB' d 1)) • W1 := by rw [Matrix.smul_mul, Matrix.mul_assoc, hL10, Matrix.mul_one]
              have hW1'eq : W1' = (UB'' d 0 / ((-sgn') * UB' d 1)) • (U'0ᴴ * W1) := by
                calc W1' = (U'0ᴴ * U'0) * W1' := by rw [hU'0L, Matrix.one_mul]
                  _ = U'0ᴴ * (U'0 * W1') := by rw [Matrix.mul_assoc]
                  _ = _ := by rw [hSc, Matrix.mul_smul]
              have hD01 : (uYMatᴴ * W1' * uYMat) 0 1 = 0 ∧ (uYMatᴴ * W1' * uYMat) 1 0 = 0 := by
                rw [hW1'eq, hU'0_eq, hW1_eq]; obtain ⟨huL, huR⟩ := uYMat_unitary
                have hM : uYMatᴴ * ((UB'' d 0 / ((-sgn') * UB' d 1)) •
                    ((uYMat * Matrix.diagonal lam' * uYMatᴴ)ᴴ * (uYMat * Matrix.diagonal ν * uYMatᴴ))) * uYMat =
                    (UB'' d 0 / ((-sgn') * UB' d 1)) • ((Matrix.diagonal lam')ᴴ * Matrix.diagonal ν) := by
                  simp only [Matrix.mul_smul, Matrix.smul_mul]
                  congr 1
                  calc uYMatᴴ * ((uYMat * Matrix.diagonal lam' * uYMatᴴ)ᴴ * (uYMat * Matrix.diagonal ν * uYMatᴴ)) * uYMat
                      = (uYMatᴴ * uYMat) * (Matrix.diagonal lam')ᴴ * (uYMatᴴ * uYMat) * Matrix.diagonal ν * (uYMatᴴ * uYMat) := by
                        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
                    _ = (Matrix.diagonal lam')ᴴ * Matrix.diagonal ν := by rw [huL, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
                rw [hM]; simp
              exact uY_diag_eigenvalues hW1'L hD01.1 hD01.2
          obtain ⟨ν', hν'Norm, _, hW1'_act⟩ := hW1'_diag
          -- Direct block evaluations of `kB a` on `n0` and `n0'`!
          have hKB_n0 : ∀ a x y c d, W' ((c, d), kB a) ((x, y), n0) =
              (wB' a * ν' (uA a)) * uY (1 - s0) c * UB' d 0 * star (ψ a 1 (x, y)) := by
            intro a x y c d; rw [hKB_col]
            have hz : ∀ a', W ((a', d), r1) ((x, y), n0) = 0 := fun a' => congrFun (congrFun (hSuppRow n0 hn0_m hn0_m1).2 (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
            simp_rw [hW'1n0, hL'10_eq]
            have hA := hW1'_act (uA a) (fun b' => L10 b' (x, y))
            have hIn : ∑ a', star (uY (uA a) a') * (UB' d 0 * (W1' * L10) a' (x, y)) =
                UB' d 0 * (ν' (uA a) * ∑ b', star (uY (uA a) b') * L10 b' (x, y)) := by
              rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
            rw [hIn]; ring
          have hKB_n0' : ∀ a x y c d, W' ((c, d), kB a) ((x, y), n0') =
              ((-sgn') * wB' a * lam' (uA a) * ν' (uA a)) * uY (1 - s0) c * UB' d 1 * star (ψ a 1 (x, y)) := by
            intro a x y c d; rw [hKB_col]
            have hz : ∀ a', W ((a', d), r1) ((x, y), n0') = 0 := fun a' => congrFun (congrFun (hSuppRow n0' hn0'_m hn0'_m1).2 (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, ψ, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
            simp_rw [hW'1n0', hL'10_eq]
            have hA1 := hU'0_act (uA a) (fun b' => (W1' * L10) b' (x, y))
            simp only [Matrix.mul_apply] at hA1
            have hA2 := hW1'_act (uA a) (fun b' => L10 b' (x, y))
            have hIn : ∑ a', star (uY (uA a) a') * ((-sgn') * (UB' d 1 * (U'0 * (W1' * L10)) a' (x, y))) =
                (-sgn') * UB' d 1 * (lam' (uA a) * (ν' (uA a) * ∑ b', star (uY (uA a) b') * L10 b' (x, y))) := by
              rw [← hA2, ← hA1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => by simp only [Matrix.mul_apply]; ring
            rw [hIn]; ring
          -- Evaluate the 4 forward matter equations `(m, n0), (m, n0'), (m1, n0), (m1, n0')`!
          have hSupp4 : ∀ (col : Bus), col = m ∨ col = m1 →
              ∀ r : Bus, r ≠ k0 → r ≠ k'0 → r ≠ k1 → r ≠ k'1 → mediatorBlock W' r col = 0 := by
            intro col hcol r h1 h2 h3 h4; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), r) ((x, y), col) = 0
            rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r' _
            by_cases hr0' : r' = r0
            · subst hr0'; apply Finset.sum_eq_zero; intro a' _; rw [hColG0 a' c r, if_neg h1, if_neg h2, mul_zero, zero_mul]
            · by_cases hr1' : r' = r1
              · subst hr1'; apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c r, if_neg h3, if_neg h4, mul_zero, zero_mul]
              · apply Finset.sum_eq_zero; intro a' _
                rcases hcol with hcm | hcm
                · rw [hcm]
                  have hz : W ((a', d), r') ((x, y), m) = 0 := congrFun (congrFun (hSuppCol r' hr0' hr1').1 (a', d)) (x, y)
                  rw [hz, mul_zero]
                · rw [hcm]
                  have hz : W ((a', d), r') ((x, y), m1) = 0 := congrFun (congrFun (hSuppCol r' hr0' hr1').2 (a', d)) (x, y)
                  rw [hz, mul_zero]
          have hSum4 : ∀ (col1 col2 : Bus), (col1 = m ∨ col1 = m1) → col1 ≠ col2 →
              mediatorBlock W' (kA 0) col1 * ctx.ω.matrix * (mediatorBlock W' (kA 0) col2)ᴴ +
              mediatorBlock W' (kA 1) col1 * ctx.ω.matrix * (mediatorBlock W' (kA 1) col2)ᴴ +
              mediatorBlock W' (kB 0) col1 * ctx.ω.matrix * (mediatorBlock W' (kB 0) col2)ᴴ +
              mediatorBlock W' (kB 1) col1 * ctx.ω.matrix * (mediatorBlock W' (kB 1) col2)ᴴ = 0 := by
            intro col1 col2 hcol1 hne
            have hAnn := (ctx.hAnn W' hW'mem (matUnit col1 col2) (data.hB1 col1 col2 hne)).1
            rw [partialTraceRight_mul_matUnit] at hAnn
            have hS : ∑ r : Bus, mediatorBlock W' r col1 * ctx.ω.matrix * (mediatorBlock W' r col2)ᴴ =
                ∑ r ∈ ({kA 0, kA 1, kB 0, kB 1} : Finset Bus),
                  mediatorBlock W' r col1 * ctx.ω.matrix * (mediatorBlock W' r col2)ᴴ := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              have h1 : r ≠ k0 := hr.1
              have h2 : r ≠ k'0 := hr.2.1
              have h3 : r ≠ k1 := by
                by_cases hu : uA 0 = t1
                · simpa [kB, hu] using hr.2.2.1
                · have hu1 : uA 1 = t1 := by
                    rcases qubit_cases t0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;> simp [uA] at hu ⊢
                  simpa [kB, hu1] using hr.2.2.2
              have h4 : r ≠ k'1 := by
                by_cases hu : uA 0 = t1
                · have hu1 : uA 1 ≠ t1 := by rw [← hu]; exact huA_ne.symm
                  simpa [kB, hu1] using hr.2.2.2
                · simpa [kB, hu] using hr.2.2.1
              rw [hSupp4 col1 hcol1 r h1 h2 h3 h4, Matrix.zero_mul, Matrix.zero_mul]
            rw [hS, Finset.sum_insert (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hk0, fun h => (by decide : (0 : Qubit) ≠ 1) (hrGrid_inj 0 0 0 1 h).2,
                  fun h => (by decide : (0 : Qubit) ≠ 1) (hrGrid_inj 0 0 1 1 h).2⟩),
              Finset.sum_insert (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => (by decide : (0 : Qubit) ≠ 1) (hrGrid_inj 1 0 0 1 h).2,
                  fun h => (by decide : (0 : Qubit) ≠ 1) (hrGrid_inj 1 0 1 1 h).2⟩),
              Finset.sum_pair hkB_ne] at hAnn
            simpa only [add_assoc] using hAnn
          obtain ⟨dB'0, hdB'0⟩ := hD_ex UB' hUB'L 0
          obtain ⟨dB'1, hdB'1⟩ := hD_ex UB' hUB'L 1
          let x0 : ℂ := (p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0)))
          let x1 : ℂ := -((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1))))
          let y0 : ℂ := (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)))
          let y1 : ℂ := -((p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1))))
          let ρ : ℂ := star (lam (uA 0)) * lam (uA 1)
          let ρ' : ℂ := lam' (uA 0) * star (lam' (uA 1))
          have hEq1 : (x0 - x1) + (y0 - y1) = 0 := by
            have hAt := congrFun (congrFun (hSum4 m n0 (Or.inl rfl) hn0_m.symm) (cA0, dB0)) (cA1, dB'0)
            simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
            rw [hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 0 0 (hKA_m 0) (hKA_n0 0),
                hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 0 1 (hKA_m 1) (hKA_n0 1),
                hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 1 0 (hKB_m 0) (hKB_n0 0),
                hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 1 1 (hKB_m 1) (hKB_n0 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul'] at hAt
            have hFac : (uY s0 cA0 * star (uY (1 - s0) cA1) * (UB dB0 0 * star (UB' dB'0 0))) * ((x0 - x1) + (y0 - y1)) = 0 := by
              dsimp only [x0, x1, y0, y1]; linear_combination hAt
            exact (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1)) (mul_ne_zero hdB0 (star_ne_zero.mpr hdB'0)))
          have hEq2 : (x0 - ρ' * x1) - (y0 - ρ' * y1) = 0 := by
            have hAt := congrFun (congrFun (hSum4 m n0' (Or.inl rfl) hn0'_m.symm) (cA0, dB0)) (cA1, dB'1)
            simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
            rw [hRank1Term _ m n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 1) 0 0 (hKA_m 0) (hKA_n0' 0),
                hRank1Term _ m n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 1) 0 1 (hKA_m 1) (hKA_n0' 1),
                hRank1Term _ m n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 1) 1 0 (hKB_m 0) (hKB_n0' 0),
                hRank1Term _ m n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 1) 1 1 (hKB_m 1) (hKB_n0' 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg] at hAt
            have hsgn'_nz : star sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> simp
            have hLam'0_nz : star (lam' (uA 0)) ≠ 0 := star_ne_zero.mpr (norm_one_ne_zero (hLam'Norm _))
            have hMul' : star (lam' (uA 0)) * ρ' = star (lam' (uA 1)) := by
              dsimp only [ρ']; rw [← mul_assoc, mul_comm (star (lam' (uA 0))), norm_one_mul_star (hLam'Norm _), one_mul]
            have hFac : (star sgn' * star (lam' (uA 0)) * (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB0 0 * star (UB' dB'1 1))) *
                ((x0 - ρ' * x1) - (y0 - ρ' * y1)) = 0 := by
              dsimp only [x0, x1, y0, y1]
              calc _ = star sgn' * (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB0 0 * star (UB' dB'1 1)) *
                    (star (lam' (uA 0)) * ((p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0))) - (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)))) +
                     (star (lam' (uA 0)) * ρ') * ((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1))) - (p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1))))) := by ring
                _ = 0 := by rw [hMul']; linear_combination hAt
            exact (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn'_nz hLam'0_nz) (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1)))
                (mul_ne_zero hdB0 (star_ne_zero.mpr hdB'1)))
          have hEq3 : (x0 - ρ * x1) - (y0 - ρ * y1) = 0 := by
            have hAt := congrFun (congrFun (hSum4 m1 n0 (Or.inr rfl) hn0_m1.symm) (cA0, dB1)) (cA1, dB'0)
            simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
            rw [hRank1Term _ m1 n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 0) 0 0 (hKA_m1 0) (hKA_n0 0),
                hRank1Term _ m1 n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 0) 0 1 (hKA_m1 1) (hKA_n0 1),
                hRank1Term _ m1 n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 0) 1 0 (hKB_m1 0) (hKB_n0 0),
                hRank1Term _ m1 n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 0) 1 1 (hKB_m1 1) (hKB_n0 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul'] at hAt
            have hLam0_nz : lam (uA 0) ≠ 0 := norm_one_ne_zero (hLamNorm _)
            have hMul : lam (uA 0) * ρ = lam (uA 1) := by
              dsimp only [ρ]; rw [← mul_assoc, norm_one_mul_star (hLamNorm _), one_mul]
            have hFac : (lam (uA 0) * (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB1 1 * star (UB' dB'0 0))) *
                ((x0 - ρ * x1) - (y0 - ρ * y1)) = 0 := by
              dsimp only [x0, x1, y0, y1]
              calc _ = (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB1 1 * star (UB' dB'0 0)) *
                    (lam (uA 0) * ((p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0))) - (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)))) +
                     (lam (uA 0) * ρ) * ((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1))) - (p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1))))) := by ring
                _ = 0 := by rw [hMul]; linear_combination hAt
            exact (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero hLam0_nz (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1)))
                (mul_ne_zero hdB1 (star_ne_zero.mpr hdB'0)))
          have hEq4 : (x0 - ρ * ρ' * x1) + (y0 - ρ * ρ' * y1) = 0 := by
            have hAt := congrFun (congrFun (hSum4 m1 n0' (Or.inr rfl) hn0'_m1.symm) (cA0, dB1)) (cA1, dB'1)
            simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
            rw [hRank1Term _ m1 n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 1) 0 0 (hKA_m1 0) (hKA_n0' 0),
                hRank1Term _ m1 n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 1) 0 1 (hKA_m1 1) (hKA_n0' 1),
                hRank1Term _ m1 n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 1) 1 0 (hKB_m1 0) (hKB_n0' 0),
                hRank1Term _ m1 n0' _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 1) (fun d => UB' d 1) 1 1 (hKB_m1 1) (hKB_n0' 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg] at hAt
            have hsgn'_nz : star sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> simp
            have hLam0_nz : lam (uA 0) ≠ 0 := norm_one_ne_zero (hLamNorm _)
            have hLam'0_nz : star (lam' (uA 0)) ≠ 0 := star_ne_zero.mpr (norm_one_ne_zero (hLam'Norm _))
            have hMul : lam (uA 0) * star (lam' (uA 0)) * (ρ * ρ') = lam (uA 1) * star (lam' (uA 1)) := by
              dsimp only [ρ, ρ']
              calc lam (uA 0) * star (lam' (uA 0)) * (star (lam (uA 0)) * lam (uA 1) * (lam' (uA 0) * star (lam' (uA 1))))
                  = (lam (uA 0) * star (lam (uA 0))) * (lam' (uA 0) * star (lam' (uA 0))) * (lam (uA 1) * star (lam' (uA 1))) := by ring
                _ = lam (uA 1) * star (lam' (uA 1)) := by rw [norm_one_mul_star (hLamNorm _), norm_one_mul_star (hLam'Norm _), one_mul, one_mul]
            have hFac : (star sgn' * (lam (uA 0) * star (lam' (uA 0))) * (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB1 1 * star (UB' dB'1 1))) *
                ((x0 - ρ * ρ' * x1) + (y0 - ρ * ρ' * y1)) = 0 := by
              dsimp only [x0, x1, y0, y1]
              calc _ = star sgn' * (uY s0 cA0 * star (uY (1 - s0) cA1)) * (UB dB1 1 * star (UB' dB'1 1)) *
                    ((lam (uA 0) * star (lam' (uA 0))) * ((p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0))) + (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)))) +
                     (lam (uA 0) * star (lam' (uA 0)) * (ρ * ρ')) * ((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1))) + (p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1))))) := by ring
                _ = 0 := by rw [hMul]; linear_combination hAt
            exact (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn'_nz (mul_ne_zero hLam0_nz hLam'0_nz))
                (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1))) (mul_ne_zero hdB1 (star_ne_zero.mpr hdB'1)))
          -- Solve the 4-equation system: `(x0 = x1 ∧ y0 = y1) ∨ (x0 = ρ' * x1 ∧ y0 = ρ' * y1)`!
          have hSol : (x0 = x1 ∧ y0 = y1) ∨ (x0 = ρ' * x1 ∧ y0 = ρ' * y1) := by
            have hD1 : (ρ - ρ') * (x1 - y1) = 0 := by linear_combination hEq2 - hEq3
            have hD2 : (ρ * ρ' - 1) * (x1 + y1) = 0 := by linear_combination hEq1 - hEq4
            have hS1 : 2 * x0 = (1 + ρ') * x1 + (1 - ρ') * y1 := by linear_combination hEq1 + hEq2
            have hS2 : 2 * y0 = (1 - ρ') * x1 + (1 + ρ') * y1 := by linear_combination hEq1 - hEq2
            rcases mul_eq_zero.mp hD1 with hR | hXY
            · have hρeq : ρ = ρ' := sub_eq_zero.mp hR
              rcases mul_eq_zero.mp hD2 with hSq | hXY2
              · have hρsq : (ρ - 1) * (ρ + 1) = 0 := by rw [← hρeq] at hSq; linear_combination hSq
                rcases mul_eq_zero.mp hρsq with h1 | hNeg
                · have hρ1 : ρ' = 1 := by rw [← hρeq]; exact sub_eq_zero.mp h1
                  rw [hρ1] at hS1 hS2; left; exact ⟨by linear_combination hS1 / 2, by linear_combination hS2 / 2⟩
                · exfalso
                  have hρNeg : ρ = -1 := by linear_combination hNeg
                  exact uY_diag_no_neg_one t0 hLamNorm hU0_eq hNoY (by simpa [ρ, uA] using hρNeg)
              · have hyx : y1 = -x1 := by linear_combination hXY2
                rw [hyx] at hS1 hS2 ⊢; right
                exact ⟨by linear_combination hS1 / 2, by linear_combination hS2 / 2⟩
            · have hyx : y1 = x1 := (sub_eq_zero.mp hXY).symm
              rw [hyx] at hS1 hS2 ⊢; left
              exact ⟨by linear_combination hS1 / 2, by linear_combination hS2 / 2⟩
          -- Helper: if `(p0 : ℂ) * u = -((p1 : ℂ) * v)` with `p0, p1 > 0` and `‖u‖ = ‖v‖ = 1`, then `u + v = 0`!
          have hUnitSum0 : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → (p0 : ℂ) * u = -((p1 : ℂ) * v) → u + v = 0 := by
            intro u v hu hv hEq
            have hN := congrArg norm hEq
            simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le,
              Real.norm_of_nonneg hp1.le, hu, hv, mul_one] at hN
            rw [hN] at hEq
            have hFac : (p1 : ℂ) * (u + v) = 0 := by linear_combination hEq
            exact (mul_eq_zero.mp hFac).resolve_left (Complex.ofReal_ne_zero.mpr hp1.ne')
          rcases hSol with ⟨hx01, hy01⟩ | ⟨hx01, hy01⟩
          · -- `mA 0 = mA 1 = n0`, `vBA 0 = vBA 1 = UB' · 0`!
            refine ⟨fun _ => n0, fun _ d => UB' d 0,
              fun a b => if b = 0 then zA' a * μ (uA a) else wB' a * ν' (uA a),
              fun _ => hn0_m, fun _ => by
                have h := congrFun (congrFun hUB'L 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
              fun a b => by rcases qubit_cases b with rfl | rfl <;> simp [hzA'_norm, hwB'_norm, hμNorm, hν'Norm],
              ?_, ?_, Or.inl ⟨rfl, rfl⟩, fun _ => hn0_m1.symm⟩
            · intro b; rcases qubit_cases b with rfl | rfl
              · simp only [ηGrid, ite_true, star_mul']
                have h := hUnitSum0 (zA 0 * star (zA' 0) * star (μ (uA 0))) (zA 1 * star (zA' 1) * star (μ (uA 1)))
                  (by simp [hzA_norm, hzA'_norm, hμNorm]) (by simp [hzA_norm, hzA'_norm, hμNorm]) hx01
                linear_combination h
              · simp only [ηGrid, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul']
                have h := hUnitSum0 (wB 0 * star (wB' 0) * star (ν' (uA 0))) (wB 1 * star (wB' 1) * star (ν' (uA 1)))
                  (by simp [hwB_norm, hwB'_norm, hν'Norm]) (by simp [hwB_norm, hwB'_norm, hν'Norm]) hy01
                linear_combination h
            · intro a b x y c d; rcases qubit_cases b with rfl | rfl
              · exact hKA_n0 a x y c d
              · exact hKB_n0 a x y c d
          · -- `mA 0 = mA 1 = n0'`, `vBA 0 = vBA 1 = UB' · 1`!
            refine ⟨fun _ => n0', fun _ d => UB' d 1,
              fun a b => if b = 0 then sgn' * zA' a * lam' (uA a) * μ (uA a)
                         else (-sgn') * wB' a * lam' (uA a) * ν' (uA a),
              fun _ => hn0'_m, fun _ => by
                have h := congrFun (congrFun hUB'L 1) 1; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
              fun a b => by
                have hs : ‖sgn'‖ = 1 := by rcases hsgn' with rfl | rfl <;> simp
                rcases qubit_cases b with rfl | rfl <;> simp [hzA'_norm, hwB'_norm, hLam'Norm, hμNorm, hν'Norm, hs],
              ?_, ?_, Or.inl ⟨rfl, rfl⟩, fun _ => hn0'_m1.symm⟩
            · intro b; rcases qubit_cases b with rfl | rfl
              · simp only [ηGrid, ite_true, star_mul']
                have hMul : (p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0)) * star (lam' (uA 0))) =
                    -((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1)) * star (lam' (uA 1)))) := by
                  have h1 := congrArg (fun z => star (lam' (uA 0)) * z) hx01
                  dsimp only [x0, x1, ρ'] at h1
                  have hCancel : star (lam' (uA 0)) * lam' (uA 0) = 1 := by
                    rw [mul_comm]; exact norm_one_mul_star (hLam'Norm _)
                  calc (p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0)) * star (lam' (uA 0)))
                      = star (lam' (uA 0)) * ((p0 : ℂ) * (zA 0 * star (zA' 0) * star (μ (uA 0)))) := by ring
                    _ = star (lam' (uA 0)) * (lam' (uA 0) * star (lam' (uA 1)) * -((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1))))) := h1
                    _ = (star (lam' (uA 0)) * lam' (uA 0)) * -((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1)) * star (lam' (uA 1)))) := by ring
                    _ = -((p1 : ℂ) * (zA 1 * star (zA' 1) * star (μ (uA 1)) * star (lam' (uA 1)))) := by rw [hCancel, one_mul]
                have h := hUnitSum0 _ _ (by simp [hzA_norm, hzA'_norm, hμNorm, hLam'Norm])
                  (by simp [hzA_norm, hzA'_norm, hμNorm, hLam'Norm]) hMul
                linear_combination star sgn' * h
              · simp only [ηGrid, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg]
                have hMul : (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)) * star (lam' (uA 0))) =
                    -((p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1)) * star (lam' (uA 1)))) := by
                  have h1 := congrArg (fun z => star (lam' (uA 0)) * z) hy01
                  dsimp only [y0, y1, ρ'] at h1
                  have hCancel : star (lam' (uA 0)) * lam' (uA 0) = 1 := by
                    rw [mul_comm]; exact norm_one_mul_star (hLam'Norm _)
                  calc (p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)) * star (lam' (uA 0)))
                      = star (lam' (uA 0)) * ((p0 : ℂ) * (wB 0 * star (wB' 0) * star (ν' (uA 0)))) := by ring
                    _ = star (lam' (uA 0)) * (lam' (uA 0) * star (lam' (uA 1)) * -((p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1))))) := h1
                    _ = (star (lam' (uA 0)) * lam' (uA 0)) * -((p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1)) * star (lam' (uA 1)))) := by ring
                    _ = -((p1 : ℂ) * (wB 1 * star (wB' 1) * star (ν' (uA 1)) * star (lam' (uA 1)))) := by rw [hCancel, one_mul]
                have h := hUnitSum0 _ _ (by simp [hwB_norm, hwB'_norm, hν'Norm, hLam'Norm])
                  (by simp [hwB_norm, hwB'_norm, hν'Norm, hLam'Norm]) hMul
                linear_combination (-star sgn') * h
            · intro a b x y c d; rcases qubit_cases b with rfl | rfl
              · exact hKA_n0' a x y c d
              · exact hKB_n0' a x y c d
        · -- **Subcase I (`r'1 ≠ r''0`, DIFFERENT `RayB2` blocks):** `mA 0 = n0`, `mA 1 = n1`!
          have hDisjN0 : ∀ a, mediatorBlock W' (kB a) n0 = 0 := by
            intro a; ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kB a) ((x, y), n0) = 0; rw [hKB_col]
            have hz0 : ∀ a', W ((a', d), r1) ((x, y), n0) = 0 := fun a' =>
              congrFun (congrFun (hSuppRow n0 hn0_m hn0_m1).2 (a', d)) (x, y)
            have hz1 : ∀ a', W ((a', d), r'1) ((x, y), n0) = 0 := fun a' =>
              congrFun (congrFun (hSuppColN0 r'1 hr'0_ner'1.symm hSameBlk).1 (a', d)) (x, y)
            simp [hz0, hz1]
          have hDisjN1 : ∀ a, mediatorBlock W' (kA a) n1 = 0 := by
            intro a; ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), kA a) ((x, y), n1) = 0; rw [hKA_col]
            have hz0 : ∀ a', W ((a', d), r0) ((x, y), n1) = 0 := fun a' =>
              congrFun (congrFun (hSuppRow n1 hn1_m hn1_m1).1 (a', d)) (x, y)
            have hr'0_ne_r''1 : r'0 ≠ r''1 := by
              intro hEq; subst hEq
              -- If `r'0 = r''1`, then `r'0, r'1` are in the same `ColRayB2 W n1` block, so `n0 ∈ {n1, n1'}` → `r'1 ∈ {r'0, r''0}`!
              have hn0_in : n0 = n1 ∨ n0 = n1' := by
                by_contra hNe; push_neg at hNe
                have hz : mediatorBlock W r'0 n0 = 0 := (hSuppRowN1 n0 hNe.1 hNe.2).2
                obtain ⟨d, hd⟩ := hD_ex UB' hUB'L 0
                have hL0 : L'00 = 0 := by
                  ext c ⟨x, y⟩; have h1 := congrFun (congrFun hz (c, d)) (x, y)
                  change W ((c, d), r'0) ((x, y), n0) = 0 at h1; rw [hW'0n0] at h1
                  exact (mul_eq_zero.mp h1).resolve_left hd
                have h1 := congrFun (congrFun hL'00 0) 0; simp [hL0] at h1
              have hz : mediatorBlock W r'1 n0 = 0 := (hSuppColN0 r'1 hr'0_ner'1.symm hSameBlk).1
              rcases hn0_in with hEq' | hEq'
              · subst hEq'
                obtain ⟨d, hd⟩ := hD_ex UB'' hUB''L 0
                have hL0 : L''00 = 0 := by
                  ext c ⟨x, y⟩; have h1 := congrFun (congrFun hz (c, d)) (x, y)
                  change W ((c, d), r'1) ((x, y), n0) = 0 at h1; rw [hW''0n1] at h1
                  exact (mul_eq_zero.mp h1).resolve_left hd
                have h1 := congrFun (congrFun hL''00 0) 0; simp [hL0] at h1
              · subst hEq'
                obtain ⟨d, hd⟩ := hD_ex UB'' hUB''L 1
                have hsgn''_nz : sgn'' ≠ 0 := by rcases hsgn'' with rfl | rfl <;> simp
                have hL0 : U'1 * L''00 = 0 := by
                  ext c ⟨x, y⟩; have h1 := congrFun (congrFun hz (c, d)) (x, y)
                  change W ((c, d), r'1) ((x, y), n0) = 0 at h1; rw [hW''0n1'] at h1
                  exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hsgn''_nz)).resolve_left hd
                have h1 := congrFun (congrFun (show (U'1 * L''00) * (U'1 * L''00)ᴴ = 1 by
                  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L''00, hL''00, Matrix.one_mul, hU'1R]) 0) 0
                simp [hL0] at h1
            have hz1 : ∀ a', W ((a', d), r'0) ((x, y), n1) = 0 := fun a' =>
              congrFun (congrFun (hSuppColN1 r'0 hr'0_ner'1 hr'0_ne_r''1).1 (a', d)) (x, y)
            simp [hz0, hz1]
          -- Forward matter `(m, n0)` forces `ηGrid 0 0 * star (ηA 0 0) + ηGrid 1 0 * star (ηA 1 0) = 0`, and `(m, n1)` forces it for `b = 1`!
          have hOrthN0 : zA 0 * star (zA' 0 * μ (uA 0)) + zA 1 * star (zA' 1 * μ (uA 1)) = 0 := by
            have hAnn := (ctx.hAnn W' hW'mem (matUnit m n0) (data.hB1 m n0 hn0_m.symm)).1
            rw [partialTraceRight_mul_matUnit] at hAnn
            have hS : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n0)ᴴ =
                mediatorBlock W' (kA 0) m * ctx.ω.matrix * (mediatorBlock W' (kA 0) n0)ᴴ +
                mediatorBlock W' (kA 1) m * ctx.ω.matrix * (mediatorBlock W' (kA 1) n0)ᴴ := by
              have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n0)ᴴ =
                  ∑ r ∈ ({kA 0, kA 1} : Finset Bus),
                    mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n0)ᴴ := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                by_cases hB : r = kB 0 ∨ r = kB 1
                · rcases hB with rfl | rfl <;> rw [hDisjN0, Matrix.conjTranspose_zero, Matrix.mul_zero]
                · push_neg at hB
                  have hz : mediatorBlock W' r m = 0 := hSuppGrid r fun a b => by
                    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
                      simp [rGrid, hr.1, hr.2, hB.1, hB.2]
                  rw [hz, Matrix.zero_mul, Matrix.zero_mul]
              rw [h1, Finset.sum_pair (show kA 0 ≠ kA 1 from hk0)]
            rw [hS] at hAnn
            obtain ⟨dB'0, hdB'0⟩ := hD_ex UB' hUB'L 0
            have hAt := congrFun (congrFun hAnn (cA0, dB0)) (cA1, dB'0)
            rw [Matrix.add_apply, Matrix.zero_apply,
              hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 0 0 (hKA_m 0) (hKA_n0 0),
              hRank1Term _ m n0 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB' d 0) 0 1 (hKA_m 1) (hKA_n0 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAt
            have hFac : (uY s0 cA0 * star (uY (1 - s0) cA1) * (UB dB0 0 * star (UB' dB'0 0))) *
                ((p0 : ℂ) * (zA 0 * star (zA' 0 * μ (uA 0))) + (p1 : ℂ) * (zA 1 * star (zA' 1 * μ (uA 1)))) = 0 := by
              linear_combination hAt
            have h0 := (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1)) (mul_ne_zero hdB0 (star_ne_zero.mpr hdB'0)))
            have hEq : (p0 : ℂ) * (zA 0 * star (zA' 0 * μ (uA 0))) = -((p1 : ℂ) * (zA 1 * star (zA' 1 * μ (uA 1)))) := by
              linear_combination h0
            have hN := congrArg norm hEq
            simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hp1.le,
              norm_star, hzA_norm, hzA'_norm, hμNorm, mul_one] at hN
            rw [hN] at h0
            have hF2 : (p1 : ℂ) * (zA 0 * star (zA' 0 * μ (uA 0)) + zA 1 * star (zA' 1 * μ (uA 1))) = 0 := by
              linear_combination h0
            exact (mul_eq_zero.mp hF2).resolve_left (Complex.ofReal_ne_zero.mpr hp1.ne')
          have hOrthN1 : wB 0 * star (wB' 0 * ν (uA 0)) + wB 1 * star (wB' 1 * ν (uA 1)) = 0 := by
            have hAnn := (ctx.hAnn W' hW'mem (matUnit m n1) (data.hB1 m n1 hn1_m.symm)).1
            rw [partialTraceRight_mul_matUnit] at hAnn
            have hS : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n1)ᴴ =
                mediatorBlock W' (kB 0) m * ctx.ω.matrix * (mediatorBlock W' (kB 0) n1)ᴴ +
                mediatorBlock W' (kB 1) m * ctx.ω.matrix * (mediatorBlock W' (kB 1) n1)ᴴ := by
              have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n1)ᴴ =
                  ∑ r ∈ ({kB 0, kB 1} : Finset Bus),
                    mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n1)ᴴ := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                by_cases hA : r = kA 0 ∨ r = kA 1
                · rcases hA with hrk | hrk
                  · rw [hrk, hDisjN1 0, Matrix.conjTranspose_zero, Matrix.mul_zero]
                  · rw [hrk, hDisjN1 1, Matrix.conjTranspose_zero, Matrix.mul_zero]
                · push_neg at hA
                  have hz : mediatorBlock W' r m = 0 := hSuppGrid r fun a b => by
                    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
                      simp [rGrid, hA.1, hA.2, hr.1, hr.2]
                  rw [hz, Matrix.zero_mul, Matrix.zero_mul]
              rw [h1, Finset.sum_pair hkB_ne]
            rw [hS] at hAnn
            obtain ⟨dB''0, hdB''0⟩ := hD_ex UB'' hUB''L 0
            have hAt := congrFun (congrFun hAnn (cA0, dB0)) (cA1, dB''0)
            rw [Matrix.add_apply, Matrix.zero_apply,
              hRank1Term _ m n1 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB'' d 0) 1 0 (hKB_m 0) (hKB_n1 0),
              hRank1Term _ m n1 _ _ (uY s0) (uY (1 - s0)) (fun d => UB d 0) (fun d => UB'' d 0) 1 1 (hKB_m 1) (hKB_n1 1)] at hAt
            simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAt
            have hFac : (uY s0 cA0 * star (uY (1 - s0) cA1) * (UB dB0 0 * star (UB'' dB''0 0))) *
                ((p0 : ℂ) * (wB 0 * star (wB' 0 * ν (uA 0))) + (p1 : ℂ) * (wB 1 * star (wB' 1 * ν (uA 1)))) = 0 := by
              linear_combination hAt
            have h0 := (mul_eq_zero.mp hFac).resolve_left
              (mul_ne_zero (mul_ne_zero hcA0 (star_ne_zero.mpr hcA1)) (mul_ne_zero hdB0 (star_ne_zero.mpr hdB''0)))
            have hEq : (p0 : ℂ) * (wB 0 * star (wB' 0 * ν (uA 0))) = -((p1 : ℂ) * (wB 1 * star (wB' 1 * ν (uA 1)))) := by
              linear_combination h0
            have hN := congrArg norm hEq
            simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hp1.le,
              norm_star, hwB_norm, hwB'_norm, hνNorm, mul_one] at hN
            rw [hN] at h0
            have hF2 : (p1 : ℂ) * (wB 0 * star (wB' 0 * ν (uA 0)) + wB 1 * star (wB' 1 * ν (uA 1))) = 0 := by
              linear_combination h0
            exact (mul_eq_zero.mp hF2).resolve_left (Complex.ofReal_ne_zero.mpr hp1.ne')
          refine ⟨fun b => if b = 0 then n0 else n1,
            fun b d => if b = 0 then UB' d 0 else UB'' d 0,
            fun a b => if b = 0 then zA' a * μ (uA a) else wB' a * ν (uA a),
            fun b => by rcases qubit_cases b with rfl | rfl <;> assumption,
            fun b => by
              rcases qubit_cases b with rfl | rfl
              · have h := congrFun (congrFun hUB'L 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
              · have h := congrFun (congrFun hUB''L 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
            fun a b => by rcases qubit_cases b with rfl | rfl <;> simp [hzA'_norm, hwB'_norm, hμNorm, hνNorm],
            fun b => by rcases qubit_cases b with rfl | rfl; exact hOrthN0; exact hOrthN1,
            fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hKA_n0 a x y c d; exact hKB_n1 a x y c d,
            Or.inr fun a b => by rcases qubit_cases b with rfl | rfl; exact hDisjN0 a; exact hDisjN1 a,
            fun b => by rcases qubit_cases b with rfl | rfl; exact hn0_m1.symm; exact hn1_m1.symm⟩
      -- Step 7: Assemble the complete `ColRayAB4 W' m` witness!
      obtain ⟨mA, vBA, ηA, hmAne, hvBA, hηA, hηAorth, hWA, hDisjA, hm1neA⟩ := hAlicePartner
      refine ⟨rGrid, uY s0, fun d => UB d 0, ηGrid, ψ,
        fun _ => m1, fun d => UB d 1, fun _ => uY s0, ηBGrid,
        mA, uY (1 - s0), vBA, ηA,
        hrGrid_inj, hSuppGrid,
        by simpa using uY_orth s0 s0,
        by have h := congrFun (congrFun hUBL 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
        fun a b => by rcases qubit_cases b with rfl | rfl; exact hzA_norm a; exact hwB_norm a,
        hψ_orth,
        fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hKA_m a x y c d; exact hKB_m a x y c d,
        hRowsGrid,
        by have h := congrFun (congrFun hUBL 1) 1; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
        by have h := congrFun (congrFun hUBL 0) 1; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
        fun _ => hm1,
        fun _ => by simpa using uY_orth s0 s0,
        fun a b => by rcases qubit_cases b with rfl | rfl <;> simp [ηBGrid, hzA_norm, hwB_norm, hLamNorm],
        fun a => by
          simp only [ηGrid, ηBGrid, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg]
          linear_combination star (lam (uA a)) * norm_one_mul_star (hzA_norm a) -
            star (lam (uA a)) * norm_one_mul_star (hwB_norm a),
        fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hKA_m1 a x y c d; exact hKB_m1 a x y c d,
        Or.inl ⟨rfl, rfl⟩,
        by simpa using uY_orth (1 - s0) (1 - s0),
        by simpa [show s0 ≠ 1 - s0 by rcases qubit_cases s0 with rfl | rfl <;> decide] using uY_orth s0 (1 - s0),
        hmAne, hvBA, hηA, hηAorth, hWA, hDisjA, fun _ b => hm1neA b⟩

end B1TypeIIRankGe3RayB2Step

end SixBirdsQGGR.Verdict
