import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Core

/-!
# Cell-1 Automaton Shared-Pair Core (`L3-SharedPair-V11` Infrastructure & Alice-Axis Closure)

Strictly additive child module on top of `HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Core`.
Provides:
1. `ab4_shared_pair_diagA_orth`: universal `DiagA-SignFlip` wrapper forcing `⟨vA2 | vA1⟩ = 0`
   on any shared `PairA` pair with zero other shared input rows (all ranks).
2. `ab4_singleton_overlap_false`: universal single-row overlap contradiction (all ranks).
3. `ab4_row_mulVec_orth_zero`: universal `RowRayAB4` bra orthogonality (all ranks).
4. `ab4_shared_pair_adj_uY`: universal adjoint `|ψ1⟩⟨ψ2|` equation forcing `vA ∥ uY 0 ∨ vA ∥ uY 1`
   via `typeII_M01_quad_re_pos` (all ranks).
5. `ab4_shared_pair_remerge_to_rayB2`: universal full-remerge → `ColRayB2 (localLiftA g * W) m`
   constructor (all ranks).
6. `ab4_shared_pair_mixed_ext_ann`: universal `L3-MixedExt-V11` external annihilation wrapper
   wiring frozen `#226` `typeII_l3_mixed_ext_annihilate` (all ranks).
7. `ab4_shared_pair_half_mono_both_false`: universal half-merge both-`MonoA` exclusion on
   faithful `ctx.ω.matrix.PosDef` (`dim ker(ω) = 0`), via strict Cauchy-Schwarz `‖⟨ψ00|ω|ψ10⟩‖ < 1/4`.
8. `ab4_shared_pair_alice_axis_core`: complete Alice-axis (`{r00, r10}`) remerge → `ColRayB2 W' m`.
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

section B1TypeIIRankGe3RayAB4Shared

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 6F: Universal `DiagA-SignFlip`, Singleton Kill, Adjoint-`uY`, Remerge & `L3-MixedExt-V11` -/

/-- **Universal `DiagA-SignFlip` Wrapper (`ab4_shared_pair_diagA_orth`):**
If two distinct columns `c1 ≠ c2` overlap on a shared `PairA` pair `{r1, r2} → {k0, k1}` of `g`
with weight `1/4` and ZERO shared input rows outside `{r1, r2}`, then `⟨vA2 | vA1⟩ = 0` unconditionally! -/
theorem ab4_shared_pair_diagA_orth
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {c1 c2 r1 r2 k0 k1 : Bus} {s t : Qubit} {z00 z10 z01 z11 : ℂ}
    {η11 η12 η21 η22 : ℂ} {vA1 vB1 vA2 vB2 : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hc12 : c1 ≠ c2) (hr12 : r1 ≠ r2) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1)
    (hColG1 : ∀ a c m', g (c, m') (a, r1) =
      uY s c * (if m' = k0 then z00 * star (uY t a) else if m' = k1 then z10 * star (uY (1 - t) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r2) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t a) else if m' = k1 then z11 * star (uY (1 - t) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hvB1 : ∑ d : Qubit, star (vB1 d) * vB1 d = 1) (hvB2 : ∑ d : Qubit, star (vB2 d) * vB2 d = 1)
    (hη11 : ‖η11‖ = 1) (hη21 : ‖η21‖ = 1)
    (hP1 : ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹)
    (hW11 : ∀ x y c d, W ((c, d), r1) ((x, y), c1) = η11 * vA1 c * vB1 d * star (ψ1 (x, y)))
    (hW12 : ∀ x y c d, W ((c, d), r2) ((x, y), c1) = η12 * vA1 c * vB1 d * star (ψ2 (x, y)))
    (hW21 : ∀ x y c d, W ((c, d), r1) ((x, y), c2) = η21 * vA2 c * vB2 d * star (ψ1 (x, y)))
    (hW22 : ∀ x y c d, W ((c, d), r2) ((x, y), c2) = η22 * vA2 c * vB2 d * star (ψ2 (x, y)))
    (hDisj : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock W r c1 = 0 ∨ mediatorBlock W r c2 = 0) :
    ∑ c : Qubit, star (vA2 c) * vA1 c = 0 := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr12.symm hColG1 hColG2 hRowG0 hRowG1
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have hOffDiagZero : ∀ (k : Bus) (d1 d2 : Qubit), k ≠ k0 → k ≠ k1 →
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 = 0 := by
    intro k d1 d2 hk0 hk1
    by_cases hEx : ∃ r : Bus, ∃ a c : Qubit, g (c, k) (a, r) ≠ 0
    · obtain ⟨r, a0, c0, hGnz⟩ := hEx
      have hr_ne1 : r ≠ r1 := fun hEq => hGnz (by rw [hEq, hColG1 a0 c0 k, if_neg hk0, if_neg hk1, mul_zero])
      have hr_ne2 : r ≠ r2 := fun hEq => hGnz (by rw [hEq, hColG2 a0 c0 k, if_neg hk0, if_neg hk1, mul_zero])
      rcases hgDich r with ⟨l, A, _, hAR, hCG⟩ |
          ⟨r', l0, l1, s', t', w00, w10, w01, w11, hr', hl01, hw00, hw10, hw01, hw11, _, hCG, hCG', hRG0, hRG1⟩
      · have hkl : k = l := by by_contra hne; exact hGnz (by rw [hCG a0 c0 k, if_neg hne])
        subst hkl
        have hRowZ : ∀ q, mediatorBlock W r q = 0 → mediatorBlock W' k q = 0 := by
          intro q hq; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), q) = 0
          rw [localLiftA_mul_apply, Finset.sum_eq_single r]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r) ((x, y), q) = 0 := congrFun (congrFun hq (a', d)) (x, y)
            rw [hz, mul_zero]
          · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
            rw [isMonomialCol_row_zero hgUnitR hAR hCG a' c r0 hr0, zero_mul]
          · intro h0; exact (h0 (Finset.mem_univ r)).elim
        rcases hDisj r hr_ne1 hr_ne2 with hZ | hZ
        · rw [hRowZ c1 hZ, Matrix.zero_mul, Matrix.zero_mul]; simp
        · rw [hRowZ c2 hZ, Matrix.conjTranspose_zero, Matrix.mul_zero]; simp
      · have hk_in : k = l0 ∨ k = l1 := by
          by_contra hN; push_neg at hN; exact hGnz (by rw [hCG a0 c0 k, if_neg hN.1, if_neg hN.2, mul_zero])
        have hG'_nz : g (0, k) (0, r') ≠ 0 := by
          rcases hk_in with hEq | hEq
          · rw [hEq, hCG' 0 0 l0, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _)))
          · rw [hEq, hCG' 0 0 l1, if_neg hl01.symm, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw11) (star_ne_zero.mpr (uY_ne_zero _ _)))
        have hr'_ne1 : r' ≠ r1 := fun hEq => hG'_nz (by rw [hEq, hColG1 0 0 k, if_neg hk0, if_neg hk1, mul_zero])
        have hr'_ne2 : r' ≠ r2 := fun hEq => hG'_nz (by rw [hEq, hColG2 0 0 k, if_neg hk0, if_neg hk1, mul_zero])
        obtain ⟨hL0, hL1⟩ := localLiftA_mul_row_pair g W hl01 hr' hCG hCG' hRG0 hRG1
        have hFactor : ∀ (u1 u2 : Qubit) (B1 B2 : Path → ℂ), u1 ≠ u2 →
            (∀ a1 x, W' ((a1, d1), k) (x, c1) = uY u1 a1 * B1 x) →
            (∀ a2 x, W' ((a2, d2), k) (x, c2) = uY u2 a2 * B2 x) →
            ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
              (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 = 0 := by
          intro u1 u2 B1 B2 hu12 hF1 hF2
          have hStep : ∀ a1 a2, (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) =
              (uY u1 a1 * star (uY u2 a2)) * (∑ x1 : Path, ∑ x2 : Path, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2)) := by
            intro a1 a2
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, hF1, hF2, star_mul']
            simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
          simp_rw [hStep]
          have hSep : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
              ((uY u1 a1 * star (uY u2 a2)) * (∑ x1 : Path, ∑ x2 : Path, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2))) * uY s a2 =
              (∑ a1 : Qubit, star (uY s a1) * uY u1 a1) * (∑ a2 : Qubit, star (uY u2 a2) * uY s a2) *
              (∑ x1 : Path, ∑ x2 : Path, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2)) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSep]
          by_cases hs1 : s = u1
          · subst hs1
            have hO : ∑ a2 : Qubit, star (uY u2 a2) * uY s a2 = 0 := by simpa [hu12.symm] using uY_orth u2 s
            rw [hO, mul_zero, zero_mul]
          · have hO : ∑ a1 : Qubit, star (uY s a1) * uY u1 a1 = 0 := by simpa [hs1] using uY_orth s u1
            rw [hO, zero_mul, zero_mul]
        have hs'_ne : s' ≠ 1 - s' := by rcases qubit_cases s' with rfl | rfl <;> decide
        have hKillRow : ∀ (u0 : Qubit) (wA wB : ℂ),
            (∀ a d x y q, W' ((a, d), k) ((x, y), q) =
              uY s' a * wA * (∑ a' : Qubit, star (uY u0 a') * W ((a', d), r) ((x, y), q)) +
              uY (1 - s') a * wB * (∑ a' : Qubit, star (uY u0 a') * W ((a', d), r') ((x, y), q))) →
            ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
              (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 = 0 := by
          intro u0 wA wB hRowK
          rcases hDisj r hr_ne1 hr_ne2 with hrC1 | hrC2 <;> rcases hDisj r' hr'_ne1 hr'_ne2 with hr'C1 | hr'C2
          · have hz : mediatorBlock W' k c1 = 0 := by
              ext ⟨a, d⟩ ⟨x, y⟩; change W' ((a, d), k) ((x, y), c1) = 0; rw [hRowK]
              have h1 : ∀ a', W ((a', d), r) ((x, y), c1) = 0 := fun a' => congrFun (congrFun hrC1 (a', d)) (x, y)
              have h2 : ∀ a', W ((a', d), r') ((x, y), c1) = 0 := fun a' => congrFun (congrFun hr'C1 (a', d)) (x, y)
              simp [h1, h2]
            rw [hz, Matrix.zero_mul, Matrix.zero_mul]; simp
          · refine hFactor (1 - s') s'
              (fun p => wB * ∑ a', star (uY u0 a') * W ((a', d1), r') (p, c1))
              (fun p => wA * ∑ a', star (uY u0 a') * W ((a', d2), r) (p, c2)) hs'_ne.symm ?_ ?_
            · intro a1 ⟨x, y⟩; rw [hRowK]
              have h1 : ∀ a', W ((a', d1), r) ((x, y), c1) = 0 := fun a' => congrFun (congrFun hrC1 (a', d1)) (x, y)
              simp [h1, mul_assoc]
            · intro a2 ⟨x, y⟩; rw [hRowK]
              have h2 : ∀ a', W ((a', d2), r') ((x, y), c2) = 0 := fun a' => congrFun (congrFun hr'C2 (a', d2)) (x, y)
              simp [h2, mul_assoc]
          · refine hFactor s' (1 - s')
              (fun p => wA * ∑ a', star (uY u0 a') * W ((a', d1), r) (p, c1))
              (fun p => wB * ∑ a', star (uY u0 a') * W ((a', d2), r') (p, c2)) hs'_ne ?_ ?_
            · intro a1 ⟨x, y⟩; rw [hRowK]
              have h1 : ∀ a', W ((a', d1), r') ((x, y), c1) = 0 := fun a' => congrFun (congrFun hr'C1 (a', d1)) (x, y)
              simp [h1, mul_assoc]
            · intro a2 ⟨x, y⟩; rw [hRowK]
              have h2 : ∀ a', W ((a', d2), r) ((x, y), c2) = 0 := fun a' => congrFun (congrFun hrC2 (a', d2)) (x, y)
              simp [h2, mul_assoc]
          · have hz : mediatorBlock W' k c2 = 0 := by
              ext ⟨a, d⟩ ⟨x, y⟩; change W' ((a, d), k) ((x, y), c2) = 0; rw [hRowK]
              have h1 : ∀ a', W ((a', d), r) ((x, y), c2) = 0 := fun a' => congrFun (congrFun hrC2 (a', d)) (x, y)
              have h2 : ∀ a', W ((a', d), r') ((x, y), c2) = 0 := fun a' => congrFun (congrFun hr'C2 (a', d)) (x, y)
              simp [h1, h2]
            rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]; simp
        rcases hk_in with rfl | rfl
        · exact hKillRow t' w00 w01 (fun a d x y q => hL0 a d x y q)
        · exact hKillRow (1 - t') w10 w11 (fun a d x y q => hL1 a d x y q)
    · push_neg at hEx
      have hz : mediatorBlock W' k c1 = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), c1) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro a' _; rw [hEx r a' c, zero_mul]
      rw [hz, Matrix.zero_mul, Matrix.zero_mul]; simp
  let α1 : ℂ := ∑ a : Qubit, star (uY t a) * vA1 a
  let β1 : ℂ := ∑ a : Qubit, star (uY (1 - t) a) * vA1 a
  let α2 : ℂ := ∑ a : Qubit, star (uY t a) * vA2 a
  let β2 : ℂ := ∑ a : Qubit, star (uY (1 - t) a) * vA2 a
  have hDiagK : ∀ (k : Bus) (d1 d2 : Qubit) (w1 w2 γ1 γ2 : ℂ),
      (∀ a x y, W' ((a, d1), k) ((x, y), c1) =
        uY s a * (w1 * η11 * γ1 * vB1 d1 * star (ψ1 (x, y))) +
        uY (1 - s) a * (w2 * η12 * γ1 * vB1 d1 * star (ψ2 (x, y)))) →
      (∀ a x y, W' ((a, d2), k) ((x, y), c2) =
        uY s a * (w1 * η21 * γ2 * vB2 d2 * star (ψ1 (x, y))) +
        uY (1 - s) a * (w2 * η22 * γ2 * vB2 d2 * star (ψ2 (x, y)))) →
      ‖w1‖ = 1 →
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 =
      (4 : ℂ)⁻¹ * (η11 * star η21) * (vB1 d1 * star (vB2 d2)) * (γ1 * star γ2) := by
    intro k d1 d2 w1 w2 γ1 γ2 hF1 hF2 hw1
    have h1 : ∀ a1 a2, (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) =
        ∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k) (x1, c1) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k) (x2, c2)) := by
      intro a1 a2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [h1]
    have hSwap : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k) (x1, c1) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k) (x2, c2))) * uY s a2 =
        ∑ x1 : Path, ∑ x2 : Path,
          (∑ a1 : Qubit, star (uY s a1) * W' ((a1, d1), k) (x1, c1)) * ctx.ω.matrix x1 x2 *
          star (∑ a2 : Qubit, star (uY s a2) * W' ((a2, d2), k) (x2, c2)) := by
      have hPull : ∀ x1 x2,
          (∑ a1 : Qubit, star (uY s a1) * W' ((a1, d1), k) (x1, c1)) * ctx.ω.matrix x1 x2 *
          star (∑ a2 : Qubit, star (uY s a2) * W' ((a2, d2), k) (x2, c2)) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
            (W' ((a1, d1), k) (x1, c1) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k) (x2, c2))) * uY s a2 := by
        intro x1 x2; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hPull]
      calc ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k) (x1, c1) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k) (x2, c2))) * uY s a2
          = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x1 : Path, ∑ x2 : Path, star (uY s a1) *
              (W' ((a1, d1), k) (x1, c1) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k) (x2, c2))) * uY s a2 := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
    rw [hSwap]
    have hProj1 : ∀ p : Path, ∑ a1 : Qubit, star (uY s a1) * W' ((a1, d1), k) (p, c1) =
        w1 * η11 * γ1 * vB1 d1 * star (ψ1 p) := by
      intro ⟨x, y⟩; simp_rw [hF1]
      have hS : ∑ a1 : Qubit, star (uY s a1) *
          (uY s a1 * (w1 * η11 * γ1 * vB1 d1 * star (ψ1 (x, y))) +
           uY (1 - s) a1 * (w2 * η12 * γ1 * vB1 d1 * star (ψ2 (x, y)))) =
          (∑ a1 : Qubit, star (uY s a1) * uY s a1) * (w1 * η11 * γ1 * vB1 d1 * star (ψ1 (x, y))) +
          (∑ a1 : Qubit, star (uY s a1) * uY (1 - s) a1) * (w2 * η12 * γ1 * vB1 d1 * star (ψ2 (x, y))) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hS, huY_self s, huY_orth_ne s]; ring
    have hProj2 : ∀ p : Path, ∑ a2 : Qubit, star (uY s a2) * W' ((a2, d2), k) (p, c2) =
        w1 * η21 * γ2 * vB2 d2 * star (ψ1 p) := by
      intro ⟨x, y⟩; simp_rw [hF2]
      have hS : ∑ a2 : Qubit, star (uY s a2) *
          (uY s a2 * (w1 * η21 * γ2 * vB2 d2 * star (ψ1 (x, y))) +
           uY (1 - s) a2 * (w2 * η22 * γ2 * vB2 d2 * star (ψ2 (x, y)))) =
          (∑ a2 : Qubit, star (uY s a2) * uY s a2) * (w1 * η21 * γ2 * vB2 d2 * star (ψ1 (x, y))) +
          (∑ a2 : Qubit, star (uY s a2) * uY (1 - s) a2) * (w2 * η22 * γ2 * vB2 d2 * star (ψ2 (x, y))) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hS, huY_self s, huY_orth_ne s]; ring
    simp_rw [hProj1, hProj2]
    have hPull : ∑ x1 : Path, ∑ x2 : Path, (w1 * η11 * γ1 * vB1 d1 * star (ψ1 x1)) * ctx.ω.matrix x1 x2 *
        star (w1 * η21 * γ2 * vB2 d2 * star (ψ1 x2)) =
        (w1 * star w1) * (η11 * star η21) * (vB1 d1 * star (vB2 d2)) * (γ1 * star γ2) *
        (∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
      simp only [star_mul', star_star]; ring
    rw [hPull, norm_one_mul_star hw1, hP1]; ring
  have hAnn := (ctx.hAnn W' hW'mem (matUnit c1 c2) (data.hB1 c1 c2 hc12)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB1
  obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvB2
  have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
      (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 = 0 := by
    have h0 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (∑ k : Bus, mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 = 0 := by
      rw [hAnn]; simp
    rw [← h0]
    have hSwap2 : ∀ a1 a2, star (uY s a1) *
        (∑ k : Bus, mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 =
        ∑ k : Bus, star (uY s a1) *
          (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 := by
      intro a1 a2; simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hSwap2]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
  have hOnlyTwo : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
      (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 =
      (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (mediatorBlock W' k0 c1 * ctx.ω.matrix * (mediatorBlock W' k0 c2)ᴴ) (a1, d1) (a2, d2) * uY s a2) +
      (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (mediatorBlock W' k1 c1 * ctx.ω.matrix * (mediatorBlock W' k1 c2)ᴴ) (a1, d1) (a2, d2) * uY s a2) := by
    have hSub : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
        (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 =
        ∑ k ∈ ({k0, k1} : Finset Bus), ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
          (mediatorBlock W' k c1 * ctx.ω.matrix * (mediatorBlock W' k c2)ᴴ) (a1, d1) (a2, d2) * uY s a2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hOffDiagZero k d1 d2 hk.1 hk.2
    rw [hSub, Finset.sum_pair hk01]
  rw [hOnlyTwo] at hSand
  have hK0_c1 : ∀ a x y, W' ((a, d1), k0) ((x, y), c1) =
      uY s a * (z00 * η11 * α1 * vB1 d1 * star (ψ1 (x, y))) +
      uY (1 - s) a * (z01 * η12 * α1 * vB1 d1 * star (ψ2 (x, y))) := by
    intro a x y; change (localLiftA g * W) ((a, d1), k0) ((x, y), c1) = _; rw [hK0]
    simp_rw [hW11, hW12]; dsimp only [α1]; simp only [Fin.sum_univ_two]; ring
  have hK0_c2 : ∀ a x y, W' ((a, d2), k0) ((x, y), c2) =
      uY s a * (z00 * η21 * α2 * vB2 d2 * star (ψ1 (x, y))) +
      uY (1 - s) a * (z01 * η22 * α2 * vB2 d2 * star (ψ2 (x, y))) := by
    intro a x y; change (localLiftA g * W) ((a, d2), k0) ((x, y), c2) = _; rw [hK0]
    simp_rw [hW21, hW22]; dsimp only [α2]; simp only [Fin.sum_univ_two]; ring
  have hK1_c1 : ∀ a x y, W' ((a, d1), k1) ((x, y), c1) =
      uY s a * (z10 * η11 * β1 * vB1 d1 * star (ψ1 (x, y))) +
      uY (1 - s) a * (z11 * η12 * β1 * vB1 d1 * star (ψ2 (x, y))) := by
    intro a x y; change (localLiftA g * W) ((a, d1), k1) ((x, y), c1) = _; rw [hK1]
    simp_rw [hW11, hW12]; dsimp only [β1]; simp only [Fin.sum_univ_two]; ring
  have hK1_c2 : ∀ a x y, W' ((a, d2), k1) ((x, y), c2) =
      uY s a * (z10 * η21 * β2 * vB2 d2 * star (ψ1 (x, y))) +
      uY (1 - s) a * (z11 * η22 * β2 * vB2 d2 * star (ψ2 (x, y))) := by
    intro a x y; change (localLiftA g * W) ((a, d2), k1) ((x, y), c2) = _; rw [hK1]
    simp_rw [hW21, hW22]; dsimp only [β2]; simp only [Fin.sum_univ_two]; ring
  rw [hDiagK k0 d1 d2 z00 z01 α1 α2 hK0_c1 hK0_c2 hz00,
      hDiagK k1 d1 d2 z10 z11 β1 β2 hK1_c1 hK1_c2 hz10] at hSand
  have hComp : α1 * star α2 + β1 * star β2 = ∑ c : Qubit, star (vA2 c) * vA1 c := by
    have hI : ∀ a1 a2 : Qubit, uY t a1 * star (uY t a2) + uY (1 - t) a1 * star (uY (1 - t) a2) =
        if a1 = a2 then 1 else 0 := fun a1 a2 => uY_complete t a1 a2
    calc α1 * star α2 + β1 * star β2
        = ∑ a1 : Qubit, ∑ a2 : Qubit, star (vA2 a1) *
            (uY t a1 * star (uY t a2) + uY (1 - t) a1 * star (uY (1 - t) a2)) * vA1 a2 := by
            dsimp only [α1, α2, β1, β2]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (vA2 a1) * (if a1 = a2 then 1 else 0) * vA1 a2 := by
            simp_rw [hI]
      _ = ∑ c : Qubit, star (vA2 c) * vA1 c := by
            simp only [Fin.sum_univ_two, ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
              ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  have hFac : ((4 : ℂ)⁻¹ * (η11 * star η21) * (vB1 d1 * star (vB2 d2))) * (∑ c : Qubit, star (vA2 c) * vA1 c) = 0 := by
    rw [← hComp]; linear_combination hSand
  exact (mul_eq_zero.mp hFac).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη11) (star_ne_zero.mpr (norm_one_ne_zero hη21))))
      (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))

/-- **Universal Singleton-Overlap Contradiction (`ab4_singleton_overlap_false`):**
If two distinct columns `c1 ≠ c2` of `V ∈ ctx.G` overlap ONLY on one output row `l0`, where both
blocks are rank-1 product blocks with unit vectors and `⟨ψ|ω|ψ⟩ = 1/4`, then `False`. -/
theorem ab4_singleton_overlap_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {V : JointMat} (hV : V ∈ ctx.G)
    {c1 c2 l0 : Bus} {η1 η2 : ℂ} {u1 w1 u2 w2 : Qubit → ℂ} {ψ : Path → ℂ}
    (hc12 : c1 ≠ c2) (hη1 : ‖η1‖ = 1) (hη2 : ‖η2‖ = 1)
    (hu1 : ∑ c : Qubit, star (u1 c) * u1 c = 1) (hw1 : ∑ d : Qubit, star (w1 d) * w1 d = 1)
    (hu2 : ∑ c : Qubit, star (u2 c) * u2 c = 1) (hw2 : ∑ d : Qubit, star (w2 d) * w2 d = 1)
    (hP : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2 = (4 : ℂ)⁻¹)
    (hV1 : ∀ x y c d, V ((c, d), l0) ((x, y), c1) = η1 * u1 c * w1 d * star (ψ (x, y)))
    (hV2 : ∀ x y c d, V ((c, d), l0) ((x, y), c2) = η2 * u2 c * w2 d * star (ψ (x, y)))
    (hDisj : ∀ k : Bus, k ≠ l0 → mediatorBlock V k c1 = 0 ∨ mediatorBlock V k c2 = 0) :
    False := by
  have hAnn := (ctx.hAnn V hV (matUnit c1 c2) (data.hB1 c1 c2 hc12)).1
  rw [partialTraceRight_mul_matUnit, Finset.sum_eq_single l0] at hAnn
  · obtain ⟨a1, ha1⟩ := unit_vec_ne_zero hu1
    obtain ⟨b1, hb1⟩ := unit_vec_ne_zero hw1
    obtain ⟨a2, ha2⟩ := unit_vec_ne_zero hu2
    obtain ⟨b2, hb2⟩ := unit_vec_ne_zero hw2
    have hAt := congrFun (congrFun hAnn (a1, b1)) (a2, b2)
    rw [ab4_rank1_matter_term hP hV1 hV2 a1 b1 a2 b2, Matrix.zero_apply] at hAt
    have hNZ : (4 : ℂ)⁻¹ * (η1 * star η2) * (u1 a1 * star (u2 a2)) * (w1 b1 * star (w2 b2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη1)
        (star_ne_zero.mpr (norm_one_ne_zero hη2)))) (mul_ne_zero ha1 (star_ne_zero.mpr ha2)))
        (mul_ne_zero hb1 (star_ne_zero.mpr hb2))
    exact hNZ hAt
  · intro k _ hk; rcases hDisj k hk with hZ | hZ
    · rw [hZ, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hZ, Matrix.conjTranspose_zero, Matrix.mul_zero]
  · intro h0; exact (h0 (Finset.mem_univ l0)).elim

omit [Fintype B] [Nonempty B] in
/-- Helper: on a `RowRayAB4 W row` row containing column `c0` with bra `star (ψ p)`, EVERY column `c`
orthogonalizes any ket `ψ' ⊥ ψ`, i.e., `∑ p, W ((a', d), row) (p, c) * ψ' p = 0`. -/
lemma ab4_row_mulVec_orth_zero
    {W : JointMat} {row c0 c : Bus} {η0 : ℂ} {u0 w0 : Qubit → ℂ} {ψ ψ' : Path → ℂ}
    (hRow : RowRayAB4 W row) (hη0 : ‖η0‖ = 1)
    (hu0 : ∑ a : Qubit, star (u0 a) * u0 a = 1) (hw0 : ∑ d : Qubit, star (w0 d) * w0 d = 1)
    (hψ0 : ∑ p : Path, star (ψ p) * ψ p = 1) (hOrth : ∑ p : Path, star (ψ p) * ψ' p = 0)
    (hWc0 : ∀ x y a d, W ((a, d), row) ((x, y), c0) = η0 * u0 a * w0 d * star (ψ (x, y))) :
    ∀ a' d, ∑ p : Path, W ((a', d), row) (p, c) * ψ' p = 0 := by
  intro a' d
  have hFromA : ∀ (U : JointMat) (u0' w0' : Qubit → ℂ) (ψ0' ψ1' : Path → ℂ),
      RowRayAB4A U row → ∑ a, star (u0' a) * u0' a = 1 → ∑ b, star (w0' b) * w0' b = 1 →
      ∑ p, star (ψ0' p) * ψ0' p = 1 → ∑ p, star (ψ0' p) * ψ1' p = 0 →
      (∀ x y a b, U ((a, b), row) ((x, y), c0) = η0 * u0' a * w0' b * star (ψ0' (x, y))) →
      ∀ a b, ∑ p : Path, U ((a, b), row) (p, c) * ψ1' p = 0 := by
    intro U u0' w0' ψ0' ψ1' ⟨col, UA, UB, ζ, ψr, hInj, hUAL, hUAR, hUB, hζ, hψr, hSupp, hWr⟩ hu0' hw0' hψ0' hO' hUc0 a b
    by_cases hIn : ∃ i j, c = col i j
    · obtain ⟨i, j, rfl⟩ := hIn
      have hUcol_u : ∀ i0 j0, ∑ x, star (UA x i0) * UA x i0 = 1 ∧ ∑ y, star (UB i0 y j0) * UB i0 y j0 = 1 := fun i0 j0 =>
        ⟨by have h := congrFun (congrFun hUAL i0) i0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h,
         by have h := congrFun (congrFun (hUB i0).1 j0) j0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h⟩
      obtain ⟨⟨φ, _, hφ⟩, _⟩ := ab4_row_two_cols_match (Or.inl ⟨col, UA, UB, ζ, ψr, hInj, hUAL, hUAR, hUB, hζ, hψr, hSupp, hWr⟩)
        hη0 (hζ i j) hu0' hw0' hψ0' (hUcol_u i j).1 (hUcol_u i j).2 hψr hUc0 (fun x y c1 d1 => hWr i j x y c1 d1)
      have hTerm : ∀ p : Path, U ((a, b), row) (p, col i j) * ψ1' p =
          (ζ i j * UA a i * UB i b j * star φ) * (star (ψ0' p) * ψ1' p) := fun ⟨x, y⟩ => by
        rw [hWr i j x y a b, hφ (x, y), star_mul']; ring
      simp_rw [hTerm]; rw [← Finset.mul_sum, hO', mul_zero]
    · push_neg at hIn; apply Finset.sum_eq_zero; intro ⟨x, y⟩ _
      have hz : U ((a, b), row) ((x, y), c) = 0 := congrFun (congrFun (hSupp c hIn) (a, b)) (x, y)
      rw [hz, zero_mul]
  rcases hRow with hA | hB
  · exact hFromA W u0 w0 ψ ψ' hA hu0 hw0 hψ0 hOrth hWc0 a' d
  · have hS := hFromA (swapWholeMatrix W) w0 u0 (fun p => ψ (p.2, p.1)) (fun p => ψ' (p.2, p.1)) hB hw0 hu0
      (by rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψ0; exact hψ0)
      (by rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hOrth; exact hOrth)
      (fun x y a b => by change W ((b, a), row) ((y, x), c0) = _; rw [hWc0]; ring) d a'
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hS
    exact hS

/-- **Universal Adjoint `|ψ1⟩⟨ψ2|` → `uY` Alignment Lemma (`ab4_shared_pair_adj_uY`):**
For a shared `PairA` pair `{r1, r2} → {k0, k1}` of two `RowRayAB4` rows, if every column `c ∈ C`
nonzero on BOTH `r1` and `r2` has the SAME phase-signed `star α_c * β_c = σ * (star α * β)` (`σ ≠ 0`),
then `ctx.hAnn (W'ᴴ) (matUnit k0 k1) = 0` evaluated at `|ψ1⟩⟨ψ2|` forces `vA ∥ uY 0 ∨ vA ∥ uY 1`! -/
theorem ab4_shared_pair_adj_uY
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r1 r2 k0 k1 : Bus} {s t : Qubit} {z00 z10 z01 z11 : ℂ}
    {vA : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hr12 : r1 ≠ r2) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz11 : ‖z11‖ = 1)
    (hColG1 : ∀ a c m', g (c, m') (a, r1) =
      uY s c * (if m' = k0 then z00 * star (uY t a) else if m' = k1 then z10 * star (uY (1 - t) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r2) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t a) else if m' = k1 then z11 * star (uY (1 - t) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRow1 : RowRayAB4 W r1) (hRow2 : RowRayAB4 W r2)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hψ12 : ∑ p : Path, star (ψ1 p) * ψ2 p = 0)
    (C : Finset Bus) (hC_ne : C.Nonempty)
    (η1 η2 : Bus → ℂ) (uA uB : Bus → Qubit → ℂ) (σ : ℂ) (hσ : σ ≠ 0)
    (hOut : ∀ c : Bus, c ∉ C → mediatorBlock W r1 c = 0 ∨ mediatorBlock W r2 c = 0)
    (hη1C : ∀ c ∈ C, ‖η1 c‖ = 1) (hη2C : ∀ c ∈ C, ‖η2 c‖ = 1)
    (huAC : ∀ c ∈ C, ∑ a : Qubit, star (uA c a) * uA c a = 1)
    (huBC : ∀ c ∈ C, ∑ d : Qubit, star (uB c d) * uB c d = 1)
    (hWc1 : ∀ c ∈ C, ∀ x y a d, W ((a, d), r1) ((x, y), c) = η1 c * uA c a * uB c d * star (ψ1 (x, y)))
    (hWc2 : ∀ c ∈ C, ∀ x y a d, W ((a, d), r2) ((x, y), c) = η2 c * uA c a * uB c d * star (ψ2 (x, y)))
    (hAlign : ∀ c ∈ C,
      (star (η1 c) * η2 c) *
        (star (∑ a : Qubit, star (uY t a) * uA c a) * (∑ a : Qubit, star (uY (1 - t) a) * uA c a)) =
      σ * (star (∑ a : Qubit, star (uY t a) * vA a) * (∑ a : Qubit, star (uY (1 - t) a) * vA a))) :
    ∃ (t0 : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c : Qubit, vA c = φ * uY t0 c := by
  set W' : JointMat := localLiftA g * W
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr12.symm hColG1 hColG2 hRowG0 hRowG1
  have hAnn := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k1) (data.hB1 k0 k1 hk01)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
  have hψ21 : ∑ p : Path, star (ψ2 p) * ψ1 p = 0 := by
    have hs := congrArg star hψ12; simp only [star_sum, star_mul', star_star, star_zero] at hs
    rw [← hs]; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hSand : ∑ c : Bus, star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 = 0 := by
    have h0 : star ψ1 ⬝ᵥ (∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 = 0 := by
      have hEq : ∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c = 0 := by
        simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hAnn
      rw [hEq, Matrix.zero_mulVec, dotProduct_zero]
    rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
  have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ),
      star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨c0, hc0⟩ := hC_ne
  have hOutZ : ∀ c : Bus, c ∉ C →
      star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 = 0 := by
    intro c hc
    rcases hOut c hc with hr1Z | hr2Z
    · have hL0 : (mediatorBlock W' k0 c).mulVec ψ1 = 0 := by
        ext ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
        have hStep : ∀ p : Path, W' ((a, d), k0) (p, c) * ψ1 p =
            uY (1 - s) a * z01 * ∑ a' : Qubit, star (uY t a') * (W ((a', d), r2) (p, c) * ψ1 p) := fun ⟨x, y⟩ => by
          change (localLiftA g * W) ((a, d), k0) ((x, y), c) * ψ1 (x, y) = _; rw [hK0]
          have h1 : ∀ a', W ((a', d), r1) ((x, y), c) = 0 := fun a' => congrFun (congrFun hr1Z (a', d)) (x, y)
          simp only [h1, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
        simp_rw [hStep, ← Finset.mul_sum]; rw [Finset.sum_comm]
        have hIn : ∀ a' : Qubit, ∑ p : Path, star (uY t a') * (W ((a', d), r2) (p, c) * ψ1 p) = 0 := fun a' => by
          rw [← Finset.mul_sum, ab4_row_mulVec_orth_zero hRow2 (hη2C c0 hc0) (huAC c0 hc0) (huBC c0 hc0) hψ2 hψ21 (hWc2 c0 hc0) a' d, mul_zero]
        rw [Finset.sum_eq_zero (fun a' _ => hIn a'), mul_zero]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAdjDot, hL0, star_zero, zero_dotProduct]
    · have hR0 : (mediatorBlock W' k1 c).mulVec ψ2 = 0 := by
        ext ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
        have hStep : ∀ p : Path, W' ((a, d), k1) (p, c) * ψ2 p =
            uY s a * z10 * ∑ a' : Qubit, star (uY (1 - t) a') * (W ((a', d), r1) (p, c) * ψ2 p) := fun ⟨x, y⟩ => by
          change (localLiftA g * W) ((a, d), k1) ((x, y), c) * ψ2 (x, y) = _; rw [hK1]
          have h2 : ∀ a', W ((a', d), r2) ((x, y), c) = 0 := fun a' => congrFun (congrFun hr2Z (a', d)) (x, y)
          simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
        simp_rw [hStep, ← Finset.mul_sum]; rw [Finset.sum_comm]
        have hIn : ∀ a' : Qubit, ∑ p : Path, star (uY (1 - t) a') * (W ((a', d), r1) (p, c) * ψ2 p) = 0 := fun a' => by
          rw [← Finset.mul_sum, ab4_row_mulVec_orth_zero hRow1 (hη1C c0 hc0) (huAC c0 hc0) (huBC c0 hc0) hψ1 hψ12 (hWc1 c0 hc0) a' d, mul_zero]
        rw [Finset.sum_eq_zero (fun a' _ => hIn a'), mul_zero]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR0, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hSub : ∑ c ∈ C, star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ C) (fun c _ hc => hOutZ c hc)]; exact hSand
  let α : ℂ := ∑ a : Qubit, star (uY t a) * vA a
  let β : ℂ := ∑ a : Qubit, star (uY (1 - t) a) * vA a
  have hTermC : ∀ c ∈ C,
      star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 =
      (star z00 * z11 * σ * (star α * β)) * (star (uB c) ⬝ᵥ (omegaBlockB ctx.ω.matrix s (1 - s)).mulVec (uB c)) := by
    intro c hc
    have hV1 : ∀ a d, (mediatorBlock W' k0 c).mulVec ψ1 (a, d) =
        uY s a * z00 * η1 c * (∑ a' : Qubit, star (uY t a') * uA c a') * uB c d := by
      intro a d; simp only [Matrix.mulVec, dotProduct, mediatorBlock]
      have hStep : ∀ p : Path, W' ((a, d), k0) (p, c) * ψ1 p =
          (uY s a * z00 * η1 c * (∑ a' : Qubit, star (uY t a') * uA c a') * uB c d) * (star (ψ1 p) * ψ1 p) +
          (uY (1 - s) a * z01 * η2 c * (∑ a' : Qubit, star (uY t a') * uA c a') * uB c d) * (star (ψ2 p) * ψ1 p) := fun ⟨x, y⟩ => by
        change (localLiftA g * W) ((a, d), k0) ((x, y), c) * ψ1 (x, y) = _; rw [hK0]
        simp_rw [hWc1 c hc, hWc2 c hc]; simp only [Fin.sum_univ_two]; ring
      simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψ1, hψ21]; ring
    have hV2 : ∀ a d, (mediatorBlock W' k1 c).mulVec ψ2 (a, d) =
        uY (1 - s) a * z11 * η2 c * (∑ a' : Qubit, star (uY (1 - t) a') * uA c a') * uB c d := by
      intro a d; simp only [Matrix.mulVec, dotProduct, mediatorBlock]
      have hStep : ∀ p : Path, W' ((a, d), k1) (p, c) * ψ2 p =
          (uY s a * z10 * η1 c * (∑ a' : Qubit, star (uY (1 - t) a') * uA c a') * uB c d) * (star (ψ1 p) * ψ2 p) +
          (uY (1 - s) a * z11 * η2 c * (∑ a' : Qubit, star (uY (1 - t) a') * uA c a') * uB c d) * (star (ψ2 p) * ψ2 p) := fun ⟨x, y⟩ => by
        change (localLiftA g * W) ((a, d), k1) ((x, y), c) * ψ2 (x, y) = _; rw [hK1]
        simp_rw [hWc1 c hc, hWc2 c hc]; simp only [Fin.sum_univ_two]; ring
      simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψ12, hψ2]; ring
    have hDot : star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ2 =
        star ((mediatorBlock W' k0 c).mulVec ψ1) ⬝ᵥ ctx.ω.matrix.mulVec ((mediatorBlock W' k1 c).mulVec ψ2) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
    rw [hDot]
    have hV1' : ∀ a d, star ((mediatorBlock W' k0 c *ᵥ ψ1) (a, d)) =
        star (uB c d) * (star (∑ a', star (uY t a') * uA c a') * (star (η1 c) * (star z00 * star (uY s a)))) := fun a d => by
      rw [hV1 a d]; simp only [star_mul']; ring
    have hMul : ∀ a1 d1, (ctx.ω.matrix *ᵥ (mediatorBlock W' k1 c *ᵥ ψ2)) (a1, d1) =
        ∑ a2 : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (a1, d1) (a2, d2) *
          (uY (1 - s) a2 * z11 * η2 c * (∑ a', star (uY (1 - t) a') * uA c a') * uB c d2) := fun a1 d1 => by
      change ∑ p : Path, ctx.ω.matrix (a1, d1) p * (mediatorBlock W' k1 c *ᵥ ψ2) p = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun d2 _ => by rw [hV2 a2 d2]
    have hRHS_eq : star (uB c) ⬝ᵥ (omegaBlockB ctx.ω.matrix s (1 - s)).mulVec (uB c) =
        ∑ d1 : Qubit, star (uB c d1) * ∑ d2 : Qubit,
          (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s) a2) * uB c d2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, omegaBlockB, Matrix.of_apply]
    rw [hRHS_eq]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hV1', hMul]
    have hAl := hAlign c hc
    have hRearr : ∑ a1 : Qubit, ∑ d1 : Qubit,
        star (uB c d1) * (star (∑ a', star (uY t a') * uA c a') * (star (η1 c) * (star z00 * star (uY s a1)))) *
          ∑ a2 : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (a1, d1) (a2, d2) *
            (uY (1 - s) a2 * z11 * η2 c * (∑ a', star (uY (1 - t) a') * uA c a') * uB c d2) =
        (star z00 * z11 * ((star (η1 c) * η2 c) * (star (∑ a', star (uY t a') * uA c a') * (∑ a', star (uY (1 - t) a') * uA c a')))) *
        (∑ d1 : Qubit, star (uB c d1) * ∑ d2 : Qubit,
          (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s) a2) * uB c d2) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hRearr, hAl]; ring
  rw [Finset.sum_congr rfl hTermC, ← Finset.mul_sum] at hSub
  have hSumRePos : 0 < (∑ c ∈ C, star (uB c) ⬝ᵥ (omegaBlockB ctx.ω.matrix s (1 - s)).mulVec (uB c)).re := by
    rw [Complex.re_sum]
    have hEach : ∀ c ∈ C, 0 < (star (uB c) ⬝ᵥ (omegaBlockB ctx.ω.matrix s (1 - s)).mulVec (uB c)).re := fun c hc => by
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero (huBC c hc)
      exact typeII_M01_quad_re_pos data s (1 - s) (fun h0 => hd0 (congrFun h0 d0))
    exact Finset.sum_pos hEach ⟨c0, hc0⟩
  have hSumNe : ∑ c ∈ C, star (uB c) ⬝ᵥ (omegaBlockB ctx.ω.matrix s (1 - s)).mulVec (uB c) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at hSumRePos; linarith
  have hAB : star α * β = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hSumNe)).resolve_left
      (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz11)) hσ)
  exact uY_align_of_orth hvA (t := t) (by
    rcases mul_eq_zero.mp hAB with hα0 | hβ0
    · exact Or.inl (star_eq_zero.mp hα0)
    · exact Or.inr hβ0)

omit [Nonempty B] in
/-- **Universal Full-Remerge → `ColRayB2 (localLiftA g * W) m` Constructor (`ab4_shared_pair_remerge_to_rayB2`):**
Given `m ≠ n0` sharing the same 4 distinct `RowRayAB4` rows `r a b`, BOTH carrying the SAME Alice ray
`uY t0` (up to unit phases) and orthogonal Bob rays `vB ⊥ vBperp`, if `g` pairs `{r 0 0, r 1 0} → {k0, k0'}`
and `{r 0 1, r 1 1} → {k1, k1'}` with `k0` and `k1` receiving the `uY t0` projection, then
`ColRayB2 (localLiftA g * W) m` holds unconditionally (for ANY unit phases `η, ηN` and ANY `s0, s1`)! -/
theorem ab4_shared_pair_remerge_to_rayB2
    {W : JointMat} {g : SiteMat}
    {m n0 : Bus} {r : Qubit → Qubit → Bus} {k : Qubit → Bus} {k' : Qubit → Bus}
    {s : Qubit → Qubit} {z0 z1 z0' z1' : Qubit → ℂ} {t0 : Qubit}
    {φm φn : ℂ} {vB vBperp : Qubit → ℂ} {η ηN : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    (hmn : m ≠ n0)
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hkNe : ∀ b, k b ≠ k' b) (hk01 : k 0 ≠ k 1)
    (hz0 : ∀ b, ‖z0 b‖ = 1) (hz1 : ∀ b, ‖z1 b‖ = 1)
    (hColG0 : ∀ b a c m', g (c, m') (a, r 0 b) =
      uY (s b) c * (if m' = k b then z0 b * star (uY t0 a) else if m' = k' b then z0' b * star (uY (1 - t0) a) else 0))
    (hColG1 : ∀ b a c m', g (c, m') (a, r 1 b) =
      uY (1 - s b) c * (if m' = k b then z1 b * star (uY t0 a) else if m' = k' b then z1' b * star (uY (1 - t0) a) else 0))
    (hRowGk : ∀ b a c i', g (c, k b) (a, i') ≠ 0 → i' = r 0 b ∨ i' = r 1 b)
    (hRowGk' : ∀ b a c i', g (c, k' b) (a, i') ≠ 0 → i' = r 0 b ∨ i' = r 1 b)
    (hSuppM : ∀ row : Bus, (∀ a b, row ≠ r a b) → mediatorBlock W row m = 0)
    (hSuppN : ∀ row : Bus, (∀ a b, row ≠ r a b) → mediatorBlock W row n0 = 0)
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hφm : ‖φm‖ = 1) (hφn : ‖φn‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hη : ∀ a b, ‖η a b‖ = 1) (hηN : ∀ a b, ‖ηN a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * (φm * uY t0 c) * vB d * star (ψ a b (x, y)))
    (hWn : ∀ a b x y c d, W ((c, d), r a b) ((x, y), n0) = ηN a b * (φn * uY t0 c) * vBperp d * star (ψ a b (x, y))) :
    ColRayB2 (localLiftA g * W) m := by
  set W' : JointMat := localLiftA g * W
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hK : ∀ b c d x y q, W' ((c, d), k b) ((x, y), q) =
      uY (s b) c * z0 b * (∑ a' : Qubit, star (uY t0 a') * W ((a', d), r 0 b) ((x, y), q)) +
      uY (1 - s b) c * z1 b * (∑ a' : Qubit, star (uY t0 a') * W ((a', d), r 1 b) ((x, y), q)) := by
    intro b
    have hr01 : r 1 b ≠ r 0 b := fun h => (by decide : (1 : Qubit) ≠ 0) (hrInj 1 b 0 b h).1
    exact (localLiftA_mul_row_pair g W (hkNe b) hr01 (hColG0 b) (hColG1 b) (hRowGk b) (hRowGk' b)).1
  let UB : CMatrix Qubit Qubit := fun d j => if j = 0 then vB d else vBperp d
  have hUBL : UBᴴ * UB = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UB]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hvB
    · simpa using hvBorth
    · have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hvBp
  have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUBL
  let L : Qubit → CMatrix Qubit Path := fun b c p =>
    uY (s b) c * (z0 b * η 0 b * φm * star (ψ 0 b (p.2, p.1))) +
    uY (1 - s b) c * (z1 b * η 1 b * φm * star (ψ 1 b (p.2, p.1)))
  have hL_coisom : ∀ b1 b2, L b1 * (L b2)ᴴ = if b1 = b2 then 1 else 0 := by
    intro b1 b2; ext c1 c2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L]
    have hSum : ∀ a1 a2 : Qubit, ∑ p : Path, star (ψ a1 b1 (p.2, p.1)) * ψ a2 b2 (p.2, p.1) =
        if a1 = a2 ∧ b1 = b2 then 1 else 0 := fun a1 a2 => by
      have h1 := hψ a1 b1 a2 b2
      rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at h1; exact h1
    have hExp : ∑ p : Path,
        (uY (s b1) c1 * (z0 b1 * η 0 b1 * φm * star (ψ 0 b1 (p.2, p.1))) +
         uY (1 - s b1) c1 * (z1 b1 * η 1 b1 * φm * star (ψ 1 b1 (p.2, p.1)))) *
        star (uY (s b2) c2 * (z0 b2 * η 0 b2 * φm * star (ψ 0 b2 (p.2, p.1))) +
              uY (1 - s b2) c2 * (z1 b2 * η 1 b2 * φm * star (ψ 1 b2 (p.2, p.1)))) =
        (uY (s b1) c1 * star (uY (s b2) c2) * (z0 b1 * star (z0 b2)) * (η 0 b1 * star (η 0 b2)) * (φm * star φm)) *
          (∑ p : Path, star (ψ 0 b1 (p.2, p.1)) * ψ 0 b2 (p.2, p.1)) +
        (uY (s b1) c1 * star (uY (1 - s b2) c2) * (z0 b1 * star (z1 b2)) * (η 0 b1 * star (η 1 b2)) * (φm * star φm)) *
          (∑ p : Path, star (ψ 0 b1 (p.2, p.1)) * ψ 1 b2 (p.2, p.1)) +
        (uY (1 - s b1) c1 * star (uY (s b2) c2) * (z1 b1 * star (z0 b2)) * (η 1 b1 * star (η 0 b2)) * (φm * star φm)) *
          (∑ p : Path, star (ψ 1 b1 (p.2, p.1)) * ψ 0 b2 (p.2, p.1)) +
        (uY (1 - s b1) c1 * star (uY (1 - s b2) c2) * (z1 b1 * star (z1 b2)) * (η 1 b1 * star (η 1 b2)) * (φm * star φm)) *
          (∑ p : Path, star (ψ 1 b1 (p.2, p.1)) * ψ 1 b2 (p.2, p.1)) := by
      simp only [Finset.mul_sum, star_add, star_mul', star_star]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hExp, hSum 0 0, hSum 0 1, hSum 1 0, hSum 1 1]
    by_cases hb : b1 = b2
    · subst hb
      simp only [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
        and_self, false_and, ite_true, ite_false, mul_one, mul_zero, add_zero,
        norm_one_mul_star (hz0 b1), norm_one_mul_star (hz1 b1),
        norm_one_mul_star (hη 0 b1), norm_one_mul_star (hη 1 b1), norm_one_mul_star hφm, Matrix.one_apply]
      exact uY_complete (s b1) c1 c2
    · simp [hb]
  let cPhase : Qubit → Qubit → ℂ := fun a b => (if b = 0 then 1 else -1) * (ηN a b * star (η a b)) * (φn * star φm)
  have hcPhase_n : ∀ a b, ‖cPhase a b‖ = 1 := fun a b => by
    rcases qubit_cases b with rfl | rfl <;> simp [cPhase, hηN, hη, hφn, hφm]
  let V : Qubit → CMatrix Qubit Qubit := fun b c1 c2 =>
    cPhase 0 b * (uY (s b) c1 * star (uY (s b) c2)) + cPhase 1 b * (uY (1 - s b) c1 * star (uY (1 - s b) c2))
  have hVL : ∀ b, (V b)ᴴ * V b = 1 := fun b => by
    ext c1 c2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V]
    have hExp : ∑ a : Qubit,
        star (cPhase 0 b * (uY (s b) a * star (uY (s b) c1)) + cPhase 1 b * (uY (1 - s b) a * star (uY (1 - s b) c1))) *
        (cPhase 0 b * (uY (s b) a * star (uY (s b) c2)) + cPhase 1 b * (uY (1 - s b) a * star (uY (1 - s b) c2))) =
        (cPhase 0 b * star (cPhase 0 b)) * (uY (s b) c1 * star (uY (s b) c2)) * (∑ a, star (uY (s b) a) * uY (s b) a) +
        (star (cPhase 0 b) * cPhase 1 b) * (uY (s b) c1 * star (uY (1 - s b) c2)) * (∑ a, star (uY (s b) a) * uY (1 - s b) a) +
        (star (cPhase 1 b) * cPhase 0 b) * (uY (1 - s b) c1 * star (uY (s b) c2)) * (∑ a, star (uY (1 - s b) a) * uY (s b) a) +
        (cPhase 1 b * star (cPhase 1 b)) * (uY (1 - s b) c1 * star (uY (1 - s b) c2)) * (∑ a, star (uY (1 - s b) a) * uY (1 - s b) a) := by
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [hExp, norm_one_mul_star (hcPhase_n 0 b), norm_one_mul_star (hcPhase_n 1 b),
      huY_self (s b), huY_self (1 - s b), huY_orth_ne (s b), huY_orth_ne' (s b)]
    simp only [one_mul, mul_one, mul_zero, add_zero]
    exact uY_complete (s b) c1 c2
  have hVR : ∀ b, V b * (V b)ᴴ = 1 := fun b => mul_eq_one_comm.mp (hVL b)
  have hOffRows : ∀ row : Bus, row ≠ k 0 → row ≠ k 1 → mediatorBlock W' row m = 0 ∧ mediatorBlock W' row n0 = 0 := by
    intro row hk0 hk1
    have hFor : ∀ (q : Bus) (φq : ℂ) (vBq : Qubit → ℂ) (ηq : Qubit → Qubit → ℂ),
        (∀ r0, (∀ a b, r0 ≠ r a b) → mediatorBlock W r0 q = 0) →
        (∀ a b x y c d, W ((c, d), r a b) ((x, y), q) = ηq a b * (φq * uY t0 c) * vBq d * star (ψ a b (x, y))) →
        mediatorBlock W' row q = 0 := by
      intro q φq vBq ηq hSq hWq
      ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), q) = 0
      rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
      by_cases hIn : ∃ a b, r0 = r a b
      · obtain ⟨a0, b0, rfl⟩ := hIn
        rcases qubit_cases a0 with rfl | rfl
        · have hG : ∀ a', g (c, row) (a', r 0 b0) = if row = k' b0 then uY (s b0) c * (z0' b0 * star (uY (1 - t0) a')) else 0 := fun a' => by
            rw [hColG0 b0 a' c row, if_neg (by rcases qubit_cases b0 with rfl | rfl; exact hk0; exact hk1)]
            by_cases h' : row = k' b0 <;> simp [h']
          by_cases h' : row = k' b0
          · simp_rw [hG, if_pos h', hWq]
            have hPull : ∑ a' : Qubit, uY (s b0) c * (z0' b0 * star (uY (1 - t0) a')) *
                (ηq 0 b0 * (φq * uY t0 a') * vBq d * star (ψ 0 b0 (x, y))) =
                (uY (s b0) c * z0' b0 * ηq 0 b0 * φq * vBq d * star (ψ 0 b0 (x, y))) *
                  (∑ a' : Qubit, star (uY (1 - t0) a') * uY t0 a') := by simp only [Fin.sum_univ_two]; ring
            rw [hPull, huY_orth_ne' t0, mul_zero]
          · apply Finset.sum_eq_zero; intro a' _; rw [hG a', if_neg h', zero_mul]
        · have hG : ∀ a', g (c, row) (a', r 1 b0) = if row = k' b0 then uY (1 - s b0) c * (z1' b0 * star (uY (1 - t0) a')) else 0 := fun a' => by
            rw [hColG1 b0 a' c row, if_neg (by rcases qubit_cases b0 with rfl | rfl; exact hk0; exact hk1)]
            by_cases h' : row = k' b0 <;> simp [h']
          by_cases h' : row = k' b0
          · simp_rw [hG, if_pos h', hWq]
            have hPull : ∑ a' : Qubit, uY (1 - s b0) c * (z1' b0 * star (uY (1 - t0) a')) *
                (ηq 1 b0 * (φq * uY t0 a') * vBq d * star (ψ 1 b0 (x, y))) =
                (uY (1 - s b0) c * z1' b0 * ηq 1 b0 * φq * vBq d * star (ψ 1 b0 (x, y))) *
                  (∑ a' : Qubit, star (uY (1 - t0) a') * uY t0 a') := by simp only [Fin.sum_univ_two]; ring
            rw [hPull, huY_orth_ne' t0, mul_zero]
          · apply Finset.sum_eq_zero; intro a' _; rw [hG a', if_neg h', zero_mul]
      · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d), r0) ((x, y), q) = 0 := congrFun (congrFun (hSq r0 hIn) (a', d)) (x, y)
        rw [hz, mul_zero]
    exact ⟨hFor m φm vB η hSuppM hWm, hFor n0 φn vBperp ηN hSuppN hWn⟩
  have hOffCols : ∀ q : Bus, q ≠ m → q ≠ n0 → mediatorBlock W' (k 0) q = 0 ∧ mediatorBlock W' (k 1) q = 0 := by
    intro q hqm hqn
    have hProj0 : ∀ a b d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), q) = 0 := by
      intro a b d x y
      have huM_u : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = 1 := by
        have h1 : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = (φm * star φm) * ∑ c, star (uY t0 c) * uY t0 c := by
          simp only [Fin.sum_univ_two, star_mul']; ring
        rw [h1, norm_one_mul_star hφm, huY_self t0, mul_one]
      have huN_u : ∑ c, star (φn * uY t0 c) * (φn * uY t0 c) = 1 := by
        have h1 : ∑ c, star (φn * uY t0 c) * (φn * uY t0 c) = (φn * star φn) * ∑ c, star (uY t0 c) * uY t0 c := by
          simp only [Fin.sum_univ_two, star_mul']; ring
        rw [h1, norm_one_mul_star hφn, huY_self t0, mul_one]
      have hψN : ∑ p, star (ψ a b p) * ψ a b p = 1 := by simpa using hψ a b a b
      rcases hRow a b with ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩ |
          ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩
      · by_cases hIn : ∃ i j, q = col i j
        · obtain ⟨i, j, rfl⟩ := hIn
          have hUAu : ∑ c, star (UA c i) * UA c i = 1 := by
            have h := congrFun (congrFun hUAL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hUBu : ∑ d', star (UB' i d' j) * UB' i d' j = 1 := by
            have h := congrFun (congrFun (hUB' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hO1 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
            (hη a b) (hζ i j) huM_u hvB hψN hUAu hUBu hψr (hWm a b) (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqm.symm
          have hO2 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
            (hηN a b) (hζ i j) huN_u hvBp hψN hUAu hUBu hψr (hWn a b) (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqn.symm
          have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA a' i = 0 := by
            by_contra hne
            have hM1 : ∑ a', star (φm * uY t0 a') * UA a' i ≠ 0 := by
              have hEq : ∑ a', star (φm * uY t0 a') * UA a' i = star φm * ∑ a', star (uY t0 a') * UA a' i := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
            have hN1 : ∑ a', star (φn * uY t0 a') * UA a' i ≠ 0 := by
              have hEq : ∑ a', star (φn * uY t0 a') * UA a' i = star φn * ∑ a', star (uY t0 a') * UA a' i := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφn)) hne
            have hB1 : ∑ d', star (vB d') * UB' i d' j = 0 := (mul_eq_zero.mp hO1).resolve_left hM1
            have hB2 : ∑ d', star (vBperp d') * UB' i d' j = 0 := (mul_eq_zero.mp hO2).resolve_left hN1
            obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth hB1
            have h3 : γ * ∑ d', star (vBperp d') * vBperp d' = 0 := by
              rw [Finset.mul_sum]; convert hB2 using 2 with d'; rw [hEq d']; ring
            rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
          have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), col i j) =
              (ζ i j * UB' i d j * star (ψr (x, y))) * (∑ a' : Qubit, star (uY t0 a') * UA a' i) := by
            simp_rw [hWr]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hPull, hA0, mul_zero]
        · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r a b) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (a', d)) (x, y)
          rw [hz, mul_zero]
      · by_cases hIn : ∃ i j, q = col i j
        · obtain ⟨i, j, rfl⟩ := hIn
          have hUBu : ∑ d', star (UB' d' i) * UB' d' i = 1 := by
            have h := congrFun (congrFun hUBL' i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hUAu : ∑ c, star (UA i c j) * UA i c j = 1 := by
            have h := congrFun (congrFun (hUA' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hψrS : ∑ p : Path, star (ψr (p.2, p.1)) * ψr (p.2, p.1) = 1 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψr; exact hψr
          have hWcol : ∀ x0 y0 c0 d0, W ((c0, d0), r a b) ((x0, y0), col i j) =
              ζ i j * UA i c0 j * UB' d0 i * star (ψr (y0, x0)) := fun x0 y0 c0 d0 => by
            have h := hWr i j y0 x0 d0 c0; change W ((c0, d0), r a b) ((x0, y0), col i j) = _ at h; linear_combination h
          have hO1 := (ab4_row_two_cols_match (hRow a b) (hη a b) (hζ i j) huM_u hvB hψN hUAu hUBu hψrS
            (hWm a b) hWcol).2 hqm.symm
          have hO2 := (ab4_row_two_cols_match (hRow a b) (hηN a b) (hζ i j) huN_u hvBp hψN hUAu hUBu hψrS
            (hWn a b) hWcol).2 hqn.symm
          have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA i a' j = 0 := by
            by_contra hne
            have hM1 : ∑ a', star (φm * uY t0 a') * UA i a' j ≠ 0 := by
              have hEq : ∑ a', star (φm * uY t0 a') * UA i a' j = star φm * ∑ a', star (uY t0 a') * UA i a' j := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
            have hN1 : ∑ a', star (φn * uY t0 a') * UA i a' j ≠ 0 := by
              have hEq : ∑ a', star (φn * uY t0 a') * UA i a' j = star φn * ∑ a', star (uY t0 a') * UA i a' j := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφn)) hne
            have hB1 : ∑ d', star (vB d') * UB' d' i = 0 := (mul_eq_zero.mp hO1).resolve_left hM1
            have hB2 : ∑ d', star (vBperp d') * UB' d' i = 0 := (mul_eq_zero.mp hO2).resolve_left hN1
            obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth hB1
            have h3 : γ * ∑ d', star (vBperp d') * vBperp d' = 0 := by
              rw [Finset.mul_sum]; convert hB2 using 2 with d'; rw [hEq d']; ring
            rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
          have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), col i j) =
              (ζ i j * UB' d i * star (ψr (y, x))) * (∑ a' : Qubit, star (uY t0 a') * UA i a' j) := by
            simp_rw [hWcol]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hPull, hA0, mul_zero]
        · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r a b) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (d, a')) (y, x)
          rw [hz, mul_zero]
    exact ⟨by ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k 0) ((x, y), q) = 0; rw [hK 0, hProj0 0 0, hProj0 1 0]; ring,
           by ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k 1) ((x, y), q) = 0; rw [hK 1, hProj0 0 1, hProj0 1 1]; ring⟩
  have hVL_mul : ∀ b d x y, (V b * L b) d (x, y) =
      cPhase 0 b * uY (s b) d * (z0 b * η 0 b * φm * star (ψ 0 b (y, x))) +
      cPhase 1 b * uY (1 - s b) d * (z1 b * η 1 b * φm * star (ψ 1 b (y, x))) := fun b d x y => by
    simp only [Matrix.mul_apply, V, L]
    have hExp : ∑ c : Qubit,
        (cPhase 0 b * (uY (s b) d * star (uY (s b) c)) + cPhase 1 b * (uY (1 - s b) d * star (uY (1 - s b) c))) *
        (uY (s b) c * (z0 b * η 0 b * φm * star (ψ 0 b (y, x))) +
         uY (1 - s b) c * (z1 b * η 1 b * φm * star (ψ 1 b (y, x)))) =
        cPhase 0 b * uY (s b) d * (z0 b * η 0 b * φm * star (ψ 0 b (y, x))) * (∑ c, star (uY (s b) c) * uY (s b) c) +
        cPhase 0 b * uY (s b) d * (z1 b * η 1 b * φm * star (ψ 1 b (y, x))) * (∑ c, star (uY (s b) c) * uY (1 - s b) c) +
        cPhase 1 b * uY (1 - s b) d * (z0 b * η 0 b * φm * star (ψ 0 b (y, x))) * (∑ c, star (uY (1 - s b) c) * uY (s b) c) +
        cPhase 1 b * uY (1 - s b) d * (z1 b * η 1 b * φm * star (ψ 1 b (y, x))) * (∑ c, star (uY (1 - s b) c) * uY (1 - s b) c) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hExp, huY_self (s b), huY_self (1 - s b), huY_orth_ne (s b), huY_orth_ne' (s b)]; ring
  have hCPhase_eq : ∀ a b, cPhase a b * (η a b * φm) = (if b = 0 then 1 else -1) * (ηN a b * φn) := fun a b => by
    dsimp only [cPhase]
    have h1 := norm_one_mul_star (hη a b); have h2 := norm_one_mul_star hφm
    calc (if b = 0 then (1 : ℂ) else -1) * (ηN a b * star (η a b)) * (φn * star φm) * (η a b * φm)
        = (if b = 0 then (1 : ℂ) else -1) * (ηN a b * φn) * (η a b * star (η a b)) * (φm * star φm) := by ring
      _ = (if b = 0 then (1 : ℂ) else -1) * (ηN a b * φn) := by rw [h1, h2]; ring
  refine ⟨n0, k 0, k 1, UB, V 0, V 1, L 0, L 1, hmn.symm, hk01, hUBL, hUBR,
    hVL 0, hVR 0, hVL 1, hVR 1, by simpa using hL_coisom 0 0, by simpa using hL_coisom 1 1,
    by simpa using hL_coisom 0 1,
    fun row h0 h1 => ⟨mediatorBlock_swapWholeMatrix_zero (hOffRows row h0 h1).1,
                      mediatorBlock_swapWholeMatrix_zero (hOffRows row h0 h1).2⟩,
    fun q hqm hqn => ⟨mediatorBlock_swapWholeMatrix_zero (hOffCols q hqm hqn).1,
                      mediatorBlock_swapWholeMatrix_zero (hOffCols q hqm hqn).2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro a b c d; change W' ((d, c), k 0) ((b, a), m) = _; rw [hK 0]; simp_rw [hWm]
    have hP0 : ∑ a' : Qubit, star (uY t0 a') * (η 0 0 * (φm * uY t0 a') * vB c * star (ψ 0 0 (b, a))) =
        η 0 0 * φm * vB c * star (ψ 0 0 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (η 0 0 * (φm * uY t0 a') * vB c * star (ψ 0 0 (b, a))) =
          (η 0 0 * φm * vB c * star (ψ 0 0 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    have hP1 : ∑ a' : Qubit, star (uY t0 a') * (η 1 0 * (φm * uY t0 a') * vB c * star (ψ 1 0 (b, a))) =
        η 1 0 * φm * vB c * star (ψ 1 0 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (η 1 0 * (φm * uY t0 a') * vB c * star (ψ 1 0 (b, a))) =
          (η 1 0 * φm * vB c * star (ψ 1 0 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    rw [hP0, hP1]; simp only [UB, ite_true, L]; ring
  · intro a b c d; change W' ((d, c), k 0) ((b, a), n0) = _; rw [hK 0]; simp_rw [hWn]
    have hP0 : ∑ a' : Qubit, star (uY t0 a') * (ηN 0 0 * (φn * uY t0 a') * vBperp c * star (ψ 0 0 (b, a))) =
        ηN 0 0 * φn * vBperp c * star (ψ 0 0 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (ηN 0 0 * (φn * uY t0 a') * vBperp c * star (ψ 0 0 (b, a))) =
          (ηN 0 0 * φn * vBperp c * star (ψ 0 0 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    have hP1 : ∑ a' : Qubit, star (uY t0 a') * (ηN 1 0 * (φn * uY t0 a') * vBperp c * star (ψ 1 0 (b, a))) =
        ηN 1 0 * φn * vBperp c * star (ψ 1 0 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (ηN 1 0 * (φn * uY t0 a') * vBperp c * star (ψ 1 0 (b, a))) =
          (ηN 1 0 * φn * vBperp c * star (ψ 1 0 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    rw [hP0, hP1, hVL_mul 0 d a b]; simp only [UB, show (1 : Qubit) ≠ 0 by decide, ite_false]
    have h0 := hCPhase_eq 0 0; have h1 := hCPhase_eq 1 0; simp only [ite_true, one_mul] at h0 h1
    linear_combination -(vBperp c * uY (s 0) d * z0 0 * star (ψ 0 0 (b, a))) * h0 -
      (vBperp c * uY (1 - s 0) d * z1 0 * star (ψ 1 0 (b, a))) * h1
  · intro a b c d; change W' ((d, c), k 1) ((b, a), m) = _; rw [hK 1]; simp_rw [hWm]
    have hP0 : ∑ a' : Qubit, star (uY t0 a') * (η 0 1 * (φm * uY t0 a') * vB c * star (ψ 0 1 (b, a))) =
        η 0 1 * φm * vB c * star (ψ 0 1 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (η 0 1 * (φm * uY t0 a') * vB c * star (ψ 0 1 (b, a))) =
          (η 0 1 * φm * vB c * star (ψ 0 1 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    have hP1 : ∑ a' : Qubit, star (uY t0 a') * (η 1 1 * (φm * uY t0 a') * vB c * star (ψ 1 1 (b, a))) =
        η 1 1 * φm * vB c * star (ψ 1 1 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (η 1 1 * (φm * uY t0 a') * vB c * star (ψ 1 1 (b, a))) =
          (η 1 1 * φm * vB c * star (ψ 1 1 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    rw [hP0, hP1]; simp only [UB, ite_true, L]; ring
  · intro a b c d; change W' ((d, c), k 1) ((b, a), n0) = _; rw [hK 1]; simp_rw [hWn]
    have hP0 : ∑ a' : Qubit, star (uY t0 a') * (ηN 0 1 * (φn * uY t0 a') * vBperp c * star (ψ 0 1 (b, a))) =
        ηN 0 1 * φn * vBperp c * star (ψ 0 1 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (ηN 0 1 * (φn * uY t0 a') * vBperp c * star (ψ 0 1 (b, a))) =
          (ηN 0 1 * φn * vBperp c * star (ψ 0 1 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    have hP1 : ∑ a' : Qubit, star (uY t0 a') * (ηN 1 1 * (φn * uY t0 a') * vBperp c * star (ψ 1 1 (b, a))) =
        ηN 1 1 * φn * vBperp c * star (ψ 1 1 (b, a)) := by
      have h1 : ∑ a', star (uY t0 a') * (ηN 1 1 * (φn * uY t0 a') * vBperp c * star (ψ 1 1 (b, a))) =
          (ηN 1 1 * φn * vBperp c * star (ψ 1 1 (b, a))) * ∑ a', star (uY t0 a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [h1, huY_self t0, mul_one]
    rw [hP0, hP1, hVL_mul 1 d a b]; simp only [UB, show (1 : Qubit) ≠ 0 by decide, ite_false]
    have h0 := hCPhase_eq 0 1; have h1 := hCPhase_eq 1 1; simp only [show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
    linear_combination (vBperp c * uY (s 1) d * z0 1 * star (ψ 0 1 (b, a))) * h0 +
      (vBperp c * uY (1 - s 1) d * z1 1 * star (ψ 1 1 (b, a))) * h1

/-- **Universal `L3-MixedExt-V11` Left & Right External Annihilation Wrappers (`ab4_shared_pair_mixed_ext_ann`):**
If `S(V, m) ⊆ {k0, k1, k2}`, `V_{k1, m} = z1 * |uY s1, vB⟩⟨ψa|`, `V_{k2, m} = z2 * |uY (1 - s1), vB⟩⟨ψb|`,
and column `c' ≠ m` misses `k0`, sits purely in `|uY (1 - s1)⟩` on `k1`, and sits purely in `|uY s1⟩` on `k2`,
then `⟨ψa | ω · (V_{k1, c'})ᴴ = 0` AND `V_{k2, c'} · ω |ψb⟩ = 0`! -/
theorem ab4_shared_pair_mixed_ext_ann
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {V : JointMat} (hV : V ∈ ctx.G)
    {m c' k0 k1 k2 : Bus} {s1 : Qubit} {z1 z2 : ℂ} {vB : Qubit → ℂ} {ψa ψb : Path → ℂ}
    (hmc' : m ≠ c') (hk12 : k1 ≠ k2)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hSuppM : ∀ k : Bus, k ≠ k0 → k ≠ k1 → k ≠ k2 → mediatorBlock V k m = 0)
    (hK0c' : mediatorBlock V k0 c' = 0)
    (hK1m : ∀ c d x, mediatorBlock V k1 m (c, d) x = z1 * uY s1 c * vB d * star (ψa x))
    (hK2m : ∀ c d x, mediatorBlock V k2 m (c, d) x = z2 * uY (1 - s1) c * vB d * star (ψb x))
    (hK1c' : ∀ c d x, mediatorBlock V k1 c' (c, d) x =
      uY (1 - s1) c * (∑ c0 : Qubit, star (uY (1 - s1) c0) * mediatorBlock V k1 c' (c0, d) x))
    (hK2c' : ∀ c d x, mediatorBlock V k2 c' (c, d) x =
      uY s1 c * (∑ c0 : Qubit, star (uY s1 c0) * mediatorBlock V k2 c' (c0, d) x)) :
    (∀ x : Path, star (ctx.ω.matrix.mulVec ψa) ⬝ᵥ (fun y => star (mediatorBlock V k1 c' x y)) = 0) ∧
    (∀ x : Path, (mediatorBlock V k2 c').mulVec (ctx.ω.matrix.mulVec ψb) x = 0) := by
  have hAnn := (ctx.hAnn V hV (matUnit m c') (data.hB1 m c' hmc')).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hTwo : ∑ k : Bus, mediatorBlock V k m * ctx.ω.matrix * (mediatorBlock V k c')ᴴ =
      mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ +
      mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ := by
    have hSub : ∑ k : Bus, mediatorBlock V k m * ctx.ω.matrix * (mediatorBlock V k c')ᴴ =
        ∑ k ∈ ({k1, k2} : Finset Bus), mediatorBlock V k m * ctx.ω.matrix * (mediatorBlock V k c')ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hk0 : k = k0
      · rw [hk0, hK0c', Matrix.conjTranspose_zero, Matrix.mul_zero]
      · rw [hSuppM k hk0 hk.1 hk.2, Matrix.zero_mul, Matrix.zero_mul]
    rw [hSub, Finset.sum_pair hk12]
  rw [hTwo] at hAnn
  have hBlockZero : ∀ (u1 u2 : Qubit) (k : Bus) (A1 A2 : Qubit → Path → ℂ),
      (∀ c d x, mediatorBlock V k m (c, d) x = uY u1 c * A1 d x) →
      (∀ c d x, mediatorBlock V k c' (c, d) x = uY u2 c * A2 d x) →
      ∀ (p1 p2 : Qubit) (d1 d2 : Qubit), (p1 ≠ u1 ∨ p2 ≠ u2) →
      ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY p1 c1) *
        (mediatorBlock V k m * ctx.ω.matrix * (mediatorBlock V k c')ᴴ) (c1, d1) (c2, d2) * uY p2 c2 = 0 := by
    intro u1 u2 k A1 A2 h1 h2 p1 p2 d1 d2 hNe
    have hStep : ∀ c1 c2, (mediatorBlock V k m * ctx.ω.matrix * (mediatorBlock V k c')ᴴ) (c1, d1) (c2, d2) =
        (uY u1 c1 * star (uY u2 c2)) * (∑ x1 : Path, ∑ x2 : Path, A1 d1 x1 * ctx.ω.matrix x1 x2 * star (A2 d2 x2)) := by
      intro c1 c2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h1, h2, star_mul']
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    simp_rw [hStep]
    have hSep : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY p1 c1) *
        ((uY u1 c1 * star (uY u2 c2)) * (∑ x1 : Path, ∑ x2 : Path, A1 d1 x1 * ctx.ω.matrix x1 x2 * star (A2 d2 x2))) * uY p2 c2 =
        (∑ c1, star (uY p1 c1) * uY u1 c1) * (∑ c2, star (uY u2 c2) * uY p2 c2) *
        (∑ x1 : Path, ∑ x2 : Path, A1 d1 x1 * ctx.ω.matrix x1 x2 * star (A2 d2 x2)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hSep]
    rcases hNe with hN1 | hN2
    · have hO : ∑ c1 : Qubit, star (uY p1 c1) * uY u1 c1 = 0 := by simpa [hN1] using uY_orth p1 u1
      rw [hO, zero_mul, zero_mul]
    · have hO : ∑ c2 : Qubit, star (uY u2 c2) * uY p2 c2 = 0 := by simpa [hN2.symm] using uY_orth u2 p2
      rw [hO, mul_zero, zero_mul]
  have hs1_ne : s1 ≠ 1 - s1 := by rcases qubit_cases s1 with rfl | rfl <;> decide
  have hvB_ne : ∃ d0 : Qubit, vB d0 ≠ 0 := unit_vec_ne_zero hvB
  have hIso1 : ∀ d1 d2 : Qubit,
      ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
        (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2 = 0 := by
    intro d1 d2
    have h0 : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
        (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ +
         mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2 = 0 := by
      rw [hAnn]; simp
    have hSplit : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
        (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ +
         mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2 =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
          (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2) +
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
          (mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2) := by
      simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
    rw [hSplit, hBlockZero (1 - s1) s1 k2 (fun d x => z2 * vB d * star (ψb x))
      (fun d x => ∑ c0, star (uY s1 c0) * mediatorBlock V k2 c' (c0, d) x)
      (fun c d x => by rw [hK2m]; ring) hK2c' s1 (1 - s1) d1 d2 (Or.inl hs1_ne), add_zero] at h0
    exact h0
  have hIso2 : ∀ d1 d2 : Qubit,
      ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s1) c1) *
        (mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY s1 c2 = 0 := by
    intro d1 d2
    have h0 : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s1) c1) *
        (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ +
         mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY s1 c2 = 0 := by
      rw [hAnn]; simp
    have hSplit : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s1) c1) *
        (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ +
         mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY s1 c2 =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s1) c1) *
          (mediatorBlock V k1 m * ctx.ω.matrix * (mediatorBlock V k1 c')ᴴ) (c1, d1) (c2, d2) * uY s1 c2) +
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s1) c1) *
          (mediatorBlock V k2 m * ctx.ω.matrix * (mediatorBlock V k2 c')ᴴ) (c1, d1) (c2, d2) * uY s1 c2) := by
      simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
    rw [hSplit, hBlockZero s1 (1 - s1) k1 (fun d x => z1 * vB d * star (ψa x))
      (fun d x => ∑ c0, star (uY (1 - s1) c0) * mediatorBlock V k1 c' (c0, d) x)
      (fun c d x => by rw [hK1m]; ring) hK1c' (1 - s1) s1 d1 d2 (Or.inl hs1_ne.symm), zero_add] at h0
    exact h0
  have hLeft := typeII_l3_mixed_ext_annihilate ctx.ω.positive.1 hz1 hvB_ne hK1m hK1c' hIso1
  have h1s1 : (1 : Qubit) - (1 - s1) = s1 := by rcases qubit_cases s1 with rfl | rfl <;> decide
  have hRightRaw := typeII_l3_mixed_ext_annihilate ctx.ω.positive.1 hz2 hvB_ne hK2m
    (by simpa [h1s1] using hK2c') (by simpa [h1s1] using hIso2)
  refine ⟨hLeft, fun x => ?_⟩
  have hs := congrArg star (hRightRaw x)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs ⊢
  rw [← hs]; refine Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- **Strict Cauchy-Schwarz on Faithful `PosDef ω` (`posDef_gram_det_ne_zero`):**
For any `ω.PosDef` and any two orthonormal vectors `ψ1, ψ2` with `⟨ψ1|ω|ψ1⟩ = ⟨ψ2|ω|ψ2⟩ = 1/4`,
we have `‖⟨ψ1 | ω | ψ2⟩‖ < 1/4` (strictly!), so `det([[1/4, c], [star c, 1/4]]) ≠ 0`! -/
lemma posDef_overlap_lt_quarter
    {ω : CMatrix Path Path} (hω : ω.PosDef) {ψ1 ψ2 : Path → ℂ}
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (_hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hψ12 : ∑ p : Path, star (ψ1 p) * ψ2 p = 0)
    (hP1 : ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ω x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹)
    (hP2 : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ω x1 x2 * ψ2 x2 = (4 : ℂ)⁻¹) :
    ‖∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ω x1 x2 * ψ2 x2‖ < (4 : ℝ)⁻¹ := by
  let c : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ω x1 x2 * ψ2 x2
  by_cases hc0 : c = 0
  · rw [show (∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ω x1 x2 * ψ2 x2) = c from rfl, hc0, norm_zero]; norm_num
  · let lam : ℂ := star c / (‖c‖ : ℂ)
    have hlam_n : ‖lam‖ = 1 := by
      simp only [lam, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
      exact div_self (norm_ne_zero_iff.mpr hc0)
    have hlam_mul : lam * star lam = 1 := norm_one_mul_star hlam_n
    let v : Path → ℂ := fun p => ψ1 p - lam * ψ2 p
    have hv_ne : v ≠ 0 := by
      intro h0
      have hDot : ∑ p : Path, star (ψ1 p) * v p = 0 := by simp [h0]
      have hEval : ∑ p : Path, star (ψ1 p) * v p =
          (∑ p : Path, star (ψ1 p) * ψ1 p) - lam * (∑ p : Path, star (ψ1 p) * ψ2 p) := by
        simp only [v, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hEval, hψ1, hψ12, mul_zero, sub_zero] at hDot
      exact one_ne_zero hDot
    have hPos : 0 < (star v ⬝ᵥ ω.mulVec v).re :=
      (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hω).2 hv_ne)).1
    have hHerm : ∀ x1 x2 : Path, star (ω x2 x1) = ω x1 x2 := fun x1 x2 => congrFun (congrFun hω.1.eq x1) x2
    have hConj : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ω x1 x2 * ψ1 x2 = star c := by
      dsimp only [c]; simp only [star_sum, star_mul', star_star, hHerm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
    have hQuad : star v ⬝ᵥ ω.mulVec v =
        (∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ω x1 x2 * ψ1 x2) +
        (lam * star lam) * (∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ω x1 x2 * ψ2 x2) -
        lam * c - star lam * star c := by
      have hLHS : star v ⬝ᵥ ω.mulVec v =
          ∑ x1 : Path, ∑ x2 : Path, star (v x1) * ω x1 x2 * v x2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
      rw [hLHS, ← hConj]
      dsimp only [c, v]
      simp only [star_sub, star_mul', Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hQuad, hP1, hP2, hlam_mul, one_mul] at hPos
    have hlamc : lam * c = (‖c‖ : ℂ) := by
      dsimp only [lam]
      have hNormPos : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      field_simp [hNormPos]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hlamc' : star lam * star c = (‖c‖ : ℂ) := by
      have h := congrArg star hlamc; simpa [star_mul', mul_comm] using h
    rw [hlamc, hlamc'] at hPos
    have hRe : ((4 : ℂ)⁻¹ + (4 : ℂ)⁻¹ - (‖c‖ : ℂ) - (‖c‖ : ℂ)).re = (2 : ℝ)⁻¹ - 2 * ‖c‖ := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      have h4 : ((4 : ℂ)⁻¹).re = (4 : ℝ)⁻¹ := by norm_num
      rw [h4]; ring
    rw [hRe] at hPos; linarith

/-- **Universal Half-Merge Both-`MonoA` Kill on Faithful `PosDef ω` (`ab4_shared_pair_half_mono_both_false`):**
If `{r00, r10} → {k0, k0'}` is a shared `PairA` pair, `r01 → l01 (U01)` and `r11 → l11 (U11)` are
BOTH `MonoA`, `vA(m) = φ • uY t0`, `mB` shares `S(W, m)` with `vA(mB) = φB • uY t0` and phases `(1, -1, 1, -1)`,
`mA1` has `vA(mA1) ∥ uY (1 - t0)` missing `k0` with opposite sign on `{r01, r11}`, AND `ctx.ω.matrix.PosDef`,
then `False`! (Proved by `det(M_{k0}) = 1/16 - ‖c‖² > 0 ≠ 0 = det((1/2)|w⟩⟨w|)`!) -/
theorem ab4_shared_pair_half_mono_both_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hPosDef : ctx.ω.matrix.PosDef)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m mB mA1 r00 r10 r01 r11 k0 k0' l01 l11 : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 φm φB φA1 : ℂ} {vB vBp vBA1 : Qubit → ℂ}
    {η00 η10 η01 η11 ηB00 ηB10 ηB01 ηB11 ηA01 ηA11 : ℂ}
    {ψ00 ψ10 ψ01 ψ11 : Path → ℂ} {U01 U11 : CMatrix Qubit Qubit}
    (hmB : m ≠ mB) (hmA1 : m ≠ mA1)
    (hr00_10 : r00 ≠ r10) (hk0ne : k0 ≠ k0') (hl01_11 : l01 ≠ l11)
    (hk0_l01 : k0 ≠ l01) (hk0_l11 : k0 ≠ l11)
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hφm : ‖φm‖ = 1) (hφB : ‖φB‖ = 1) (hφA1 : ‖φA1‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBA1 : ∑ d : Qubit, star (vBA1 d) * vBA1 d = 1)
    (hη00 : ‖η00‖ = 1) (hη10 : ‖η10‖ = 1) (hη01 : ‖η01‖ = 1) (_hη11 : ‖η11‖ = 1)
    (hηB00 : ‖ηB00‖ = 1) (_hηB10 : ‖ηB10‖ = 1) (_hηB01 : ‖ηB01‖ = 1) (_hηB11 : ‖ηB11‖ = 1)
    (hηA01 : ‖ηA01‖ = 1) (_hηA11 : ‖ηA11‖ = 1)
    (hLam0 : η00 * star ηB00 = η10 * star ηB10)
    (hSign0 : η00 * star ηB00 + η01 * star ηB01 = 0)
    (hSign1 : η10 * star ηB10 + η11 * star ηB11 = 0)
    (hSignA : η01 * star ηA01 + η11 * star ηA11 = 0)
    (hψ00 : ∑ p : Path, star (ψ00 p) * ψ00 p = 1) (hψ10 : ∑ p : Path, star (ψ10 p) * ψ10 p = 1)
    (hψ00_10 : ∑ p : Path, star (ψ00 p) * ψ10 p = 0)
    (hP00 : ∑ x1 : Path, ∑ x2 : Path, star (ψ00 x1) * ctx.ω.matrix x1 x2 * ψ00 x2 = (4 : ℂ)⁻¹)
    (hP10 : ∑ x1 : Path, ∑ x2 : Path, star (ψ10 x1) * ctx.ω.matrix x1 x2 * ψ10 x2 = (4 : ℂ)⁻¹)
    (hP01 : ∑ x1 : Path, ∑ x2 : Path, star (ψ01 x1) * ctx.ω.matrix x1 x2 * ψ01 x2 = (4 : ℂ)⁻¹)
    (hP11 : ∑ x1 : Path, ∑ x2 : Path, star (ψ11 x1) * ctx.ω.matrix x1 x2 * ψ11 x2 = (4 : ℂ)⁻¹)
    (hColG00 : ∀ a c m', g (c, m') (a, r00) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG10 : ∀ a c m', g (c, m') (a, r10) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hU01L : U01ᴴ * U01 = 1) (hU01R : U01 * U01ᴴ = 1)
    (hU11L : U11ᴴ * U11 = 1) (hU11R : U11 * U11ᴴ = 1)
    (hColG01 : ∀ a c m', g (c, m') (a, r01) = if m' = l01 then U01 c a else 0)
    (hColG11 : ∀ a c m', g (c, m') (a, r11) = if m' = l11 then U11 c a else 0)
    (hSuppM : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row m = 0)
    (hWm00 : ∀ x y c d, W ((c, d), r00) ((x, y), m) = η00 * (φm * uY t0 c) * vB d * star (ψ00 (x, y)))
    (hWm10 : ∀ x y c d, W ((c, d), r10) ((x, y), m) = η10 * (φm * uY t0 c) * vB d * star (ψ10 (x, y)))
    (hWm01 : ∀ x y c d, W ((c, d), r01) ((x, y), m) = η01 * (φm * uY t0 c) * vB d * star (ψ01 (x, y)))
    (hWm11 : ∀ x y c d, W ((c, d), r11) ((x, y), m) = η11 * (φm * uY t0 c) * vB d * star (ψ11 (x, y)))
    (hWB00 : ∀ x y c d, W ((c, d), r00) ((x, y), mB) = ηB00 * (φB * uY t0 c) * vBp d * star (ψ00 (x, y)))
    (hWB10 : ∀ x y c d, W ((c, d), r10) ((x, y), mB) = ηB10 * (φB * uY t0 c) * vBp d * star (ψ10 (x, y)))
    (hWB01 : ∀ x y c d, W ((c, d), r01) ((x, y), mB) = ηB01 * (φB * uY t0 c) * vBp d * star (ψ01 (x, y)))
    (hWB11 : ∀ x y c d, W ((c, d), r11) ((x, y), mB) = ηB11 * (φB * uY t0 c) * vBp d * star (ψ11 (x, y)))
    (hWA01 : ∀ x y c d, W ((c, d), r01) ((x, y), mA1) = ηA01 * (φA1 * uY (1 - t0) c) * vBA1 d * star (ψ01 (x, y)))
    (hWA11 : ∀ x y c d, W ((c, d), r11) ((x, y), mA1) = ηA11 * (φA1 * uY (1 - t0) c) * vBA1 d * star (ψ11 (x, y)))
    (hK0_mA1 : mediatorBlock (localLiftA g * W) k0 mA1 = 0) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hSuppW'm : ∀ k : Bus, k ≠ k0 → k ≠ l01 → k ≠ l11 → mediatorBlock W' k m = 0 := by
    intro k hk0 h1 h2; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
    by_cases h00 : row = r00
    · subst h00; by_cases hk' : k = k0'
      · subst hk'
        have hP : ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) =
            (uY s0 c * z10 * η00 * φm * vB d * star (ψ00 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
          have hT : ∀ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) =
              uY s0 c * (z10 * star (uY (1 - t0) a')) * (η00 * (φm * uY t0 a') * vB d * star (ψ00 (x, y))) := fun a' => by
            rw [hColG00 a' c k, if_neg hk0, if_pos rfl, hWm00]
          simp_rw [hT]; simp only [Fin.sum_univ_two]; ring
        rw [hP, huY_orth_ne' t0, mul_zero]
      · apply Finset.sum_eq_zero; intro a' _; rw [hColG00, if_neg hk0, if_neg hk', mul_zero, zero_mul]
    · by_cases h10 : row = r10
      · subst h10; by_cases hk' : k = k0'
        · subst hk'
          have hP : ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) =
              (uY (1 - s0) c * z11 * η10 * φm * vB d * star (ψ10 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
            have hT : ∀ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) =
                uY (1 - s0) c * (z11 * star (uY (1 - t0) a')) * (η10 * (φm * uY t0 a') * vB d * star (ψ10 (x, y))) := fun a' => by
              rw [hColG10 a' c k, if_neg hk0, if_pos rfl, hWm10]
            simp_rw [hT]; simp only [Fin.sum_univ_two]; ring
          rw [hP, huY_orth_ne' t0, mul_zero]
        · apply Finset.sum_eq_zero; intro a' _; rw [hColG10, if_neg hk0, if_neg hk', mul_zero, zero_mul]
      · by_cases h01 : row = r01
        · subst h01; apply Finset.sum_eq_zero; intro a' _; rw [hColG01, if_neg h1, zero_mul]
        · by_cases h11 : row = r11
          · subst h11; apply Finset.sum_eq_zero; intro a' _; rw [hColG11, if_neg h2, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), row) ((x, y), m) = 0 := congrFun (congrFun (hSuppM row h00 h10 h01 h11) (a', d)) (x, y)
            rw [hz, mul_zero]
  have hL01 : ∀ x y c d q, W' ((c, d), l01) ((x, y), q) = ∑ a' : Qubit, U01 c a' * W ((a', d), r01) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l01) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r01]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG01 a' c l01, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU01R hColG01 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hL11 : ∀ x y c d q, W' ((c, d), l11) ((x, y), q) = ∑ a' : Qubit, U11 c a' * W ((a', d), r11) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l11) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r11]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG11 a' c l11, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU11R hColG11 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hW'l01_m : ∀ x y c d, W' ((c, d), l01) ((x, y), m) = (η01 * φm) * (U01.mulVec (uY t0) c) * vB d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWm01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_m : ∀ x y c d, W' ((c, d), l11) ((x, y), m) = (η11 * φm) * (U11.mulVec (uY t0) c) * vB d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWm11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l01_A : ∀ x y c d, W' ((c, d), l01) ((x, y), mA1) = (ηA01 * φA1) * (U01.mulVec (uY (1 - t0)) c) * vBA1 d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWA01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_A : ∀ x y c d, W' ((c, d), l11) ((x, y), mA1) = (ηA11 * φA1) * (U11.mulVec (uY (1 - t0)) c) * vBA1 d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWA11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l01_B : ∀ x y c d, W' ((c, d), l01) ((x, y), mB) = (ηB01 * φB) * (U01.mulVec (uY t0) c) * vBp d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWB01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_B : ∀ x y c d, W' ((c, d), l11) ((x, y), mB) = (ηB11 * φB) * (U11.mulVec (uY t0) c) * vBp d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWB11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  -- 1. From `ctx.hAnn W' (matUnit m mA1) = 0`: `U11 uY t0 = γ • U01 uY t0`!
  have hPar : ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ c, U11.mulVec (uY t0) c = γ * U01.mulVec (uY t0) c := by
    have hAnnA := (ctx.hAnn W' hW'mem (matUnit m mA1) (data.hB1 m mA1 hmA1)).1
    rw [partialTraceRight_mul_matUnit] at hAnnA
    have hSub : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ =
        mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mA1)ᴴ +
        mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mA1)ᴴ := by
      have hS : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ =
          ∑ k ∈ ({l01, l11} : Finset Bus), mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_cases hk0 : k = k0
        · rw [hk0, hK0_mA1, Matrix.conjTranspose_zero, Matrix.mul_zero]
        · rw [hSuppW'm k hk0 hk.1 hk.2, Matrix.zero_mul, Matrix.zero_mul]
      rw [hS, Finset.sum_pair hl01_11]
    rw [hSub] at hAnnA
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBA1
    have hOuter : ∀ c1 c2, U01.mulVec (uY t0) c1 * star (U01.mulVec (uY (1 - t0)) c2) =
        U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2) := by
      intro c1 c2; have hAt := congrFun (congrFun hAnnA (c1, d1)) (c2, d2)
      simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
      rw [ab4_rank1_matter_term hP01 hW'l01_m hW'l01_A c1 d1 c2 d2,
          ab4_rank1_matter_term hP11 hW'l11_m hW'l11_A c1 d1 c2 d2] at hAt
      have hRel : η11 * star ηA11 = -(η01 * star ηA01) := by linear_combination hSignA
      have hFac : ((4 : ℂ)⁻¹ * (η01 * star ηA01) * (φm * star φA1) * (vB d1 * star (vBA1 d2))) *
          (U01.mulVec (uY t0) c1 * star (U01.mulVec (uY (1 - t0)) c2) -
           U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2)) = 0 := by
        simp only [star_mul'] at hAt; linear_combination hAt -
          ((4 : ℂ)⁻¹ * (φm * star φA1) * (vB d1 * star (vBA1 d2)) *
            (U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2))) * hRel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη01) (star_ne_zero.mpr (norm_one_ne_zero hηA01))))
          (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφA1))))
          (mul_ne_zero hd1 (star_ne_zero.mpr hd2))))
    obtain ⟨γ, hγ, hEq, _⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit hU01L (huY_self t0))
      (unit_mulVec_unit hU01L (huY_self (1 - t0))) (unit_mulVec_unit hU11L (huY_self t0))
      (unit_mulVec_unit hU11L (huY_self (1 - t0))) hOuter
    exact ⟨γ, hγ, hEq⟩
  -- 2. From `ctx.hAnn W' (matUnit m mB) = 0`: `M_k0 = (1/2) |w⟩⟨w|` has `det = 0`, contradicting `posDef_overlap_lt_quarter`!
  obtain ⟨γ, hγ, hU11_eq⟩ := hPar
  have hAnnB := (ctx.hAnn W' hW'mem (matUnit m mB) (data.hB1 m mB hmB)).1
  rw [partialTraceRight_mul_matUnit] at hAnnB
  have hSubB : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mB)ᴴ =
      mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ +
      mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ +
      mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ := by
    have hS : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mB)ᴴ =
        ∑ k ∈ ({k0, l01, l11} : Finset Bus), mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mB)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hSuppW'm k hk.1 hk.2.1 hk.2.2, Matrix.zero_mul, Matrix.zero_mul]
    rw [hS, Finset.sum_insert (by simp [hk0_l01, hk0_l11]), Finset.sum_pair hl01_11, add_assoc]
  rw [hSubB] at hAnnB
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr00_10.symm hColG00 hColG10 hRowGk0 hRowGk0'
  have hK0_m : ∀ c d x y, W' ((c, d), k0) ((x, y), m) =
      uY s0 c * (z00 * η00 * φm * vB d * star (ψ00 (x, y))) +
      uY (1 - s0) c * (z01 * η10 * φm * vB d * star (ψ10 (x, y))) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]; simp_rw [hWm00, hWm10]
    have h1 : ∑ a', star (uY t0 a') * (η00 * (φm * uY t0 a') * vB d * star (ψ00 (x, y))) =
        η00 * φm * vB d * star (ψ00 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η00 * φm * vB d * star (ψ00 (x, y))) * h
    have h2 : ∑ a', star (uY t0 a') * (η10 * (φm * uY t0 a') * vB d * star (ψ10 (x, y))) =
        η10 * φm * vB d * star (ψ10 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η10 * φm * vB d * star (ψ10 (x, y))) * h
    rw [h1, h2]; ring
  have hK0_B : ∀ c d x y, W' ((c, d), k0) ((x, y), mB) =
      uY s0 c * (z00 * ηB00 * φB * vBp d * star (ψ00 (x, y))) +
      uY (1 - s0) c * (z01 * ηB10 * φB * vBp d * star (ψ10 (x, y))) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), mB) = _; rw [hK0]; simp_rw [hWB00, hWB10]
    have h1 : ∑ a', star (uY t0 a') * (ηB00 * (φB * uY t0 a') * vBp d * star (ψ00 (x, y))) =
        ηB00 * φB * vBp d * star (ψ00 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηB00 * φB * vBp d * star (ψ00 (x, y))) * h
    have h2 : ∑ a', star (uY t0 a') * (ηB10 * (φB * uY t0 a') * vBp d * star (ψ10 (x, y))) =
        ηB10 * φB * vBp d * star (ψ10 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηB10 * φB * vBp d * star (ψ10 (x, y))) * h
    rw [h1, h2]; ring
  -- Extract the `2×2` Alice matrix equation in the `{uY s0, uY (1 - s0)}` basis!
  obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
  let w : Qubit → ℂ := U01.mulVec (uY t0)
  let ov : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ00 x1) * ctx.ω.matrix x1 x2 * ψ10 x2
  have hHerm : ∀ x1 x2 : Path, star (ctx.ω.matrix x2 x1) = ctx.ω.matrix x1 x2 := fun x1 x2 =>
    congrFun (congrFun ctx.ω.positive.1.eq x1) x2
  have hov_conj : ∑ x1 : Path, ∑ x2 : Path, star (ψ10 x1) * ctx.ω.matrix x1 x2 * ψ00 x2 = star ov := by
    dsimp only [ov]; simp only [star_sum, star_mul', star_star, hHerm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  let cOff : ℂ := (z00 * star z01) * (η00 * star η10) * ov
  have hEtaRel : η00 * star ηB10 = (η00 * star ηB00) * (η00 * star η10) := by
    have h1 := norm_one_mul_star hη00; have h2 := norm_one_mul_star hη10
    calc η00 * star ηB10 = η00 * (η10 * star η10) * star ηB10 := by rw [h2, mul_one]
      _ = (η10 * star ηB10) * (η00 * star η10) := by ring
      _ = (η00 * star ηB00) * (η00 * star η10) := by rw [hLam0]
  have hEtaRel' : η10 * star ηB00 = (η00 * star ηB00) * star (η00 * star η10) := by
    have h1 := norm_one_mul_star hη00
    simp only [star_mul', star_star]
    calc η10 * star ηB00 = (η00 * star η00) * (η10 * star ηB00) := by rw [h1, one_mul]
      _ = (η00 * star ηB00) * (star η00 * η10) := by ring
  let M : CMatrix Qubit Qubit := fun i j =>
    if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ else cOff) else (if j = 0 then star cOff else (4 : ℂ)⁻¹)
  let uW : Qubit → ℂ := fun i => if i = 0 then ∑ a, star (uY s0 a) * w a else ∑ a, star (uY (1 - s0) a) * w a
  have hMEq : M = ((2 : ℂ)⁻¹) • Matrix.vecMulVec uW (star uW) := by
    ext i j
    let eI : Qubit → ℂ := if i = 0 then uY s0 else uY (1 - s0)
    let eJ : Qubit → ℂ := if j = 0 then uY s0 else uY (1 - s0)
    have hSand : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
        (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ +
         mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ +
         mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2 = 0 := by
      rw [hAnnB]; simp
    have hK0_val : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
        (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2 =
        ((η00 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2))) * M i j := by
      have h1 : ∀ a1 a2, (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ) (a1, d1) (a2, d2) =
          ∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, mB)) := by
        intro a1 a2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [h1]
      have hSwap : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
          (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, mB))) * eJ a2 =
          ∑ x1 : Path, ∑ x2 : Path,
            (∑ a1 : Qubit, star (eI a1) * W' ((a1, d1), k0) (x1, m)) * ctx.ω.matrix x1 x2 *
            star (∑ a2 : Qubit, star (eJ a2) * W' ((a2, d2), k0) (x2, mB)) := by
        have hPull : ∀ x1 x2,
            (∑ a1 : Qubit, star (eI a1) * W' ((a1, d1), k0) (x1, m)) * ctx.ω.matrix x1 x2 *
            star (∑ a2 : Qubit, star (eJ a2) * W' ((a2, d2), k0) (x2, mB)) =
            ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
              (W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, mB))) * eJ a2 := by
          intro x1 x2; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        simp_rw [hPull]
        calc ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
                (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, mB))) * eJ a2
            = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x1 : Path, ∑ x2 : Path, star (eI a1) *
                (W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, mB))) * eJ a2 := by
                refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
      rw [hSwap]
      have hPm0 : ∀ p : Path, ∑ a1 : Qubit, star (uY s0 a1) * W' ((a1, d1), k0) (p, m) =
          z00 * η00 * φm * vB d1 * star (ψ00 p) := fun ⟨x, y⟩ => by
        simp_rw [hK0_m]
        have hS : ∑ a1, star (uY s0 a1) * (uY s0 a1 * (z00 * η00 * φm * vB d1 * star (ψ00 (x, y))) +
            uY (1 - s0) a1 * (z01 * η10 * φm * vB d1 * star (ψ10 (x, y)))) =
            (∑ a1, star (uY s0 a1) * uY s0 a1) * (z00 * η00 * φm * vB d1 * star (ψ00 (x, y))) +
            (∑ a1, star (uY s0 a1) * uY (1 - s0) a1) * (z01 * η10 * φm * vB d1 * star (ψ10 (x, y))) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_self s0, huY_orth_ne s0]; ring
      have hPm1 : ∀ p : Path, ∑ a1 : Qubit, star (uY (1 - s0) a1) * W' ((a1, d1), k0) (p, m) =
          z01 * η10 * φm * vB d1 * star (ψ10 p) := fun ⟨x, y⟩ => by
        simp_rw [hK0_m]
        have hS : ∑ a1, star (uY (1 - s0) a1) * (uY s0 a1 * (z00 * η00 * φm * vB d1 * star (ψ00 (x, y))) +
            uY (1 - s0) a1 * (z01 * η10 * φm * vB d1 * star (ψ10 (x, y)))) =
            (∑ a1, star (uY (1 - s0) a1) * uY s0 a1) * (z00 * η00 * φm * vB d1 * star (ψ00 (x, y))) +
            (∑ a1, star (uY (1 - s0) a1) * uY (1 - s0) a1) * (z01 * η10 * φm * vB d1 * star (ψ10 (x, y))) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
      have hPB0 : ∀ p : Path, ∑ a2 : Qubit, star (uY s0 a2) * W' ((a2, d2), k0) (p, mB) =
          z00 * ηB00 * φB * vBp d2 * star (ψ00 p) := fun ⟨x, y⟩ => by
        simp_rw [hK0_B]
        have hS : ∑ a2, star (uY s0 a2) * (uY s0 a2 * (z00 * ηB00 * φB * vBp d2 * star (ψ00 (x, y))) +
            uY (1 - s0) a2 * (z01 * ηB10 * φB * vBp d2 * star (ψ10 (x, y)))) =
            (∑ a2, star (uY s0 a2) * uY s0 a2) * (z00 * ηB00 * φB * vBp d2 * star (ψ00 (x, y))) +
            (∑ a2, star (uY s0 a2) * uY (1 - s0) a2) * (z01 * ηB10 * φB * vBp d2 * star (ψ10 (x, y))) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_self s0, huY_orth_ne s0]; ring
      have hPB1 : ∀ p : Path, ∑ a2 : Qubit, star (uY (1 - s0) a2) * W' ((a2, d2), k0) (p, mB) =
          z01 * ηB10 * φB * vBp d2 * star (ψ10 p) := fun ⟨x, y⟩ => by
        simp_rw [hK0_B]
        have hS : ∑ a2, star (uY (1 - s0) a2) * (uY s0 a2 * (z00 * ηB00 * φB * vBp d2 * star (ψ00 (x, y))) +
            uY (1 - s0) a2 * (z01 * ηB10 * φB * vBp d2 * star (ψ10 (x, y)))) =
            (∑ a2, star (uY (1 - s0) a2) * uY s0 a2) * (z00 * ηB00 * φB * vBp d2 * star (ψ00 (x, y))) +
            (∑ a2, star (uY (1 - s0) a2) * uY (1 - s0) a2) * (z01 * ηB10 * φB * vBp d2 * star (ψ10 (x, y))) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · dsimp only [eI, eJ, M]; simp only [ite_true]; simp_rw [hPm0, hPB0]
        have hP : ∑ x1, ∑ x2, (z00 * η00 * φm * vB d1 * star (ψ00 x1)) * ctx.ω.matrix x1 x2 *
            star (z00 * ηB00 * φB * vBp d2 * star (ψ00 x2)) =
            (z00 * star z00) * (η00 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2)) *
              (∑ x1, ∑ x2, star (ψ00 x1) * ctx.ω.matrix x1 x2 * ψ00 x2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
        rw [hP, norm_one_mul_star hz00, hP00]; ring
      · dsimp only [eI, eJ, M]; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; simp_rw [hPm0, hPB1]
        have hP : ∑ x1, ∑ x2, (z00 * η00 * φm * vB d1 * star (ψ00 x1)) * ctx.ω.matrix x1 x2 *
            star (z01 * ηB10 * φB * vBp d2 * star (ψ10 x2)) =
            (z00 * star z01) * (η00 * star ηB10) * (φm * star φB) * (vB d1 * star (vBp d2)) * ov := by
          dsimp only [ov]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
        rw [hP, hEtaRel]; dsimp only [cOff]; ring
      · dsimp only [eI, eJ, M]; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; simp_rw [hPm1, hPB0]
        have hP : ∑ x1, ∑ x2, (z01 * η10 * φm * vB d1 * star (ψ10 x1)) * ctx.ω.matrix x1 x2 *
            star (z00 * ηB00 * φB * vBp d2 * star (ψ00 x2)) =
            (z01 * star z00) * (η10 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2)) *
              (∑ x1, ∑ x2, star (ψ10 x1) * ctx.ω.matrix x1 x2 * ψ00 x2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
        rw [hP, hov_conj, hEtaRel']; dsimp only [cOff]; simp only [star_mul', star_star]; ring
      · dsimp only [eI, eJ, M]; simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]; simp_rw [hPm1, hPB1]
        have hP : ∑ x1, ∑ x2, (z01 * η10 * φm * vB d1 * star (ψ10 x1)) * ctx.ω.matrix x1 x2 *
            star (z01 * ηB10 * φB * vBp d2 * star (ψ10 x2)) =
            (z01 * star z01) * (η10 * star ηB10) * (φm * star φB) * (vB d1 * star (vBp d2)) *
              (∑ x1, ∑ x2, star (ψ10 x1) * ctx.ω.matrix x1 x2 * ψ10 x2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
        rw [hP, norm_one_mul_star hz01, hP10, ← hLam0]; ring
    have hL01_val : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
        (mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2 =
        -((4 : ℂ)⁻¹ * (η00 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2))) * (uW i * star (uW j)) := by
      have hTerm : ∀ a1 a2, (mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ) (a1, d1) (a2, d2) =
          (4 : ℂ)⁻¹ * (η01 * star ηB01) * (φm * star φB) * (vB d1 * star (vBp d2)) * (w a1 * star (w a2)) := by
        intro a1 a2
        rw [ab4_rank1_matter_term hP01 hW'l01_m hW'l01_B a1 d1 a2 d2]
        simp only [w, star_mul']; ring
      simp_rw [hTerm]
      have hS1 : η01 * star ηB01 = -(η00 * star ηB00) := by linear_combination hSign0
      have hPull : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
          ((4 : ℂ)⁻¹ * (η01 * star ηB01) * (φm * star φB) * (vB d1 * star (vBp d2)) * (w a1 * star (w a2))) * eJ a2 =
          ((4 : ℂ)⁻¹ * (η01 * star ηB01) * (φm * star φB) * (vB d1 * star (vBp d2))) *
          ((∑ a1, star (eI a1) * w a1) * star (∑ a2, star (eJ a2) * w a2)) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hPull, hS1]
      have hEI : ∑ a1, star (eI a1) * w a1 = uW i := by rcases qubit_cases i with rfl | rfl <;> rfl
      have hEJ : ∑ a2, star (eJ a2) * w a2 = uW j := by rcases qubit_cases j with rfl | rfl <;> rfl
      rw [hEI, hEJ]; ring
    have hL11_val : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
        (mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2 =
        -((4 : ℂ)⁻¹ * (η00 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2))) * (uW i * star (uW j)) := by
      have hTerm : ∀ a1 a2, (mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ) (a1, d1) (a2, d2) =
          (4 : ℂ)⁻¹ * (η11 * star ηB11) * (φm * star φB) * (vB d1 * star (vBp d2)) * (w a1 * star (w a2)) := by
        intro a1 a2
        rw [ab4_rank1_matter_term hP11 hW'l11_m hW'l11_B a1 d1 a2 d2]
        have hγ1 := norm_one_mul_star hγ
        simp only [w, hU11_eq, star_mul']
        linear_combination ((4 : ℂ)⁻¹ * (η11 * star ηB11) * (φm * star φB) * (vB d1 * star (vBp d2)) *
          (U01.mulVec (uY t0) a1 * star (U01.mulVec (uY t0) a2))) * hγ1
      simp_rw [hTerm]
      have hS1 : η11 * star ηB11 = -(η00 * star ηB00) := by linear_combination hSign1 + hLam0
      have hPull : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
          ((4 : ℂ)⁻¹ * (η11 * star ηB11) * (φm * star φB) * (vB d1 * star (vBp d2)) * (w a1 * star (w a2))) * eJ a2 =
          ((4 : ℂ)⁻¹ * (η11 * star ηB11) * (φm * star φB) * (vB d1 * star (vBp d2))) *
          ((∑ a1, star (eI a1) * w a1) * star (∑ a2, star (eJ a2) * w a2)) := by
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hPull, hS1]
      have hEI : ∑ a1, star (eI a1) * w a1 = uW i := by rcases qubit_cases i with rfl | rfl <;> rfl
      have hEJ : ∑ a2, star (eJ a2) * w a2 = uW j := by rcases qubit_cases j with rfl | rfl <;> rfl
      rw [hEI, hEJ]; ring
    have hSplit : ∑ a1 : Qubit, ∑ a2 : Qubit, star (eI a1) *
        (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ +
         mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ +
         mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2 =
        (∑ a1, ∑ a2, star (eI a1) * (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2) +
        (∑ a1, ∑ a2, star (eI a1) * (mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2) +
        (∑ a1, ∑ a2, star (eI a1) * (mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mB)ᴴ) (a1, d1) (a2, d2) * eJ a2) := by
      simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
    rw [hSplit, hK0_val, hL01_val, hL11_val] at hSand
    have hFac : ((η00 * star ηB00) * (φm * star φB) * (vB d1 * star (vBp d2))) *
        (M i j - (2 : ℂ)⁻¹ * (uW i * star (uW j))) = 0 := by linear_combination hSand
    have h0 := (mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη00) (star_ne_zero.mpr (norm_one_ne_zero hηB00)))
        (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφB))))
        (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    exact sub_eq_zero.mp h0
  -- Take determinant of `hMEq`: `1/16 - ‖ov‖² = 0`, contradicting `posDef_overlap_lt_quarter`!
  have hDetEq := congrArg Matrix.det hMEq
  rw [Matrix.det_smul, Matrix.det_fin_two, Matrix.det_fin_two] at hDetEq
  simp only [M, Matrix.vecMulVec_apply, Pi.star_apply, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hDetEq
  have hRhs0 : ((2 : ℂ)⁻¹ ^ Fintype.card Qubit) * (uW 0 * star (uW 0) * (uW 1 * star (uW 1)) -
      uW 0 * star (uW 1) * (uW 1 * star (uW 0))) = 0 := by ring
  rw [hRhs0] at hDetEq
  have hNormEq : cOff * star cOff = ((‖ov‖ ^ 2 : ℝ) : ℂ) := by
    have hN : ‖cOff‖ = ‖ov‖ := by simp [cOff, hz00, hz01, hη00, hη10]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hN]
  rw [hNormEq] at hDetEq
  have hRe := congrArg Complex.re hDetEq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hRe
  have h16 : ((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹).re = (16 : ℝ)⁻¹ := by norm_num
  rw [h16] at hRe
  have hLt := posDef_overlap_lt_quarter hPosDef hψ00 hψ10 hψ00_10 hP00 hP10
  have hSqLt : ‖ov‖ ^ 2 < ((4 : ℝ)⁻¹) ^ 2 := by nlinarith [norm_nonneg ov]
  norm_num at hSqLt
  linarith

/-- **Rank-Agnostic Split-Alice B-Ring Half-Merge Closure (`ab4_shared_pair_half_mono_to_hm`):**
Under the EXACT hypotheses of `ab4_shared_pair_half_mono_both_false` WITHOUT `PosDef ω` (working
for ALL `TypeIICell_RankGe3`, both `rank = 3` and `rank = 4`), `localLiftA g * W` cleanly enters
State 5 `ColHalfMergeA (localLiftA g * W) m`! -/
theorem ab4_shared_pair_half_mono_to_hm
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m mB mA1 r00 r10 r01 r11 k0 k0' l01 l11 : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 φm φB φA1 : ℂ} {vB vBp vBA1 : Qubit → ℂ}
    {η00 η10 η01 η11 ηB00 ηB10 ηB01 ηB11 ηA01 ηA11 : ℂ}
    {ψ00 ψ10 ψ01 ψ11 : Path → ℂ} {U01 U11 : CMatrix Qubit Qubit}
    (hmB : m ≠ mB) (hmA1 : m ≠ mA1) (hmBA1 : mA1 ≠ mB)
    (hr00_10 : r00 ≠ r10) (hk0ne : k0 ≠ k0') (hl01_11 : l01 ≠ l11)
    (hk0_l01 : k0 ≠ l01) (hk0_l11 : k0 ≠ l11)
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hφm : ‖φm‖ = 1) (hφB : ‖φB‖ = 1) (hφA1 : ‖φA1‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBp d = 0)
    (hvBA1 : ∑ d : Qubit, star (vBA1 d) * vBA1 d = 1)
    (hη00 : ‖η00‖ = 1) (hη10 : ‖η10‖ = 1) (hη01 : ‖η01‖ = 1) (hη11 : ‖η11‖ = 1)
    (hηB00 : ‖ηB00‖ = 1) (_hηB10 : ‖ηB10‖ = 1) (hηB01 : ‖ηB01‖ = 1) (hηB11 : ‖ηB11‖ = 1)
    (hηA01 : ‖ηA01‖ = 1) (hηA11 : ‖ηA11‖ = 1)
    (hLam0 : η00 * star ηB00 = η10 * star ηB10)
    (hLam1 : η01 * star ηB01 = η11 * star ηB11)
    (hSignA : η01 * star ηA01 + η11 * star ηA11 = 0)
    (hψ00 : ∑ p : Path, star (ψ00 p) * ψ00 p = 1) (hψ10 : ∑ p : Path, star (ψ10 p) * ψ10 p = 1)
    (hψ01 : ∑ p : Path, star (ψ01 p) * ψ01 p = 1) (hψ11 : ∑ p : Path, star (ψ11 p) * ψ11 p = 1)
    (hψ00_10 : ∑ p : Path, star (ψ00 p) * ψ10 p = 0)
    (hψ00_01 : ∑ p : Path, star (ψ00 p) * ψ01 p = 0)
    (hψ00_11 : ∑ p : Path, star (ψ00 p) * ψ11 p = 0)
    (hψ10_01 : ∑ p : Path, star (ψ10 p) * ψ01 p = 0)
    (hψ10_11 : ∑ p : Path, star (ψ10 p) * ψ11 p = 0)
    (hψ01_11 : ∑ p : Path, star (ψ01 p) * ψ11 p = 0)
    (hP01 : ∑ x1 : Path, ∑ x2 : Path, star (ψ01 x1) * ctx.ω.matrix x1 x2 * ψ01 x2 = (4 : ℂ)⁻¹)
    (hP11 : ∑ x1 : Path, ∑ x2 : Path, star (ψ11 x1) * ctx.ω.matrix x1 x2 * ψ11 x2 = (4 : ℂ)⁻¹)
    (hColG00 : ∀ a c m', g (c, m') (a, r00) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG10 : ∀ a c m', g (c, m') (a, r10) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hU01L : U01ᴴ * U01 = 1) (hU01R : U01 * U01ᴴ = 1)
    (hU11L : U11ᴴ * U11 = 1) (hU11R : U11 * U11ᴴ = 1)
    (hColG01 : ∀ a c m', g (c, m') (a, r01) = if m' = l01 then U01 c a else 0)
    (hColG11 : ∀ a c m', g (c, m') (a, r11) = if m' = l11 then U11 c a else 0)
    (hRow01 : RowRayAB4 W r01) (hRow11 : RowRayAB4 W r11)
    (hSuppM : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row m = 0)
    (hSuppB : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row mB = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ m → c ≠ mB → mediatorBlock (localLiftA g * W) k0 c = 0)
    (hWm00 : ∀ x y c d, W ((c, d), r00) ((x, y), m) = η00 * (φm * uY t0 c) * vB d * star (ψ00 (x, y)))
    (hWm10 : ∀ x y c d, W ((c, d), r10) ((x, y), m) = η10 * (φm * uY t0 c) * vB d * star (ψ10 (x, y)))
    (hWm01 : ∀ x y c d, W ((c, d), r01) ((x, y), m) = η01 * (φm * uY t0 c) * vB d * star (ψ01 (x, y)))
    (hWm11 : ∀ x y c d, W ((c, d), r11) ((x, y), m) = η11 * (φm * uY t0 c) * vB d * star (ψ11 (x, y)))
    (hWB00 : ∀ x y c d, W ((c, d), r00) ((x, y), mB) = ηB00 * (φB * uY t0 c) * vBp d * star (ψ00 (x, y)))
    (hWB10 : ∀ x y c d, W ((c, d), r10) ((x, y), mB) = ηB10 * (φB * uY t0 c) * vBp d * star (ψ10 (x, y)))
    (hWB01 : ∀ x y c d, W ((c, d), r01) ((x, y), mB) = ηB01 * (φB * uY t0 c) * vBp d * star (ψ01 (x, y)))
    (hWB11 : ∀ x y c d, W ((c, d), r11) ((x, y), mB) = ηB11 * (φB * uY t0 c) * vBp d * star (ψ11 (x, y)))
    (hWA01 : ∀ x y c d, W ((c, d), r01) ((x, y), mA1) = ηA01 * (φA1 * uY (1 - t0) c) * vBA1 d * star (ψ01 (x, y)))
    (hWA11 : ∀ x y c d, W ((c, d), r11) ((x, y), mA1) = ηA11 * (φA1 * uY (1 - t0) c) * vBA1 d * star (ψ11 (x, y))) :
    ColHalfMergeA (localLiftA g * W) m := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hSuppW' : ∀ (q : Bus) (φq : ℂ) (vBq : Qubit → ℂ) (ηq00 ηq10 : ℂ),
      (∀ row, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row q = 0) →
      (∀ x y c d, W ((c, d), r00) ((x, y), q) = ηq00 * (φq * uY t0 c) * vBq d * star (ψ00 (x, y))) →
      (∀ x y c d, W ((c, d), r10) ((x, y), q) = ηq10 * (φq * uY t0 c) * vBq d * star (ψ10 (x, y))) →
      ∀ k : Bus, k ≠ k0 → k ≠ l01 → k ≠ l11 → mediatorBlock W' k q = 0 := by
    intro q φq vBq ηq00 ηq10 hSq hWq00 hWq10 k hk0 h1 h2
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), q) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
    by_cases h00 : row = r00
    · subst h00; by_cases hk' : k = k0'
      · subst hk'
        have hP : ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), q) =
            (uY s0 c * z10 * ηq00 * φq * vBq d * star (ψ00 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
          have hT : ∀ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), q) =
              uY s0 c * (z10 * star (uY (1 - t0) a')) * (ηq00 * (φq * uY t0 a') * vBq d * star (ψ00 (x, y))) := fun a' => by
            rw [hColG00 a' c k, if_neg hk0, if_pos rfl, hWq00]
          simp_rw [hT]; simp only [Fin.sum_univ_two]; ring
        rw [hP, huY_orth_ne' t0, mul_zero]
      · apply Finset.sum_eq_zero; intro a' _; rw [hColG00, if_neg hk0, if_neg hk', mul_zero, zero_mul]
    · by_cases h10 : row = r10
      · subst h10; by_cases hk' : k = k0'
        · subst hk'
          have hP : ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), q) =
              (uY (1 - s0) c * z11 * ηq10 * φq * vBq d * star (ψ10 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
            have hT : ∀ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), q) =
                uY (1 - s0) c * (z11 * star (uY (1 - t0) a')) * (ηq10 * (φq * uY t0 a') * vBq d * star (ψ10 (x, y))) := fun a' => by
              rw [hColG10 a' c k, if_neg hk0, if_pos rfl, hWq10]
            simp_rw [hT]; simp only [Fin.sum_univ_two]; ring
          rw [hP, huY_orth_ne' t0, mul_zero]
        · apply Finset.sum_eq_zero; intro a' _; rw [hColG10, if_neg hk0, if_neg hk', mul_zero, zero_mul]
      · by_cases h01 : row = r01
        · subst h01; apply Finset.sum_eq_zero; intro a' _; rw [hColG01, if_neg h1, zero_mul]
        · by_cases h11 : row = r11
          · subst h11; apply Finset.sum_eq_zero; intro a' _; rw [hColG11, if_neg h2, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSq row h00 h10 h01 h11) (a', d)) (x, y)
            rw [hz, mul_zero]
  have hSuppW'm := hSuppW' m φm vB η00 η10 hSuppM hWm00 hWm10
  have hSuppW'B := hSuppW' mB φB vBp ηB00 ηB10 hSuppB hWB00 hWB10
  have hL01 : ∀ x y c d q, W' ((c, d), l01) ((x, y), q) = ∑ a' : Qubit, U01 c a' * W ((a', d), r01) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l01) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r01]
    · exact Finset.sum_congr rfl fun a' _ => by rw [hColG01 a' c l01, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU01R hColG01 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hL11 : ∀ x y c d q, W' ((c, d), l11) ((x, y), q) = ∑ a' : Qubit, U11 c a' * W ((a', d), r11) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l11) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r11]
    · exact Finset.sum_congr rfl fun a' _ => by rw [hColG11 a' c l11, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU11R hColG11 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hMonoRow : ∀ (r_in l_out : Bus) (U : CMatrix Qubit Qubit), Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ x y c d q, W' ((c, d), l_out) ((x, y), q) = ∑ a' : Qubit, U c a' * W ((a', d), r_in) ((x, y), q)) →
      RowRayAB4 W r_in → RowRayAB4 W' l_out := by
    intro r_in l_out U hUL hUR hL hRowIn
    rcases hRowIn with ⟨col, UA, UB, ζ, ψ, hInj, hUAL, hUAR, hUB, hζ, hψ, hSuppR, hEnt⟩ |
        ⟨col, UA, UB, ζ, ψ, hInj, hUAL, hUAR, hUB, hζ, hψ, hSuppR, hEnt⟩
    · left
      refine ⟨col, U * UA, UB, ζ, ψ, hInj, ?_, ?_, hUB, hζ, hψ, ?_, ?_⟩
      · calc (U * UA)ᴴ * (U * UA) = UAᴴ * (Uᴴ * U) * UA := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUL, Matrix.mul_one, hUAL]
      · calc (U * UA) * (U * UA)ᴴ = U * (UA * UAᴴ) * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUAR, Matrix.mul_one, hUR]
      · intro q hq; ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), l_out) ((x, y), q) = 0; rw [hL]
        exact Finset.sum_eq_zero fun a' _ => by
          have hz : W ((a', d), r_in) ((x, y), q) = 0 := congrFun (congrFun (hSuppR q hq) (a', d)) (x, y)
          rw [hz, mul_zero]
      · intro i j a b c d; rw [hL]; simp_rw [hEnt i j a b]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · right
      refine ⟨col, UA, fun i => U * UB i, ζ, ψ, hInj, hUAL, hUAR, ?_, hζ, hψ, ?_, ?_⟩
      · intro i; constructor
        · calc (U * UB i)ᴴ * (U * UB i) = (UB i)ᴴ * (Uᴴ * U) * UB i := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUL, Matrix.mul_one, (hUB i).1]
        · calc (U * UB i) * (U * UB i)ᴴ = U * (UB i * (UB i)ᴴ) * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [(hUB i).2, Matrix.mul_one, hUR]
      · intro q hq; ext ⟨d, c⟩ ⟨y, x⟩; change W' ((c, d), l_out) ((x, y), q) = 0; rw [hL]
        exact Finset.sum_eq_zero fun a' _ => by
          have hz : W ((a', d), r_in) ((x, y), q) = 0 := congrFun (congrFun (hSuppR q hq) (d, a')) (y, x)
          rw [hz, mul_zero]
      · intro i j a b c d; change W' ((d, c), l_out) ((b, a), col i j) = _; rw [hL]
        have hE' : ∀ a', W ((a', c), r_in) ((b, a), col i j) = ζ i j * UA c i * UB i a' j * star (ψ (a, b)) := fun a' => hEnt i j a b c a'
        simp_rw [hE']; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hW'l01_m : ∀ x y c d, W' ((c, d), l01) ((x, y), m) = (η01 * φm) * U01.mulVec (uY t0) c * vB d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWm01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_m : ∀ x y c d, W' ((c, d), l11) ((x, y), m) = (η11 * φm) * U11.mulVec (uY t0) c * vB d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWm11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l01_B : ∀ x y c d, W' ((c, d), l01) ((x, y), mB) = (ηB01 * φB) * U01.mulVec (uY t0) c * vBp d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWB01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_B : ∀ x y c d, W' ((c, d), l11) ((x, y), mB) = (ηB11 * φB) * U11.mulVec (uY t0) c * vBp d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWB11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l01_A : ∀ x y c d, W' ((c, d), l01) ((x, y), mA1) = (ηA01 * φA1) * U01.mulVec (uY (1 - t0)) c * vBA1 d * star (ψ01 (x, y)) := by
    intro x y c d; rw [hL01]; simp_rw [hWA01]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hW'l11_A : ∀ x y c d, W' ((c, d), l11) ((x, y), mA1) = (ηA11 * φA1) * U11.mulVec (uY (1 - t0)) c * vBA1 d * star (ψ11 (x, y)) := by
    intro x y c d; rw [hL11]; simp_rw [hWA11]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hPar : ∃ γ : ℂ, ‖γ‖ = 1 ∧
      U11.mulVec (uY t0) = γ • U01.mulVec (uY t0) ∧
      U11.mulVec (uY (1 - t0)) = γ • U01.mulVec (uY (1 - t0)) := by
    have hAnnA := (ctx.hAnn W' hW'mem (matUnit m mA1) (data.hB1 m mA1 hmA1)).1
    rw [partialTraceRight_mul_matUnit] at hAnnA
    have hSub : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ =
        mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mA1)ᴴ +
        mediatorBlock W' l11 m * ctx.ω.matrix * (mediatorBlock W' l11 mA1)ᴴ := by
      have hS : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ =
          ∑ k ∈ ({l01, l11} : Finset Bus), mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k mA1)ᴴ := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_cases hk0 : k = k0
        · rw [hk0, hSuppK0 mA1 hmA1.symm hmBA1, Matrix.conjTranspose_zero, Matrix.mul_zero]
        · rw [hSuppW'm k hk0 hk.1 hk.2, Matrix.zero_mul, Matrix.zero_mul]
      rw [hS, Finset.sum_pair hl01_11]
    rw [hSub] at hAnnA
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBA1
    have hOuter : ∀ c1 c2, U01.mulVec (uY t0) c1 * star (U01.mulVec (uY (1 - t0)) c2) =
        U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2) := by
      intro c1 c2; have hAt := congrFun (congrFun hAnnA (c1, d1)) (c2, d2)
      simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
      rw [ab4_rank1_matter_term hP01 hW'l01_m hW'l01_A c1 d1 c2 d2,
          ab4_rank1_matter_term hP11 hW'l11_m hW'l11_A c1 d1 c2 d2] at hAt
      have hRel : η11 * star ηA11 = -(η01 * star ηA01) := by linear_combination hSignA
      have hFac : ((4 : ℂ)⁻¹ * (η01 * star ηA01) * (φm * star φA1) * (vB d1 * star (vBA1 d2))) *
          (U01.mulVec (uY t0) c1 * star (U01.mulVec (uY (1 - t0)) c2) -
           U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2)) = 0 := by
        simp only [star_mul'] at hAt; linear_combination hAt -
          ((4 : ℂ)⁻¹ * (φm * star φA1) * (vB d1 * star (vBA1 d2)) *
            (U11.mulVec (uY t0) c1 * star (U11.mulVec (uY (1 - t0)) c2))) * hRel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη01) (star_ne_zero.mpr (norm_one_ne_zero hηA01))))
          (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφA1))))
          (mul_ne_zero hd1 (star_ne_zero.mpr hd2))))
    obtain ⟨γ, hγ, h1, h2⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit hU01L (huY_self t0))
      (unit_mulVec_unit hU01L (huY_self (1 - t0))) (unit_mulVec_unit hU11L (huY_self t0))
      (unit_mulVec_unit hU11L (huY_self (1 - t0))) hOuter
    exact ⟨γ, hγ, funext h1, funext h2⟩
  obtain ⟨γ, hγ, hU11_eq, hU11_eq'⟩ := hPar
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr00_10.symm hColG00 hColG10 hRowGk0 hRowGk0'
  let wA : Qubit → ℂ := U01.mulVec (uY t0)
  let wAp : Qubit → ℂ := U01.mulVec (uY (1 - t0))
  let L0 : CMatrix Qubit Path := fun c p =>
    uY s0 c * (z00 * η00 * φm * star (ψ00 p)) + uY (1 - s0) c * (z01 * η10 * φm * star (ψ10 p))
  let α : ℂ := ηB00 * star η00 * φB * star φm
  let V0 : CMatrix Qubit Qubit := α • (1 : CMatrix Qubit Qubit)
  have hα : ‖α‖ = 1 := by simp [α, hηB00, hη00, hφB, hφm]
  have hL0_coisom : L0 * L0ᴴ = 1 := by
    ext c1 c2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, L0]
    have hExp : ∑ p : Path,
        (uY s0 c1 * (z00 * η00 * φm * star (ψ00 p)) + uY (1 - s0) c1 * (z01 * η10 * φm * star (ψ10 p))) *
        star (uY s0 c2 * (z00 * η00 * φm * star (ψ00 p)) + uY (1 - s0) c2 * (z01 * η10 * φm * star (ψ10 p))) =
        (uY s0 c1 * star (uY s0 c2)) * ((z00 * star z00) * (η00 * star η00) * (φm * star φm)) *
          (∑ p, star (ψ00 p) * ψ00 p) +
        (uY s0 c1 * star (uY (1 - s0) c2)) * (z00 * star z01 * η00 * star η10 * (φm * star φm)) *
          (∑ p, star (ψ00 p) * ψ10 p) +
        (uY (1 - s0) c1 * star (uY s0 c2)) * (z01 * star z00 * η10 * star η00 * (φm * star φm)) *
          (∑ p, star (ψ10 p) * ψ00 p) +
        (uY (1 - s0) c1 * star (uY (1 - s0) c2)) * ((z01 * star z01) * (η10 * star η10) * (φm * star φm)) *
          (∑ p, star (ψ10 p) * ψ10 p) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [star_add, star_mul', star_star]; ring
    have hψ10_00 : ∑ p : Path, star (ψ10 p) * ψ00 p = 0 := by
      have hs := congrArg star hψ00_10; simp only [star_sum, star_mul', star_star, star_zero] at hs
      rw [← hs]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hExp, hψ00, hψ10, hψ00_10, hψ10_00, norm_one_mul_star hz00, norm_one_mul_star hz01,
        norm_one_mul_star hη00, norm_one_mul_star hη10, norm_one_mul_star hφm]
    simpa [mul_one, mul_zero, add_zero, zero_add] using uY_complete s0 c1 c2
  have hV0L : V0ᴴ * V0 = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, mul_comm (star α), norm_one_mul_star hα, one_smul]
  have hV0R : V0 * V0ᴴ = 1 := mul_eq_one_comm.mp hV0L
  have hwA_orth : ∑ c : Qubit, star (wA c) * wAp c = 0 := by
    have hU : ∑ c : Qubit, star (U01.mulVec (uY t0) c) * U01.mulVec (uY (1 - t0)) c =
        ∑ a : Qubit, star (uY t0 a) * uY (1 - t0) a := by
      calc ∑ c, star (U01.mulVec (uY t0) c) * U01.mulVec (uY (1 - t0)) c
          = ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (U01ᴴ * U01) a1 a2 * uY (1 - t0) a2 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, star_add, star_mul']; ring
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (1 : CMatrix Qubit Qubit) a1 a2 * uY (1 - t0) a2 := by rw [hU01L]
        _ = ∑ a : Qubit, star (uY t0 a) * uY (1 - t0) a := by simp [Matrix.one_apply, Fin.sum_univ_two]
    rw [hU]; have hne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
    simpa [hne] using uY_orth t0 (1 - t0)
  have hα_rel0 : α * (η00 * φm) = ηB00 * φB := by
    dsimp only [α]
    have h1 := norm_one_mul_star hη00; have h2 := norm_one_mul_star hφm
    calc ηB00 * star η00 * φB * star φm * (η00 * φm)
        = ηB00 * φB * (η00 * star η00) * (φm * star φm) := by ring
      _ = ηB00 * φB := by rw [h1, h2, mul_one, mul_one]
  have hα_rel1 : α * (η10 * φm) = ηB10 * φB := by
    have hE : ηB00 * star η00 = ηB10 * star η10 := by
      have hs := congrArg star hLam0; simp only [star_mul', star_star] at hs; linear_combination hs
    dsimp only [α]; rw [hE]
    have h1 := norm_one_mul_star hη10; have h2 := norm_one_mul_star hφm
    calc ηB10 * star η10 * φB * star φm * (η10 * φm)
        = ηB10 * φB * (η10 * star η10) * (φm * star φm) := by ring
      _ = ηB10 * φB := by rw [h1, h2, mul_one, mul_one]
  refine ⟨mB, mA1, k0, l01, l11, wA, wAp, vB, vBp, vBA1, L0, V0,
    η01 * φm, η11 * φm * γ, ηB01 * φB, ηB11 * φB * γ, ηA01 * φA1, ηA11 * φA1 * γ, ψ01, ψ11,
    hmB.symm, hmA1.symm, hmBA1, hk0_l01, hk0_l11, hl01_11,
    unit_mulVec_unit hU01L (huY_self t0), unit_mulVec_unit hU01L (huY_self (1 - t0)), hwA_orth,
    hvB, hvBp, hvBorth, hvBA1, hL0_coisom, hV0L, hV0R,
    by simp [hη01, hφm], by simp [hη11, hφm, hγ], by simp [hηB01, hφB], by simp [hηB11, hφB, hγ],
    by simp [hηA01, hφA1], by simp [hηA11, hφA1, hγ],
    hψ01, hψ11, hψ01_11, ?_, ?_,
    hMonoRow r01 l01 U01 hU01L hU01R hL01 hRow01,
    hMonoRow r11 l11 U11 hU11L hU11R hL11 hRow11,
    fun r h1 h2 h3 => ⟨hSuppW'm r h1 h2 h3, hSuppW'B r h1 h2 h3⟩,
    hSuppK0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext c; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, L0]
    have hS : ∑ p : Path, (uY s0 c * (z00 * η00 * φm * star (ψ00 p)) +
        uY (1 - s0) c * (z01 * η10 * φm * star (ψ10 p))) * ψ01 p =
        (uY s0 c * z00 * η00 * φm) * (∑ p, star (ψ00 p) * ψ01 p) +
        (uY (1 - s0) c * z01 * η10 * φm) * (∑ p, star (ψ10 p) * ψ01 p) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring
    rw [hS, hψ00_01, hψ10_01]; ring
  · ext c; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, L0]
    have hS : ∑ p : Path, (uY s0 c * (z00 * η00 * φm * star (ψ00 p)) +
        uY (1 - s0) c * (z01 * η10 * φm * star (ψ10 p))) * ψ11 p =
        (uY s0 c * z00 * η00 * φm) * (∑ p, star (ψ00 p) * ψ11 p) +
        (uY (1 - s0) c * z01 * η10 * φm) * (∑ p, star (ψ10 p) * ψ11 p) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring
    rw [hS, hψ00_11, hψ10_11]; ring
  · intro x y c d; change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]; simp_rw [hWm00, hWm10]
    have h1 : ∑ a', star (uY t0 a') * (η00 * (φm * uY t0 a') * vB d * star (ψ00 (x, y))) =
        η00 * φm * vB d * star (ψ00 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η00 * φm * vB d * star (ψ00 (x, y))) * h
    have h2 : ∑ a', star (uY t0 a') * (η10 * (φm * uY t0 a') * vB d * star (ψ10 (x, y))) =
        η10 * φm * vB d * star (ψ10 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η10 * φm * vB d * star (ψ10 (x, y))) * h
    rw [h1, h2]; dsimp only [L0]; ring
  · intro x y c d; change (localLiftA g * W) ((c, d), k0) ((x, y), mB) = _; rw [hK0]; simp_rw [hWB00, hWB10]
    have h1 : ∑ a', star (uY t0 a') * (ηB00 * (φB * uY t0 a') * vBp d * star (ψ00 (x, y))) =
        ηB00 * φB * vBp d * star (ψ00 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηB00 * φB * vBp d * star (ψ00 (x, y))) * h
    have h2 : ∑ a', star (uY t0 a') * (ηB10 * (φB * uY t0 a') * vBp d * star (ψ10 (x, y))) =
        ηB10 * φB * vBp d * star (ψ10 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηB10 * φB * vBp d * star (ψ10 (x, y))) * h
    rw [h1, h2]
    have hVL : (V0 * L0) c (x, y) = α * L0 c (x, y) := by
      simp [V0, Matrix.smul_mul, Matrix.one_mul]
    rw [hVL]; dsimp only [L0]
    linear_combination -(vBp d * uY s0 c * z00 * star (ψ00 (x, y))) * hα_rel0
      - (vBp d * uY (1 - s0) c * z01 * star (ψ10 (x, y))) * hα_rel1
  · exact hW'l01_m
  · intro x y c d; rw [hW'l11_m, hU11_eq]; simp only [Pi.smul_apply, smul_eq_mul, wA]; ring
  · exact hW'l01_B
  · intro x y c d; rw [hW'l11_B, hU11_eq]; simp only [Pi.smul_apply, smul_eq_mul, wA]; ring
  · exact hW'l01_A
  · intro x y c d; rw [hW'l11_A, hU11_eq']; simp only [Pi.smul_apply, smul_eq_mul, wAp]; ring
  · have hγ1 := norm_one_mul_star hγ
    simp only [star_mul']
    calc η01 * φm * (star ηA01 * star φA1) + η11 * φm * γ * (star ηA11 * star φA1 * star γ)
        = (φm * star φA1) * (η01 * star ηA01 + (γ * star γ) * (η11 * star ηA11)) := by ring
      _ = (φm * star φA1) * (η01 * star ηA01 + η11 * star ηA11) := by rw [hγ1, one_mul]
      _ = 0 := by rw [hSignA, mul_zero]
  · have hγ1 := norm_one_mul_star hγ
    simp only [star_mul']
    calc η01 * φm * (star ηB01 * star φB)
        = (φm * star φB) * (η01 * star ηB01) := by ring
      _ = (φm * star φB) * (η11 * star ηB11) := by rw [hLam1]
      _ = (φm * star φB) * ((γ * star γ) * (η11 * star ηB11)) := by rw [hγ1, one_mul]
      _ = η11 * φm * γ * (star ηB11 * star φB * star γ) := by ring

end B1TypeIIRankGe3RayAB4Shared

end SixBirdsQGGR.Verdict
