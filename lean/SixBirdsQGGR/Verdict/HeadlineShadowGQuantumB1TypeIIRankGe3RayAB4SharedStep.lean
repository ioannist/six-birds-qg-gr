import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Disj3B

/-!
# Diagonal B1 Type II — `ColRayAB4` Shared-Pair Alice Step (`RayAB4SharedStep`)

Proves `ab4_shared_stepA`: whenever `ColRayAB4 W m` holds (`W ∈ ctx.G`, `AutoStateRankGe3 W`)
and `localLiftA g ∈ ctx.G` pairs two distinct rows `{r1, r2} ⊂ {r a b}` into `{k0, k0'}`,
`ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m` holds across ALL 4 topologies
(`Open-Open`, `B-Ring`, `A-Ring`, `Closed 4×4`) and ALL 3 pair types (`same-b`, `same-a`, `diag`)
on ALL of `TypeIICell_RankGe3 ctx` (rank 3 and rank 4, ZERO `PosDef` hypotheses).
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

section B1TypeIIRankGe3RayAB4SharedStep

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pair_ne_not_and {α β : Type} {a1 a2 : α} {b1 b2 : β} (h : (a1, b1) ≠ (a2, b2)) :
    ¬(a1 = a2 ∧ b1 = b2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)

/-! ### Helper 1: Basic `RowRayAB4` / `fwd_W` / Singleton-Overlap & Normalized-Pair Utilities -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma qubit_fin4_pair_exhaust {r : Qubit → Qubit → Bus}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    {a1 b1 a2 b2 : Qubit} (hne : (a1, b1) ≠ (a2, b2)) :
    ∃ (a3 b3 a4 b4 : Qubit),
      (a3, b3) ≠ (a1, b1) ∧ (a3, b3) ≠ (a2, b2) ∧
      (a4, b4) ≠ (a1, b1) ∧ (a4, b4) ≠ (a2, b2) ∧ (a3, b3) ≠ (a4, b4) ∧
      (∀ a b : Qubit, (a, b) = (a1, b1) ∨ (a, b) = (a2, b2) ∨ (a, b) = (a3, b3) ∨ (a, b) = (a4, b4)) ∧
      (∀ row : Bus, row ≠ r a1 b1 → row ≠ r a2 b2 → row ≠ r a3 b3 → row ≠ r a4 b4 →
        ∀ a b : Qubit, row ≠ r a b) := by
  have _ := hrInj
  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
    rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | (first
        | refine ⟨1, 0, 1, 1, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        | refine ⟨0, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        | refine ⟨0, 1, 1, 0, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        | refine ⟨0, 0, 1, 1, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        | refine ⟨0, 0, 1, 0, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
        | refine ⟨0, 0, 0, 1, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩)
  all_goals first
    | (intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp)
    | (intro row h1 h2 h3 h4 a b hEq; subst hEq
       rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
         first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)

/-- If two distinct columns `c1 ≠ c2` overlap on ONLY ONE row `r0` of `W ∈ ctx.G` (with rank-1
product blocks of weight `1/4`), then `False`! -/
lemma ab4_singleton_W_overlap_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {c1 c2 r0 : Bus} {η1 η2 : ℂ} {uA1 uB1 uA2 uB2 : Qubit → ℂ} {ψ0 : Path → ℂ}
    (hc12 : c1 ≠ c2) (hη1 : ‖η1‖ = 1) (hη2 : ‖η2‖ = 1)
    (huA1 : ∑ c : Qubit, star (uA1 c) * uA1 c = 1) (huB1 : ∑ d : Qubit, star (uB1 d) * uB1 d = 1)
    (huA2 : ∑ c : Qubit, star (uA2 c) * uA2 c = 1) (huB2 : ∑ d : Qubit, star (uB2 d) * uB2 d = 1)
    (hP0 : ∑ x1 : Path, ∑ x2 : Path, star (ψ0 x1) * ctx.ω.matrix x1 x2 * ψ0 x2 = (4 : ℂ)⁻¹)
    (hW1 : ∀ x y c d, W ((c, d), r0) ((x, y), c1) = η1 * uA1 c * uB1 d * star (ψ0 (x, y)))
    (hW2 : ∀ x y c d, W ((c, d), r0) ((x, y), c2) = η2 * uA2 c * uB2 d * star (ψ0 (x, y)))
    (hDisj : ∀ r : Bus, r ≠ r0 → mediatorBlock W r c1 = 0 ∨ mediatorBlock W r c2 = 0) :
    False := by
  have hAnn := (ctx.hAnn W hW (matUnit c1 c2) (data.hB1 c1 c2 hc12)).1
  rw [partialTraceRight_mul_matUnit, Finset.sum_eq_single r0] at hAnn
  · obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero huA1
    obtain ⟨d1', hd1'⟩ := unit_vec_ne_zero huB1
    obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero huA2
    obtain ⟨d2', hd2'⟩ := unit_vec_ne_zero huB2
    have hAt := congrFun (congrFun hAnn (c1', d1')) (c2', d2')
    rw [ab4_rank1_matter_term hP0 hW1 hW2] at hAt
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (4 : ℂ)⁻¹ ≠ 0) (mul_ne_zero (norm_one_ne_zero hη1) (star_ne_zero.mpr (norm_one_ne_zero hη2))))
      hc1') (star_ne_zero.mpr hc2')) hd1') (star_ne_zero.mpr hd2')) (by norm_num : (1 : ℂ) ≠ 0) (by
      simpa [mul_assoc] using hAt)
  · intro r _ hr
    rcases hDisj r hr with h1 | h2
    · rw [h1, Matrix.zero_mul, Matrix.zero_mul]
    · rw [h2, Matrix.conjTranspose_zero, Matrix.mul_zero]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- If two distinct columns `c1 ≠ c2` overlap on ONLY TWO rows `{r1, r2}` of `W ∈ ctx.G` (with
constant rays `(uA1, uB1)` and `(uA2, uB2)` and weights `1/4`), then `η11 * star η21 + η12 * star η22 = 0`. -/
lemma ab4_two_row_W_overlap_phase_orth
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {c1 c2 r1 r2 : Bus} {η11 η12 η21 η22 : ℂ} {uA1 uB1 uA2 uB2 : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hc12 : c1 ≠ c2) (hr12 : r1 ≠ r2)
    (huA1 : ∑ c : Qubit, star (uA1 c) * uA1 c = 1) (huB1 : ∑ d : Qubit, star (uB1 d) * uB1 d = 1)
    (huA2 : ∑ c : Qubit, star (uA2 c) * uA2 c = 1) (huB2 : ∑ d : Qubit, star (uB2 d) * uB2 d = 1)
    (hP1 : ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹)
    (hP2 : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2 = (4 : ℂ)⁻¹)
    (hW11 : ∀ x y c d, W ((c, d), r1) ((x, y), c1) = η11 * uA1 c * uB1 d * star (ψ1 (x, y)))
    (hW12 : ∀ x y c d, W ((c, d), r2) ((x, y), c1) = η12 * uA1 c * uB1 d * star (ψ2 (x, y)))
    (hW21 : ∀ x y c d, W ((c, d), r1) ((x, y), c2) = η21 * uA2 c * uB2 d * star (ψ1 (x, y)))
    (hW22 : ∀ x y c d, W ((c, d), r2) ((x, y), c2) = η22 * uA2 c * uB2 d * star (ψ2 (x, y)))
    (hDisj : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock W r c1 = 0 ∨ mediatorBlock W r c2 = 0) :
    η11 * star η21 + η12 * star η22 = 0 := by
  have hAnn := (ctx.hAnn W hW (matUnit c1 c2) (data.hB1 c1 c2 hc12)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hSub : ∑ r : Bus, mediatorBlock W r c1 * ctx.ω.matrix * (mediatorBlock W r c2)ᴴ =
      mediatorBlock W r1 c1 * ctx.ω.matrix * (mediatorBlock W r1 c2)ᴴ +
      mediatorBlock W r2 c1 * ctx.ω.matrix * (mediatorBlock W r2 c2)ᴴ := by
    have h1 : ∑ r : Bus, mediatorBlock W r c1 * ctx.ω.matrix * (mediatorBlock W r c2)ᴴ =
        ∑ r ∈ ({r1, r2} : Finset Bus), mediatorBlock W r c1 * ctx.ω.matrix * (mediatorBlock W r c2)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rcases hDisj r hr.1 hr.2 with h1 | h2
      · rw [h1, Matrix.zero_mul, Matrix.zero_mul]
      · rw [h2, Matrix.conjTranspose_zero, Matrix.mul_zero]
    rw [h1, Finset.sum_pair hr12]
  rw [hSub] at hAnn
  obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero huA1
  obtain ⟨d1', hd1'⟩ := unit_vec_ne_zero huB1
  obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero huA2
  obtain ⟨d2', hd2'⟩ := unit_vec_ne_zero huB2
  have hAt := congrFun (congrFun hAnn (c1', d1')) (c2', d2')
  rw [Matrix.add_apply, Matrix.zero_apply, ab4_rank1_matter_term hP1 hW11 hW21,
    ab4_rank1_matter_term hP2 hW12 hW22] at hAt
  have hFac : (uA1 c1' * uB1 d1' * star (uA2 c2') * star (uB2 d2') * (4 : ℂ)⁻¹) *
      (η11 * star η21 + η12 * star η22) = 0 := by linear_combination hAt
  exact (mul_eq_zero.mp hFac).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1' hd1')
      (star_ne_zero.mpr hc2')) (star_ne_zero.mpr hd2')) (by norm_num))

omit [Fintype B] [Nonempty B] in
/-- Unpack any `RowRayAB4 W row` at a known column `m` carrying `(vA, vB, ψ)`:
produces the other 3 distinct columns `{cB, cA, cAB}` on `row`, with ALL 4 sharing ket `ψ`,
where EITHER `row` is `A`-split (`cB` has `(vA, vBp)`, `cA, cAB` have `vAp`), OR `row` is
`B`-split (`cA` has `(vAp, vB)`, `cB, cAB` have `(wA, vBp)` and `(wAp, vBp)`). -/
lemma rowRayAB4_unpack_at_col {W : JointMat} {row m : Bus}
    {ηm : ℂ} {vA vB vAp vBp : Qubit → ℂ} {ψ : Path → ℂ}
    (hRow : RowRayAB4 W row) (hηm : ‖ηm‖ = 1)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvAp : ∑ c : Qubit, star (vAp c) * vAp c = 1)
    (hvAorth : ∑ c : Qubit, star (vA c) * vAp c = 0)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBp d = 0)
    (hψ : ∑ p : Path, star (ψ p) * ψ p = 1)
    (hWm : ∀ x y c d, W ((c, d), row) ((x, y), m) = ηm * vA c * vB d * star (ψ (x, y))) :
    ∃ (c1 c2 c3 : Bus) (uA1 uA2 uA3 uB1 uB2 uB3 : Qubit → ℂ) (ζ1 ζ2 ζ3 : ℂ),
      c1 ≠ m ∧ c2 ≠ m ∧ c3 ≠ m ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
      (∀ q : Bus, q ≠ m → q ≠ c1 → q ≠ c2 → q ≠ c3 → mediatorBlock W row q = 0) ∧
      ‖ζ1‖ = 1 ∧ ‖ζ2‖ = 1 ∧ ‖ζ3‖ = 1 ∧
      (∑ c, star (uA1 c) * uA1 c = 1) ∧ (∑ c, star (uA2 c) * uA2 c = 1) ∧ (∑ c, star (uA3 c) * uA3 c = 1) ∧
      (∑ d, star (uB1 d) * uB1 d = 1) ∧ (∑ d, star (uB2 d) * uB2 d = 1) ∧ (∑ d, star (uB3 d) * uB3 d = 1) ∧
      (∀ x y c d, W ((c, d), row) ((x, y), c1) = ζ1 * uA1 c * uB1 d * star (ψ (x, y))) ∧
      (∀ x y c d, W ((c, d), row) ((x, y), c2) = ζ2 * uA2 c * uB2 d * star (ψ (x, y))) ∧
      (∀ x y c d, W ((c, d), row) ((x, y), c3) = ζ3 * uA3 c * uB3 d * star (ψ (x, y))) ∧
      (((vA = uA1 ∧ vBp = uB1 ∧ vAp = uA2 ∧ vAp = uA3 ∧ ∑ d, star (uB2 d) * uB3 d = 0)) ∨
       ((vAp = uA1 ∧ vB = uB1 ∧ vBp = uB2 ∧ vBp = uB3 ∧ ∑ c, star (uA2 c) * uA3 c = 0))) := by
  have hNZm : mediatorBlock W row m ≠ 0 := by
    intro h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero hvA; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
    have hψne : ∃ p, ψ p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), row) ((x, y), m) = 0 at hAt
    rw [hWm] at hAt
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηm) hc) hd) (star_ne_zero.mpr hxy) hAt
  have hMatch : ∀ {uA uB : Qubit → ℂ} {ζ : ℂ} {ψ' : Path → ℂ},
      (∑ c, star (uA c) * uA c = 1) → (∑ d, star (uB d) * uB d = 1) →
      ‖ζ‖ = 1 → (∑ p, star (ψ' p) * ψ' p = 1) →
      (∀ x y c d, ζ * uA c * uB d * star (ψ' (x, y)) = ηm * vA c * vB d * star (ψ (x, y))) →
      ∃ φA φB φψ : ℂ, ‖φA‖ = 1 ∧ ‖φB‖ = 1 ∧ ‖φψ‖ = 1 ∧
        (∀ c, uA c = φA * vA c) ∧ (∀ d, uB d = φB * vB d) ∧ (∀ p, star (ψ' p) = φψ * star (ψ p)) := by
    intro uA uB ζ ψ' huA huB hζ hψ' hEq
    -- Extract unit phases `φA, φB, φψ` relating `uA, uB, ψ'` to `vA, vB, ψ`:
    obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA
    obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
    have hψne : ∃ p, ψ p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ
    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
    have hAt0 := hEq x0 y0 c0 d0
    have hRHS0 : ηm * vA c0 * vB d0 * star (ψ (x0, y0)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηm) hc0) hd0) (star_ne_zero.mpr hxy0)
    have hLHS0 : ζ * uA c0 * uB d0 * star (ψ' (x0, y0)) ≠ 0 := hAt0.symm ▸ hRHS0
    have huA0 : uA c0 ≠ 0 := fun h => hLHS0 (by simp [h])
    have huB0 : uB d0 ≠ 0 := fun h => hLHS0 (by simp [h])
    have hψ'0 : ψ' (x0, y0) ≠ 0 := fun h => hLHS0 (by simp [h])
    have hPropA : ∀ c, uA c = (uA c0 / vA c0) * vA c := fun c => by
      have h1 := hEq x0 y0 c d0
      have hDen : ζ * uB d0 * star (ψ' (x0, y0)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) huB0) (star_ne_zero.mpr hψ'0)
      have hEq1 : (ζ * uB d0 * star (ψ' (x0, y0))) * (uA c * vA c0 - uA c0 * vA c) = 0 := by
        linear_combination vA c0 * h1 - vA c * hAt0
      have hSub := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
      rw [div_mul_eq_mul_div, eq_div_iff hc0]; exact hSub
    have hPropB : ∀ d, uB d = (uB d0 / vB d0) * vB d := fun d => by
      have h1 := hEq x0 y0 c0 d
      have hDen : ζ * uA c0 * star (ψ' (x0, y0)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) huA0) (star_ne_zero.mpr hψ'0)
      have hEq1 : (ζ * uA c0 * star (ψ' (x0, y0))) * (uB d * vB d0 - uB d0 * vB d) = 0 := by
        linear_combination vB d0 * h1 - vB d * hAt0
      have hSub := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
      rw [div_mul_eq_mul_div, eq_div_iff hd0]; exact hSub
    have hPropψ : ∀ p, star (ψ' p) = (star (ψ' (x0, y0)) / star (ψ (x0, y0))) * star (ψ p) := fun ⟨x, y⟩ => by
      have h1 := hEq x y c0 d0
      have hDen : ζ * uA c0 * uB d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) huA0) huB0
      have hEq1 : (ζ * uA c0 * uB d0) * (star (ψ' (x, y)) * star (ψ (x0, y0)) - star (ψ' (x0, y0)) * star (ψ (x, y))) = 0 := by
        linear_combination star (ψ (x0, y0)) * h1 - star (ψ (x, y)) * hAt0
      have hSub := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
      rw [div_mul_eq_mul_div, eq_div_iff (star_ne_zero.mpr hxy0)]; exact hSub
    have hNormA : ‖uA c0 / vA c0‖ = 1 := by
      have h1 : ∑ c, star (uA c) * uA c = (star (uA c0 / vA c0) * (uA c0 / vA c0)) * ∑ c, star (vA c) * vA c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hPropA c, star_mul']; ring
      rw [huA, hvA, mul_one] at h1
      have hRe := congrArg Complex.re h1
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg (uA c0 / vA c0)]
    have hNormB : ‖uB d0 / vB d0‖ = 1 := by
      have h1 : ∑ d, star (uB d) * uB d = (star (uB d0 / vB d0) * (uB d0 / vB d0)) * ∑ d, star (vB d) * vB d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hPropB d, star_mul']; ring
      rw [huB, hvB, mul_one] at h1
      have hRe := congrArg Complex.re h1
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg (uB d0 / vB d0)]
    have hNormψ : ‖star (ψ' (x0, y0)) / star (ψ (x0, y0))‖ = 1 := by
      have h1 : ∑ p, star (ψ' p) * ψ' p =
          (star (star (ψ' (x0, y0)) / star (ψ (x0, y0))) * (star (ψ' (x0, y0)) / star (ψ (x0, y0)))) *
            ∑ p, star (ψ p) * ψ p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          have hP := hPropψ p
          have hPs := congrArg star hP; simp only [star_mul', star_star] at hPs
          rw [hP, hPs]; ring
      rw [hψ', hψ, mul_one] at h1
      have hRe := congrArg Complex.re h1
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg (star (ψ' (x0, y0)) / star (ψ (x0, y0)))]
    exact ⟨uA c0 / vA c0, uB d0 / vB d0, star (ψ' (x0, y0)) / star (ψ (x0, y0)),
      hNormA, hNormB, hNormψ, hPropA, hPropB, hPropψ⟩
  rcases hRow with ⟨col, UA, UB, ζ, ψr, hInj, hUAL, _, hUB, hζ, hψr, hSupp, hW0⟩ |
      ⟨col, UB, UA, ζ, ψr, hInj, hUBL, _, hUA, hζ, hψr, hSupp, hW0⟩
  · -- `A`-split row:
    have hIn : ∃ i0 j0 : Qubit, m = col i0 j0 := by
      by_contra h; push_neg at h; exact hNZm (hSupp m h)
    obtain ⟨i0, j0, hmEq⟩ := hIn
    have hUA_u : ∀ i, ∑ c, star (UA c i) * UA c i = 1 := fun i => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL i) i
    have hUB_u : ∀ i j, ∑ d, star (UB i d j) * UB i d j = 1 := fun i j => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hUB i).1 j) j
    have hUA_orth : ∑ c, star (UA c i0) * UA c (1 - i0) = 0 := by
      have hne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using congrFun (congrFun hUAL i0) (1 - i0)
    have hUB_orth : ∀ i, ∑ d, star (UB i d j0) * UB i d (1 - j0) = 0 := fun i => by
      have hne : j0 ≠ 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using congrFun (congrFun (hUB i).1 j0) (1 - j0)
    obtain ⟨φA, φB, φψ, hφA, hφB, hφψ, hUA0, hUB0, hψEq⟩ :=
      hMatch (hUA_u i0) (hUB_u i0 j0) (hζ i0 j0) hψr (fun x y c d => by rw [← hW0 i0 j0 x y c d, ← hmEq, hWm])
    have hUA1_orth : ∑ c, star (vA c) * UA c (1 - i0) = 0 := by
      have h1 : star φA * ∑ c, star (vA c) * UA c (1 - i0) = 0 := by
        calc _ = ∑ c, star (UA c i0) * UA c (1 - i0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hUA0 c, star_mul']; ring
          _ = 0 := hUA_orth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφA))
    obtain ⟨φAp, hφAp, hUA1⟩ := unit_orth_vec_eq_smul hvA hvAp (hUA_u (1 - i0)) hvAorth hUA1_orth
    have hUB01_orth : ∑ d, star (vB d) * UB i0 d (1 - j0) = 0 := by
      have h1 : star φB * ∑ d, star (vB d) * UB i0 d (1 - j0) = 0 := by
        calc _ = ∑ d, star (UB i0 d j0) * UB i0 d (1 - j0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hUB0 d, star_mul']; ring
          _ = 0 := hUB_orth i0
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφB))
    obtain ⟨φBp, hφBp, hUB01⟩ := unit_orth_vec_eq_smul hvB hvBp (hUB_u i0 (1 - j0)) hvBorth hUB01_orth
    have hi_ne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
    have hj_ne : j0 ≠ 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> decide
    refine ⟨col i0 (1 - j0), col (1 - i0) j0, col (1 - i0) (1 - j0),
      vA, vAp, vAp, vBp, fun d => UB (1 - i0) d j0, fun d => UB (1 - i0) d (1 - j0),
      ζ i0 (1 - j0) * φA * φBp * φψ, ζ (1 - i0) j0 * φAp * φψ, ζ (1 - i0) (1 - j0) * φAp * φψ,
      fun h => hj_ne.symm (hInj _ _ _ _ (h.trans hmEq)).2,
      fun h => hi_ne.symm (hInj _ _ _ _ (h.trans hmEq)).1,
      fun h => hi_ne.symm (hInj _ _ _ _ (h.trans hmEq)).1,
      fun h => hi_ne (hInj _ _ _ _ h).1,
      fun h => hi_ne (hInj _ _ _ _ h).1,
      fun h => hj_ne (hInj _ _ _ _ h).2,
      fun q hq0 hq1 hq2 hq3 => hSupp q fun i j hEq => by
        subst hEq
        have hi : i = i0 ∨ i = 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> rcases qubit_cases i with rfl | rfl <;> simp
        have hj : j = j0 ∨ j = 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact hq0 hmEq.symm
        · exact hq1 rfl
        · exact hq2 rfl
        · exact hq3 rfl,
      by simp [hζ, hφA, hφBp, hφψ], by simp [hζ, hφAp, hφψ], by simp [hζ, hφAp, hφψ],
      hvA, hvAp, hvAp, hvBp, hUB_u (1 - i0) j0, hUB_u (1 - i0) (1 - j0),
      fun x y c d => by rw [hW0 i0 (1 - j0) x y c d, hUA0 c, hUB01 d, hψEq (x, y)]; ring,
      fun x y c d => by rw [hW0 (1 - i0) j0 x y c d, hUA1 c, hψEq (x, y)]; ring,
      fun x y c d => by rw [hW0 (1 - i0) (1 - j0) x y c d, hUA1 c, hψEq (x, y)]; ring,
      Or.inl ⟨rfl, rfl, rfl, rfl, hUB_orth (1 - i0)⟩⟩
  · -- `B`-split row:
    have hIn : ∃ i0 j0 : Qubit, m = col i0 j0 := by
      by_contra h; push_neg at h
      exact hNZm (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSupp m h))
    obtain ⟨i0, j0, hmEq⟩ := hIn
    have hUB_u : ∀ i, ∑ d, star (UB d i) * UB d i = 1 := fun i => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUBL i) i
    have hUA_u : ∀ i j, ∑ c, star (UA i c j) * UA i c j = 1 := fun i j => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hUA i).1 j) j
    have hUB_orth : ∑ d, star (UB d i0) * UB d (1 - i0) = 0 := by
      have hne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using congrFun (congrFun hUBL i0) (1 - i0)
    have hUA_orth : ∀ i, ∑ c, star (UA i c j0) * UA i c (1 - j0) = 0 := fun i => by
      have hne : j0 ≠ 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using congrFun (congrFun (hUA i).1 j0) (1 - j0)
    let ψs : Path → ℂ := fun p => ψr p.swap
    have hψs : ∑ p : Path, star (ψs p) * ψs p = 1 :=
      (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψr p) * ψr p)).trans hψr
    have hW0' : ∀ i j x y c d, W ((c, d), row) ((x, y), col i j) = ζ i j * UA i c j * UB d i * star (ψs (x, y)) := fun i j x y c d => by
      have h := hW0 i j y x d c; change W ((c, d), row) ((x, y), col i j) = _ at h
      rw [h]; dsimp only [ψs, Prod.swap]; ring
    obtain ⟨φA, φB, φψ, hφA, hφB, hφψ, hUA0, hUB0, hψEq⟩ :=
      hMatch (hUA_u i0 j0) (hUB_u i0) (hζ i0 j0) hψs (fun x y c d => by rw [← hW0' i0 j0 x y c d, ← hmEq, hWm])
    have hUB1_orth : ∑ d, star (vB d) * UB d (1 - i0) = 0 := by
      have h1 : star φB * ∑ d, star (vB d) * UB d (1 - i0) = 0 := by
        calc _ = ∑ d, star (UB d i0) * UB d (1 - i0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hUB0 d, star_mul']; ring
          _ = 0 := hUB_orth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφB))
    obtain ⟨φBp, hφBp, hUB1⟩ := unit_orth_vec_eq_smul hvB hvBp (hUB_u (1 - i0)) hvBorth hUB1_orth
    have hUA01_orth : ∑ c, star (vA c) * UA i0 c (1 - j0) = 0 := by
      have h1 : star φA * ∑ c, star (vA c) * UA i0 c (1 - j0) = 0 := by
        calc _ = ∑ c, star (UA i0 c j0) * UA i0 c (1 - j0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hUA0 c, star_mul']; ring
          _ = 0 := hUA_orth i0
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφA))
    obtain ⟨φAp, hφAp, hUA01⟩ := unit_orth_vec_eq_smul hvA hvAp (hUA_u i0 (1 - j0)) hvAorth hUA01_orth
    have hi_ne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
    have hj_ne : j0 ≠ 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> decide
    refine ⟨col i0 (1 - j0), col (1 - i0) j0, col (1 - i0) (1 - j0),
      vAp, fun c => UA (1 - i0) c j0, fun c => UA (1 - i0) c (1 - j0), vB, vBp, vBp,
      ζ i0 (1 - j0) * φAp * φB * φψ, ζ (1 - i0) j0 * φBp * φψ, ζ (1 - i0) (1 - j0) * φBp * φψ,
      fun h => hj_ne.symm (hInj _ _ _ _ (h.trans hmEq)).2,
      fun h => hi_ne.symm (hInj _ _ _ _ (h.trans hmEq)).1,
      fun h => hi_ne.symm (hInj _ _ _ _ (h.trans hmEq)).1,
      fun h => hi_ne (hInj _ _ _ _ h).1,
      fun h => hi_ne (hInj _ _ _ _ h).1,
      fun h => hj_ne (hInj _ _ _ _ h).2,
      fun q hq0 hq1 hq2 hq3 => by
        have h0 := hSupp q fun i j hEq => by
          subst hEq
          have hi : i = i0 ∨ i = 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> rcases qubit_cases i with rfl | rfl <;> simp
          have hj : j = j0 ∨ j = 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact hq0 hmEq.symm
          · exact hq1 rfl
          · exact hq2 rfl
          · exact hq3 rfl
        exact by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero h0,
      by simp [hζ, hφAp, hφB, hφψ], by simp [hζ, hφBp, hφψ], by simp [hζ, hφBp, hφψ],
      hvAp, hUA_u (1 - i0) j0, hUA_u (1 - i0) (1 - j0), hvB, hvBp, hvBp,
      fun x y c d => by rw [hW0' i0 (1 - j0) x y c d, hUA01 c, hUB0 d, hψEq (x, y)]; ring,
      fun x y c d => by rw [hW0' (1 - i0) j0 x y c d, hUB1 d, hψEq (x, y)]; ring,
      fun x y c d => by rw [hW0' (1 - i0) (1 - j0) x y c d, hUB1 d, hψEq (x, y)]; ring,
      Or.inr ⟨rfl, rfl, rfl, rfl, hUA_orth (1 - i0)⟩⟩

/-! ### Helper 2: `hNoOneMono` Kill (`ab4_shared_pair_no_one_mono`) -/

/-- Kills the `(MonoA r01, DisjointPairA r11)` mixed case in `ab4_shared_pair_full_n0_close`
via `fwd_{W'}(m, mA_01) = 0` + `ab4_pairA_mA_omega_zero` (15 lines!). -/
lemma ab4_shared_pair_no_one_mono
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m mA01 r00 r10 r01 r11 k0 k0' : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 φm φp : ℂ} {vB vBA01 : Qubit → ℂ}
    {η00 η10 η01 η11 ηA01 : ℂ} {ψ00 ψ10 ψ01 ψ11 : Path → ℂ}
    (hmA : mA01 ≠ m) (hr00_10 : r00 ≠ r10) (hr01_11 : r01 ≠ r11)
    (hr00_01 : r00 ≠ r01) (hr00_11 : r00 ≠ r11) (hr10_01 : r10 ≠ r01) (hr10_11 : r10 ≠ r11)
    (hk0ne : k0 ≠ k0') (hz00 : ‖z00‖ = 1) (hφm : ‖φm‖ = 1) (hφp : ‖φp‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBA : ∑ d : Qubit, star (vBA01 d) * vBA01 d = 1)
    (hη01 : ‖η01‖ = 1) (hηA01 : ‖ηA01‖ = 1)
    (hψ01 : ∑ p : Path, star (ψ01 p) * ψ01 p = 1)
    (hP01 : ∑ x1 : Path, ∑ x2 : Path, star (ψ01 x1) * ctx.ω.matrix x1 x2 * ψ01 x2 = (4 : ℂ)⁻¹)
    (hRow01 : RowRayAB4 W r01)
    (hColG00 : ∀ a c m', g (c, m') (a, r00) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG10 : ∀ a c m', g (c, m') (a, r10) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hSuppM : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row m = 0)
    (hWm00 : ∀ x y c d, W ((c, d), r00) ((x, y), m) = η00 * (φm * uY t0 c) * vB d * star (ψ00 (x, y)))
    (hWm10 : ∀ x y c d, W ((c, d), r10) ((x, y), m) = η10 * (φm * uY t0 c) * vB d * star (ψ10 (x, y)))
    (hWm01 : ∀ x y c d, W ((c, d), r01) ((x, y), m) = η01 * (φm * uY t0 c) * vB d * star (ψ01 (x, y)))
    (hWm11 : ∀ x y c d, W ((c, d), r11) ((x, y), m) = η11 * (φm * uY t0 c) * vB d * star (ψ11 (x, y)))
    (hWA01 : ∀ x y c d, W ((c, d), r01) ((x, y), mA01) = ηA01 * (φp * uY (1 - t0) c) * vBA01 d * star (ψ01 (x, y)))
    (hWA00 : mediatorBlock W r00 mA01 = 0 ∨ ∃ (ηA : ℂ) (vBA : Qubit → ℂ),
      ∀ x y c d, W ((c, d), r00) ((x, y), mA01) = ηA * (φp * uY (1 - t0) c) * vBA d * star (ψ00 (x, y)))
    (hWA10 : mediatorBlock W r10 mA01 = 0 ∨ ∃ (ηA : ℂ) (vBA : Qubit → ℂ),
      ∀ x y c d, W ((c, d), r10) ((x, y), mA01) = ηA * (φp * uY (1 - t0) c) * vBA d * star (ψ10 (x, y)))
    (hWA11 : mediatorBlock W r11 mA01 = 0 ∨ ∃ (ηA : ℂ) (vBA : Qubit → ℂ),
      ∀ x y c d, W ((c, d), r11) ((x, y), mA01) = ηA * (φp * uY (1 - t0) c) * vBA d * star (ψ11 (x, y)))
    (hM01 : IsMonomialCol g r01) (hNM11 : ¬ IsMonomialCol g r11) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have huY_orth0 : ∑ a : Qubit, star (uY t0 a) * uY (1 - t0) a = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_orth1 : ∑ a : Qubit, star (uY (1 - t0) a) * uY t0 a = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  obtain ⟨l01, U01, hU01L, hU01R, hColG01⟩ := hM01
  obtain ⟨r', k1, k1', s1, w00, w10, w01, w11, hr'11, hk1ne, hw00, hw10, hw01, hw11, _, hColG11, hColG', hRowG1, hRowG1'⟩ :=
    ab4_disj_pairA_norm data hg hNM11 t0
  have huYne0 : ∀ u : Qubit, uY u 0 ≠ 0 := fun u => by fin_cases u <;> simp [uY]
  -- Distinctness: `k0, k0', l01, k1, k1'` and `r' ∉ {r00, r10, r01, r11}`:
  have hU01_nz : ∃ c a, U01 c a ≠ 0 := by
    by_contra h; push_neg at h; have h1 := congrFun (congrFun hU01L 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
  obtain ⟨cU, aU, hcUaU⟩ := hU01_nz
  have hl01_ne_k0 : l01 ≠ k0 := fun h => by
    have h0 := isMonomialCol_row_zero hgUnitR hU01R hColG01 0 0 r00 hr00_01
    have h1 : g (0, k0) (0, r00) ≠ 0 := by
      rw [hColG00 0 0 k0, if_pos rfl]
      exact mul_ne_zero (huYne0 s0) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (huYne0 t0)))
    exact h1 (h ▸ h0)
  have hl01_ne_k1 : l01 ≠ k1 := fun h => by
    have h0 := isMonomialCol_row_zero hgUnitR hU01R hColG01 0 0 r11 hr01_11.symm
    have h1 : g (0, k1) (0, r11) ≠ 0 := by
      rw [hColG11 0 0 k1, if_pos rfl]
      exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
    exact h1 (h ▸ h0)
  have hk0_ne_k1 : k0 ≠ k1 := fun h => by
    have h1 : g (0, k0) (0, r11) ≠ 0 := by
      rw [h, hColG11 0 0 k1, if_pos rfl]
      exact mul_ne_zero (huYne0 s1) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (huYne0 t0)))
    rcases hRowGk0 0 0 r11 h1 with hEq | hEq
    · exact hr00_11 hEq.symm
    · exact hr10_11 hEq.symm
  -- Support of `W' m` is contained in `{k0, l01, k1}`:
  have hSuppW'm : ∀ row : Bus, row ≠ k0 → row ≠ l01 → row ≠ k1 → mediatorBlock W' row m = 0 := by
    intro row hk0 hl01 hk1
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r _
    by_cases h00 : r = r00
    · subst h00
      by_cases hk0' : row = k0'
      · subst hk0'
        have hT : ∀ a', g (c, row) (a', r) * W ((a', d), r) ((x, y), m) =
            (uY s0 c * z10 * η00 * φm * vB d * star (ψ00 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
          rw [hColG00 a' c row, if_neg hk0, if_pos rfl, hWm00]; ring
        simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
      · apply Finset.sum_eq_zero; intro a' _; rw [hColG00 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
    · by_cases h10 : r = r10
      · subst h10
        by_cases hk0' : row = k0'
        · subst hk0'
          have hT : ∀ a', g (c, row) (a', r) * W ((a', d), r) ((x, y), m) =
              (uY (1 - s0) c * z11 * η10 * φm * vB d * star (ψ10 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
            rw [hColG10 a' c row, if_neg hk0, if_pos rfl, hWm10]; ring
          simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
        · apply Finset.sum_eq_zero; intro a' _; rw [hColG10 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
      · by_cases h01 : r = r01
        · subst h01; apply Finset.sum_eq_zero; intro a' _; rw [hColG01 a' c row, if_neg hl01, zero_mul]
        · by_cases h11 : r = r11
          · subst h11
            by_cases hk1' : row = k1'
            · subst hk1'
              have hT : ∀ a', g (c, row) (a', r) * W ((a', d), r) ((x, y), m) =
                  (uY s1 c * w10 * η11 * φm * vB d * star (ψ11 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                rw [hColG11 a' c row, if_neg hk1, if_pos rfl, hWm11]; ring
              simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
            · apply Finset.sum_eq_zero; intro a' _; rw [hColG11 a' c row, if_neg hk1, if_neg hk1', mul_zero, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), r) ((x, y), m) = 0 := congrFun (congrFun (hSuppM r h00 h10 h01 h11) (a', d)) (x, y)
            rw [hz, mul_zero]
  -- `W'_{k0, mA01} = 0` (since `mA01` has `uY (1-t0)` or `0` on `r00, r10`):
  have hK0_mA : mediatorBlock W' k0 mA01 = 0 := by
    obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr00_10.symm hColG00 hColG10 hRowGk0 hRowGk0'
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), mA01) = 0; rw [hK0]
    have hZ00 : ∑ a', star (uY t0 a') * W ((a', d), r00) ((x, y), mA01) = 0 := by
      rcases hWA00 with hZ | ⟨ηA, vBA, hW0⟩
      · apply Finset.sum_eq_zero; intro a' _; rw [show W ((a', d), r00) ((x, y), mA01) = 0 from congrFun (congrFun hZ (a', d)) (x, y), mul_zero]
      · simp_rw [hW0]
        calc _ = (ηA * φp * vBA d * star (ψ00 (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          _ = 0 := by rw [huY_orth0, mul_zero]
    have hZ10 : ∑ a', star (uY t0 a') * W ((a', d), r10) ((x, y), mA01) = 0 := by
      rcases hWA10 with hZ | ⟨ηA, vBA, hW0⟩
      · apply Finset.sum_eq_zero; intro a' _; rw [show W ((a', d), r10) ((x, y), mA01) = 0 from congrFun (congrFun hZ (a', d)) (x, y), mul_zero]
      · simp_rw [hW0]
        calc _ = (ηA * φp * vBA d * star (ψ10 (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          _ = 0 := by rw [huY_orth0, mul_zero]
    rw [hZ00, hZ10]; ring
  -- `W'_{k1, m} * ω * (W'_{k1, mA01})ᴴ = 0` via `ab4_pairA_mA_omega_zero`:
  have hK1_zero : mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 mA01)ᴴ = 0 := by
    have hOm0 := ab4_pairA_mA_omega_zero data hW hAuto hr'11 hk1ne hφp hvBA hηA01 hψ01 hRow01 hWA01
      hColG11 hColG' hRowG1 hRowG1' (by
        rcases hWA11 with hZ | ⟨ηA, vBA, hW0⟩
        · exact Or.inl hZ
        · exact Or.inr ⟨ηA, vBA, ψ11, hW0⟩)
    rw [Matrix.mul_assoc, hOm0, Matrix.mul_zero]
  -- `fwd_{W'}(m, mA01) = 0` reduces to the SINGLE `l01` term!
  have hAnn := (ctx.hAnn W' hW'mem (matUnit m mA01) (data.hB1 m mA01 hmA.symm)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hSingle : mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mA01)ᴴ = 0 := by
    have hSub : ∑ row : Bus, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row mA01)ᴴ =
        ∑ row ∈ ({k0, l01, k1} : Finset Bus), mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row mA01)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
      rw [hSuppW'm row hNot.1 hNot.2.1 hNot.2.2, Matrix.zero_mul, Matrix.zero_mul]
    rw [hSub, Finset.sum_insert (by simp [hl01_ne_k0.symm, hk0_ne_k1]),
      Finset.sum_insert (by simp [hl01_ne_k1]), Finset.sum_singleton,
      hK0_mA, Matrix.conjTranspose_zero, Matrix.mul_zero, hK1_zero, zero_add, add_zero] at hAnn
    exact hAnn
  -- Contract `hSingle` with `vB, vBA01` → `(1/4) (η01 * star ηA01) |U01 vA⟩⟨U01 vAp| = 0`, contradicting `outer_unit_frob_one`!
  have hvA : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = 1 := by
    have h1 : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = (φm * star φm) * ∑ c, star (uY t0 c) * uY t0 c := by
      simp only [Fin.sum_univ_two, star_mul']; ring
    have hu : ∑ c, star (uY t0 c) * uY t0 c = 1 := by simpa using uY_orth t0 t0
    rw [h1, norm_one_mul_star hφm, hu, mul_one]
  have hvAp : ∑ c, star (φp * uY (1 - t0) c) * (φp * uY (1 - t0) c) = 1 := by
    have h1 : ∑ c, star (φp * uY (1 - t0) c) * (φp * uY (1 - t0) c) = (φp * star φp) * ∑ c, star (uY (1 - t0) c) * uY (1 - t0) c := by
      simp only [Fin.sum_univ_two, star_mul']; ring
    have hu : ∑ c, star (uY (1 - t0) c) * uY (1 - t0) c = 1 := by simpa using uY_orth (1 - t0) (1 - t0)
    rw [h1, norm_one_mul_star hφp, hu, mul_one]
  have hX0 : (η01 * star ηA01) • Matrix.vecMulVec (U01.mulVec fun c => φm * uY t0 c)
      (star (U01.mulVec fun c => φp * uY (1 - t0) c)) = 0 := by
    ext a1 a2
    have hCon : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
        (mediatorBlock W' l01 m * ctx.ω.matrix * (mediatorBlock W' l01 mA01)ᴴ) (a1, d1) (a2, d2) * vBA01 d2 = 0 := by
      rw [hSingle]; simp
    have hMono := ab4_disj_mono_fwd_term hgUnitR hU01R hColG01 hvB hvBA hP01 hWm01 hWA01 a1 a2
    rw [hMono] at hCon
    have hMul : (4 : ℂ)⁻¹ * (((η01 * star ηA01) • Matrix.vecMulVec (U01.mulVec fun c => φm * uY t0 c)
        (star (U01.mulVec fun c => φp * uY (1 - t0) c))) a1 a2) = 0 := by
      simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon
    exact (mul_eq_zero.mp hMul).resolve_left (by norm_num)
  exact outer_unit_smul_ne_zero (by simp [hη01, hηA01]) (unit_mulVec_unit hU01L hvA) (unit_mulVec_unit hU01L hvAp) hX0

/-! ### Helper 3: Close Shared Pair Once `vA = φm • uY t0` and `n0` Exists on `r1` -/

/-- Given `ColRayAB4 W m`, shared `PairA` `{r1, r2} → {k0, k0'}` (normalized `t = t0`),
`vA = φm • uY t0`, `vAp = φp • uY (1 - t0)`, and a column `n0 ≠ m` carrying `(uY t0, vBp)` on `r1`
(plus the same existence on any row `r_i ∈ R` that `n0` misses), closes
`ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m`! -/
lemma ab4_shared_close_of_aligned_and_n0
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m : Bus} {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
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
    {a1 b1 a2 b2 a3 b3 a4 b4 : Qubit} {k0 k0' : Bus} {s0 t0 : Qubit} {z00 z10 z01 z11 φm φp : ℂ}
    (hne12 : (a1, b1) ≠ (a2, b2))
    (hne31 : (a3, b3) ≠ (a1, b1)) (hne32 : (a3, b3) ≠ (a2, b2))
    (hne41 : (a4, b4) ≠ (a1, b1)) (hne42 : (a4, b4) ≠ (a2, b2)) (hne34 : (a3, b3) ≠ (a4, b4))
    (hCov : ∀ a b : Qubit, (a, b) = (a1, b1) ∨ (a, b) = (a2, b2) ∨ (a, b) = (a3, b3) ∨ (a, b) = (a4, b4))
    (hk0ne : k0 ≠ k0')
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hZorth : z00 * star z01 + z10 * star z11 = 0)
    (hφm : ‖φm‖ = 1) (hφp : ‖φp‖ = 1)
    (hvA_eq : ∀ c, vA c = φm * uY t0 c) (hvAp_eq : ∀ c, vAperp c = φp * uY (1 - t0) c)
    (hColG1 : ∀ a c m', g (c, m') (a, r a1 b1) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r a2 b2) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r a1 b1 ∨ i' = r a2 b2)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r a1 b1 ∨ i' = r a2 b2)
    (hExN1 : ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
      ∀ x y c d, W ((c, d), r a1 b1) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a1 b1 (x, y)))
    (hExN2 : ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
      ∀ x y c d, W ((c, d), r a2 b2) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a2 b2 (x, y))) :
    ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m := by
  have hUnitW := ctx.hG_unit W hW
  have huY_self : ∀ u : Qubit, ∑ c : Qubit, star (uY u c) * uY u c = 1 := fun u => by simpa using uY_orth u u
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have huY_orth0 : ∑ c, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_orth1 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  let r1 := r a1 b1; let r2 := r a2 b2; let r3 := r a3 b3; let r4 := r a4 b4
  have hr12 : r1 ≠ r2 := fun h => hne12 (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr13 : r1 ≠ r3 := fun h => hne31.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr14 : r1 ≠ r4 := fun h => hne41.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr23 : r2 ≠ r3 := fun h => hne32.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr24 : r2 ≠ r4 := fun h => hne42.symm (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hr34 : r3 ≠ r4 := fun h => hne34 (Prod.ext (hrInj _ _ _ _ h).1 (hrInj _ _ _ _ h).2)
  have hSupp4 : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row m = 0 := fun row h1 h2 h3 h4 =>
    hSupp row fun a b hEq => by
      subst hEq
      rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)
  -- Helper: on any row `r a b`, a column `n ≠ m` hitting `r a b` with `(uY t0, vBp)` is UNIQUE among all columns of `r a b`
  -- with `(uY t0, vBp)`, and has constant rays `(uY t0, vBp)` across ALL rows `r a' b'` that it hits!
  have hN_const : ∀ (n : Bus) (a0 b0 : Qubit) (ζ0 : ℂ), n ≠ m → ‖ζ0‖ = 1 →
      (∀ x y c d, W ((c, d), r a0 b0) ((x, y), n) = ζ0 * uY t0 c * vBperp d * star (ψ a0 b0 (x, y))) →
      ∀ a b : Qubit, mediatorBlock W (r a b) n = 0 ∨
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ x y c d, W ((c, d), r a b) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a b (x, y)) := by
    intro n a0 b0 ζ0 hnm hζ0 hWn0
    have hNZ0 : mediatorBlock W (r a0 b0) n ≠ 0 := by
      intro h0; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a0 b0 a0 b0; simp [h] at this
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun h0 (0, d0)) (x0, y0); change W ((0, d0), r a0 b0) ((x0, y0), n) = 0 at hAt
      rw [hWn0] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ0) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
    obtain ⟨vAn, vBn, hvAn, hvBn, hConst⟩ := ab4_row_col_const_ray hAuto (hRow a0 b0) hNZ0
    obtain ⟨η0', ψ0', hη0', hψ0', hW0'⟩ := hConst (r a0 b0) (hRow a0 b0) hNZ0
    -- Match `(vAn, vBn)` with `(uY t0, vBperp)`:
    obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
    have hψne : ∃ p, ψ a0 b0 p ≠ 0 := by by_contra h; push_neg at h; have := hψ a0 b0 a0 b0; simp [h] at this
    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
    have hEq0 : ∀ x y c d, η0' * vAn c * vBn d * star (ψ0' (x, y)) = ζ0 * uY t0 c * vBperp d * star (ψ a0 b0 (x, y)) :=
      fun x y c d => (hW0' x y c d).symm.trans (hWn0 x y c d)
    have hAt0 := hEq0 x0 y0 0 d0
    have hRne : ζ0 * uY t0 0 * vBperp d0 * star (ψ a0 b0 (x0, y0)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ0) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0)
    have hLne : η0' * vAn 0 * vBn d0 * star (ψ0' (x0, y0)) ≠ 0 := hAt0.symm ▸ hRne
    have hvAn0 : vAn 0 ≠ 0 := fun h => hLne (by simp [h])
    have hvBn0 : vBn d0 ≠ 0 := fun h => hLne (by simp [h])
    have hψ'0 : ψ0' (x0, y0) ≠ 0 := fun h => hLne (by simp [h])
    have hPropA : ∀ c, vAn c = (vAn 0 / uY t0 0) * uY t0 c := fun c => by
      have h1 := hEq0 x0 y0 c d0
      have hDen : η0' * vBn d0 * star (ψ0' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη0') hvBn0) (star_ne_zero.mpr hψ'0)
      have hEq1 : (η0' * vBn d0 * star (ψ0' (x0, y0))) * (vAn c * uY t0 0 - vAn 0 * uY t0 c) = 0 := by
        linear_combination uY t0 0 * h1 - uY t0 c * hAt0
      rw [div_mul_eq_mul_div, eq_div_iff (uY_ne_zero t0 0)]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
    have hPropB : ∀ d, vBn d = (vBn d0 / vBperp d0) * vBperp d := fun d => by
      have h1 := hEq0 x0 y0 0 d
      have hDen : η0' * vAn 0 * star (ψ0' (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη0') hvAn0) (star_ne_zero.mpr hψ'0)
      have hEq1 : (η0' * vAn 0 * star (ψ0' (x0, y0))) * (vBn d * vBperp d0 - vBn d0 * vBperp d) = 0 := by
        linear_combination vBperp d0 * h1 - vBperp d * hAt0
      rw [div_mul_eq_mul_div, eq_div_iff hd0]; exact sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_left hDen)
    have hNormA : ‖vAn 0 / uY t0 0‖ = 1 := by
      have h1 : ∑ c, star (vAn c) * vAn c = (star (vAn 0 / uY t0 0) * (vAn 0 / uY t0 0)) * ∑ c, star (uY t0 c) * uY t0 c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hPropA c, star_mul']; ring
      rw [hvAn, huY_self t0, mul_one] at h1
      have hRe := congrArg Complex.re h1; rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg (vAn 0 / uY t0 0)]
    have hNormB : ‖vBn d0 / vBperp d0‖ = 1 := by
      have h1 : ∑ d, star (vBn d) * vBn d = (star (vBn d0 / vBperp d0) * (vBn d0 / vBperp d0)) * ∑ d, star (vBperp d) * vBperp d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hPropB d, star_mul']; ring
      rw [hvBn, hvBp, mul_one] at h1
      have hRe := congrArg Complex.re h1; rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg (vBn d0 / vBperp d0)]
    intro a b
    by_cases hZ : mediatorBlock W (r a b) n = 0
    · exact Or.inl hZ
    · right
      obtain ⟨ηab, ψab, hηab, hψab, hWab⟩ := hConst (r a b) (hRow a b) hZ
      -- Align `ψab` with `ψ a b` via `rowRayAB4_ket_eq_of_col`:
      obtain ⟨F, hF⟩ := rowRayAB4_ket_eq_of_col (hRow a b) hvA hvB (hη a b) (by simpa using hψ a b a b) (hWm a b)
      have hEqab : ∀ x y c d, ηab * ((vAn 0 / uY t0 0) * uY t0 c) * ((vBn d0 / vBperp d0) * vBperp d) * star (ψab (x, y)) =
          F n (c, d) * star (ψ a b (x, y)) := fun x y c d => by rw [← hPropA c, ← hPropB d, ← hWab, hF]
      have hψab_ne : ∃ p, ψab p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψab
      obtain ⟨⟨x1, y1⟩, hxy1⟩ := hψab_ne
      have hψm_ne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
      obtain ⟨⟨x2, y2⟩, hxy2⟩ := hψm_ne
      have hAt1 := hEqab x1 y1 0 d0
      have hL1 : ηab * ((vAn 0 / uY t0 0) * uY t0 0) * ((vBn d0 / vBperp d0) * vBperp d0) * star (ψab (x1, y1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηab)
          (mul_ne_zero (norm_one_ne_zero hNormA) (uY_ne_zero t0 0)))
          (mul_ne_zero (norm_one_ne_zero hNormB) hd0)) (star_ne_zero.mpr hxy1)
      have hFne : F n (0, d0) ≠ 0 := fun h => hL1 (by rw [hAt1, h, zero_mul])
      have hψ1_ne : ψ a b (x1, y1) ≠ 0 := fun h => hL1 (by rw [hAt1, h, star_zero, mul_zero])
      have hPropψ : ∀ p, star (ψab p) = (star (ψab (x1, y1)) / star (ψ a b (x1, y1))) * star (ψ a b p) := fun ⟨x, y⟩ => by
        have h1 := hEqab x y 0 d0
        have hDen : ηab * ((vAn 0 / uY t0 0) * uY t0 0) * ((vBn d0 / vBperp d0) * vBperp d0) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηab) (mul_ne_zero (norm_one_ne_zero hNormA) (uY_ne_zero t0 0)))
            (mul_ne_zero (norm_one_ne_zero hNormB) hd0)
        have hSub : (ηab * ((vAn 0 / uY t0 0) * uY t0 0) * ((vBn d0 / vBperp d0) * vBperp d0)) *
            (star (ψab (x, y)) * star (ψ a b (x1, y1)) - star (ψab (x1, y1)) * star (ψ a b (x, y))) = 0 := by
          linear_combination star (ψ a b (x1, y1)) * h1 - star (ψ a b (x, y)) * hAt1
        rw [div_mul_eq_mul_div, eq_div_iff (star_ne_zero.mpr hψ1_ne)]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hDen)
      have hNormψ : ‖star (ψab (x1, y1)) / star (ψ a b (x1, y1))‖ = 1 := by
        have h1 : ∑ p, star (ψab p) * ψab p =
            (star (star (ψab (x1, y1)) / star (ψ a b (x1, y1))) * (star (ψab (x1, y1)) / star (ψ a b (x1, y1)))) *
              ∑ p, star (ψ a b p) * ψ a b p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
            have hP := hPropψ p; have hPs := congrArg star hP; simp only [star_mul', star_star] at hPs
            rw [hP, hPs]; ring
        have hψab1 : ∑ p, star (ψ a b p) * ψ a b p = 1 := by simpa using hψ a b a b
        rw [hψab, hψab1, mul_one] at h1
        have hRe := congrArg Complex.re h1; rw [star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
        nlinarith [norm_nonneg (star (ψab (x1, y1)) / star (ψ a b (x1, y1)))]
      refine ⟨ηab * (vAn 0 / uY t0 0) * (vBn d0 / vBperp d0) * (star (ψab (x1, y1)) / star (ψ a b (x1, y1))),
        by simp only [norm_mul, hηab, hNormA, hNormB, hNormψ, mul_one], fun x y c d => by
          rw [hWab, hPropA c, hPropB d, hPropψ (x, y)]; ring⟩
  -- Helper: on any row `r a b`, TWO columns with `(uY t0, vBp)` MUST be equal (by unitarity `W * Wᴴ = 1` or `RowRayAB4`)!
  have hN_uniq : ∀ (a b : Qubit) (n1 n2 : Bus) (ζ1 ζ2 : ℂ), ‖ζ1‖ = 1 → ‖ζ2‖ = 1 →
      (∀ x y c d, W ((c, d), r a b) ((x, y), n1) = ζ1 * uY t0 c * vBperp d * star (ψ a b (x, y))) →
      (∀ x y c d, W ((c, d), r a b) ((x, y), n2) = ζ2 * uY t0 c * vBperp d * star (ψ a b (x, y))) →
      n1 = n2 := by
    intro a b n1 n2 ζ1 ζ2 hζ1 hζ2 hW1 hW2
    by_contra hne
    -- Compute `∑ c d x y, W_{r a b, n1}((c,d),(x,y)) * star(W_{r a b, n2})`: wait, use `⟨uY t0, vBp | W_{r} W_{r}ᴴ | uY t0, vBp⟩ = 1`!
    have hU := congrFun (congrFun hUnitW.2 ((0, 0), r a b)) ((0, 0), r a b)
    -- Simpler: use `∑ q, |⟨uY t0, vBp | W_{r a b, q} | ψ a b⟩|² ≤ ∑ q, ∑ p, |⟨uY t0, vBp | W_{r a b, q} | p⟩|² = 1`!
    have hNormSum : ∑ q : Bus, ∑ p : Path,
        ‖∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q)‖ ^ 2 = 1 := by
      have h1 : ∑ q : Bus, ∑ p : Path,
          star (∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q)) *
            (∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q)) = 1 := by
        calc _ = ∑ p : Path, ∑ q : Bus, ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
              (uY t0 c1 * vBperp d1 * star (uY t0 c2) * star (vBperp d2)) *
                (W ((c2, d2), r a b) (p, q) * star (W ((c1, d1), r a b) (p, q))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
              (uY t0 c1 * vBperp d1 * star (uY t0 c2) * star (vBperp d2)) *
                (W * Wᴴ) ((c2, d2), r a b) ((c1, d1), r a b) := by
              have hRW : ∀ c1 d1 c2 d2 : Qubit,
                  (uY t0 c1 * vBperp d1 * star (uY t0 c2) * star (vBperp d2)) *
                    (W * Wᴴ) ((c2, d2), r a b) ((c1, d1), r a b) =
                  ∑ p : Path, ∑ q : Bus,
                    (uY t0 c1 * vBperp d1 * star (uY t0 c2) * star (vBperp d2)) *
                      (W ((c2, d2), r a b) (p, q) * star (W ((c1, d1), r a b) (p, q))) := fun c1 d1 c2 d2 => by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
                    rw [Matrix.conjTranspose_apply]
              simp_rw [hRW]
              simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
          _ = ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
              (uY t0 c1 * vBperp d1 * star (uY t0 c2) * star (vBperp d2)) *
                (if c2 = c1 ∧ d2 = d1 then 1 else 0) := by
              refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun d1 _ =>
                Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun d2 _ => ?_
              rw [hUnitW.2, Matrix.one_apply]
              simp only [Prod.mk.injEq, and_true]
          _ = (∑ c : Qubit, star (uY t0 c) * uY t0 c) * (∑ d : Qubit, star (vBperp d) * vBperp d) := by
              simp only [Fin.sum_univ_two, ite_true, ite_false, one_ne_zero, zero_ne_one, and_self,
                and_false, false_and, mul_one, mul_zero, add_zero, zero_add]; ring
          _ = 1 := by rw [huY_self t0, hvBp, mul_one]
      have hRe := congrArg Complex.re h1
      rw [Complex.one_re] at hRe
      simpa only [Complex.re_sum, star_mul_self_eq_norm_sq, Complex.ofReal_re] using hRe
    have hVal : ∀ (q : Bus) (ζ : ℂ), ‖ζ‖ = 1 →
        (∀ x y c d, W ((c, d), r a b) ((x, y), q) = ζ * uY t0 c * vBperp d * star (ψ a b (x, y))) →
        ∑ p : Path, ‖∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q)‖ ^ 2 = 1 := by
      intro q ζ hζ hWq
      have hTerm : ∀ p : Path, ∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q) =
          ζ * star (ψ a b p) := fun ⟨x, y⟩ => by
        simp_rw [hWq]
        calc _ = (∑ c, star (uY t0 c) * uY t0 c) * (∑ d, star (vBperp d) * vBperp d) * (ζ * star (ψ a b (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [huY_self t0, hvBp]; ring
      simp_rw [hTerm, norm_mul, hζ, one_mul, norm_star]
      have h1 := congrArg Complex.re (by simpa using hψ a b a b : ∑ p : Path, star (ψ a b p) * ψ a b p = 1)
      simpa only [Complex.re_sum, star_mul_self_eq_norm_sq, Complex.ofReal_re, Complex.one_re] using h1
    have hGe : (∑ q ∈ ({n1, n2} : Finset Bus), ∑ p : Path,
        ‖∑ c : Qubit, ∑ d : Qubit, star (uY t0 c) * star (vBperp d) * W ((c, d), r a b) (p, q)‖ ^ 2) ≤ 1 := by
      rw [← hNormSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun q _ _ => Finset.sum_nonneg fun p _ => sq_nonneg _)
    rw [Finset.sum_pair hne, hVal n1 ζ1 hζ1 hW1, hVal n2 ζ2 hζ2 hW2] at hGe
    linarith
  -- Helper: if `n0` hits `r a' b'` (with `a' = a`) carrying `(uY t0, vBp)` and misses `r a b`, then `r a b` has a `(uY t0, vBp)` column!
  have hExN_of_n0_miss : ∀ (n0 : Bus) (a b a' b' : Qubit) (ζ' : ℂ), n0 ≠ m → ‖ζ'‖ = 1 → a' = a →
      mediatorBlock W (r a b) n0 = 0 →
      (∀ x y c d, W ((c, d), r a' b') ((x, y), n0) = ζ' * uY t0 c * vBperp d * star (ψ a' b' (x, y))) →
      ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
        ∀ x y c d, W ((c, d), r a b) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a b (x, y)) := by
    intro n0 a b a' b' ζ' hn0m hζ' haEq hMiss hWn0'
    subst haEq
    have hWm_ab : ∀ x y c d, W ((c, d), r a' b) ((x, y), m) = (η a' b * φm) * uY t0 c * vB d * star (ψ a' b (x, y)) :=
      fun x y c d => by rw [hWm a' b, hvA_eq c]; ring
    obtain ⟨c1, c2, c3, uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
      hSuppR, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
      rowRayAB4_unpack_at_col (hRow a' b) (by simp [hη, hφm]) (huY_self t0) (huY_self (1 - t0)) huY_orth0
        hvB hvBp hvBorth (by simpa using hψ a' b a' b) hWm_ab
    rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
    · exact ⟨c1, ζ1', hc1m, hζ1', hW1⟩
    · -- `B`-split on `r a' b`: `mB a'` hits BOTH `r a' b'` and `r a' b`! Since `n0` misses `r a' b`, `mB a' ≠ n0`,
      -- so on `r a' b'`, `mB a'` and `n0` are distinct `vBp`-columns → `vAB a' ⊥ uY t0` → on `r a' b`, the OTHER `vBp`-col has `uY t0`!
      have hB_ne_n0 : mB a' ≠ n0 := fun hEq => by
        obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a'); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
        have hψne : ∃ p, ψ a' b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b a' b; simp [h] at this
        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
        have hAt := congrFun (congrFun (hEq ▸ hMiss) (c0, d0)) (x0, y0); change W ((c0, d0), r a' b) ((x0, y0), mB a') = 0 at hAt
        rw [hWB a' b] at hAt
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a' b)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
      -- Compute `⟨uY t0 | vAB a'⟩ = 0` from `W * Wᴴ = 1`? Even simpler: on `r a' b'`, `m` (`uY t0, vB`), `n0` (`uY t0, vBp`), `mB a'` (`vAB a', vBp`)
      -- are pairwise distinct columns with `vBp`, so `⟨uY t0, vBp | vAB a', vBp⟩ = 0` by `rowRayAB4_unpack_at_col` on `r a' b'`!
      have hvAB_orth_t0 : ∑ c, star (uY t0 c) * vAB a' c = 0 := by
        have hWm' : ∀ x y c d, W ((c, d), r a' b') ((x, y), m) = (η a' b' * φm) * uY t0 c * vB d * star (ψ a' b' (x, y)) :=
          fun x y c d => by rw [hWm a' b', hvA_eq c]; ring
        obtain ⟨d1, d2, d3, wA1, wA2, wA3, wB1, wB2, wB3, ξ1, ξ2, ξ3, hd1m, hd2m, hd3m, _, _, _,
          hSuppR', hξ1, hξ2, hξ3, hwA1, hwA2, hwA3, hwB1, hwB2, hwB3, hW'1, hW'2, hW'3, hSp'⟩ :=
          rowRayAB4_unpack_at_col (hRow a' b') (by simp [hη, hφm]) (huY_self t0) (huY_self (1 - t0)) huY_orth0
            hvB hvBp hvBorth (by simpa using hψ a' b' a' b') hWm'
        have hNZ_n0 : mediatorBlock W (r a' b') n0 ≠ 0 := by
          intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a' b' p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b' a' b'; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a' b') ((x0, y0), n0) = 0 at hAt
          rw [hWn0'] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ') (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        have hNZ_B : mediatorBlock W (r a' b') (mB a') ≠ 0 := by
          intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a'); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a' b' p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b' a' b'; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a' b') ((x0, y0), mB a') = 0 at hAt
          rw [hWB a' b'] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a' b')) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
        have hIn' : ∀ q : Bus, q ≠ m → mediatorBlock W (r a' b') q ≠ 0 → q = d1 ∨ q = d2 ∨ q = d3 := fun q hqm hnz => by
          by_contra h; push_neg at h; exact hnz (hSuppR' q hqm h.1 h.2.1 h.2.2)
        have hMatchO : ∀ {uA uB uA' uB' : Qubit → ℂ} {ζ1 ζ2 : ℂ}, ‖ζ1‖ = 1 → ‖ζ2‖ = 1 →
            (∑ c, star (uA c) * uA c = 1) → (∑ d, star (uB d) * uB d = 1) →
            (∀ x y c d, ζ1 * uA c * uB d * star (ψ a' b' (x, y)) = ζ2 * uA' c * uB' d * star (ψ a' b' (x, y))) →
            (∀ v : Qubit → ℂ, (∑ c, star (v c) * uA' c = 0) → ∑ c, star (v c) * uA c = 0) ∧
            (∀ w : Qubit → ℂ, (∑ d, star (w d) * uB' d = 0) → ∑ d, star (w d) * uB d = 0) := by
          intro uA uB uA' uB' ζ1 ζ2 hζ1 _ huA huB hEq
          obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB
          have hψne : ∃ p, ψ a' b' p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b' a' b'; simp [h] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          refine ⟨fun v hv => ?_, fun w hw => ?_⟩
          · have hS : ∑ c, star (v c) * (ζ1 * uA c * uB d0 * star (ψ a' b' (x0, y0))) =
                ∑ c, star (v c) * (ζ2 * uA' c * uB' d0 * star (ψ a' b' (x0, y0))) := Finset.sum_congr rfl fun c _ => by rw [hEq x0 y0 c d0]
            have hL : ∑ c, star (v c) * (ζ1 * uA c * uB d0 * star (ψ a' b' (x0, y0))) = (ζ1 * uB d0 * star (ψ a' b' (x0, y0))) * ∑ c, star (v c) * uA c := by
              simp only [Fin.sum_univ_two]; ring
            have hR : ∑ c, star (v c) * (ζ2 * uA' c * uB' d0 * star (ψ a' b' (x0, y0))) = 0 := by
              calc _ = (ζ2 * uB' d0 * star (ψ a' b' (x0, y0))) * ∑ c, star (v c) * uA' c := by simp only [Fin.sum_univ_two]; ring
                _ = 0 := by rw [hv, mul_zero]
            rw [hL, hR] at hS; exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1) hd0) (star_ne_zero.mpr hxy0))
          · have hS : ∑ d, star (w d) * (ζ1 * uA c0 * uB d * star (ψ a' b' (x0, y0))) =
                ∑ d, star (w d) * (ζ2 * uA' c0 * uB' d * star (ψ a' b' (x0, y0))) := Finset.sum_congr rfl fun d _ => by rw [hEq x0 y0 c0 d]
            have hL : ∑ d, star (w d) * (ζ1 * uA c0 * uB d * star (ψ a' b' (x0, y0))) = (ζ1 * uA c0 * star (ψ a' b' (x0, y0))) * ∑ d, star (w d) * uB d := by
              simp only [Fin.sum_univ_two]; ring
            have hR : ∑ d, star (w d) * (ζ2 * uA' c0 * uB' d * star (ψ a' b' (x0, y0))) = 0 := by
              calc _ = (ζ2 * uA' c0 * star (ψ a' b' (x0, y0))) * ∑ d, star (w d) * uB' d := by simp only [Fin.sum_univ_two]; ring
                _ = 0 := by rw [hw, mul_zero]
            rw [hL, hR] at hS; exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1) hc0) (star_ne_zero.mpr hxy0))
        rcases hSp' with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, hw23⟩
        · rcases hIn' n0 hn0m hNZ_n0 with rfl | rfl | rfl
          · rcases hIn' (mB a') (hmBne a') hNZ_B with hEq | rfl | rfl
            · exact (hB_ne_n0 hEq).elim
            · exact (hMatchO (hηB a' b') hξ2 (hvAB a') hvBp (fun x y c d => (hWB a' b' x y c d).symm.trans (hW'2 x y c d))).1 (uY t0) huY_orth0
            · exact (hMatchO (hηB a' b') hξ3 (hvAB a') hvBp (fun x y c d => (hWB a' b' x y c d).symm.trans (hW'3 x y c d))).1 (uY t0) huY_orth0
          · exfalso; have h0 := (hMatchO hζ' hξ2 (huY_self t0) hvBp (fun x y c d => (hWn0' x y c d).symm.trans (hW'2 x y c d))).1 (uY t0) huY_orth0
            rw [huY_self t0] at h0; exact one_ne_zero h0
          · exfalso; have h0 := (hMatchO hζ' hξ3 (huY_self t0) hvBp (fun x y c d => (hWn0' x y c d).symm.trans (hW'3 x y c d))).1 (uY t0) huY_orth0
            rw [huY_self t0] at h0; exact one_ne_zero h0
        · have hne1 : ∀ (q : Bus) (uA : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (uA c) * uA c = 1) →
              (∀ x y c d, W ((c, d), r a' b') ((x, y), q) = ζ * uA c * vBperp d * star (ψ a' b' (x, y))) → q ≠ d1 := by
            intro q uA ζ hζ huA hWq hEq; subst hEq
            have h0 := (hMatchO hζ hξ1 huA hvBp (fun x y c d => (hWq x y c d).symm.trans (hW'1 x y c d))).2 vBperp (by
              have hs := congrArg star hvBorth; simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs)
            rw [hvBp] at h0; exact one_ne_zero h0
          rcases hIn' n0 hn0m hNZ_n0 with hEq | rfl | rfl
          · exact (hne1 n0 (uY t0) ζ' hζ' (huY_self t0) hWn0' hEq).elim
          · rcases hIn' (mB a') (hmBne a') hNZ_B with hEq | hEq | rfl
            · exact (hne1 (mB a') (vAB a') (ηB a' b') (hηB a' b') (hvAB a') (hWB a' b') hEq).elim
            · exact (hB_ne_n0 hEq).elim
            · have h1 := (hMatchO hξ2 hζ' hwA2 hvBp (fun x y c d => (hW'2 x y c d).symm.trans (hWn0' x y c d))).1 (uY (1 - t0)) huY_orth1
              obtain ⟨φ2, hφ2, hu2⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) hwA2 huY_orth1 h1
              have hu3 : ∑ c, star (uY t0 c) * wA3 c = 0 := by
                have h2 : star φ2 * ∑ c, star (uY t0 c) * wA3 c = 0 := by
                  calc _ = ∑ c, star (wA2 c) * wA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu2 c, star_mul']; ring
                    _ = 0 := hw23
                exact (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ2))
              exact (hMatchO (hηB a' b') hξ3 (hvAB a') hvBp (fun x y c d => (hWB a' b' x y c d).symm.trans (hW'3 x y c d))).1 (uY t0) hu3
          · rcases hIn' (mB a') (hmBne a') hNZ_B with hEq | rfl | hEq
            · exact (hne1 (mB a') (vAB a') (ηB a' b') (hηB a' b') (hvAB a') (hWB a' b') hEq).elim
            · have h1 := (hMatchO hξ3 hζ' hwA3 hvBp (fun x y c d => (hW'3 x y c d).symm.trans (hWn0' x y c d))).1 (uY (1 - t0)) huY_orth1
              obtain ⟨φ3, hφ3, hu3⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) hwA3 huY_orth1 h1
              have hu2 : ∑ c, star (uY t0 c) * wA2 c = 0 := by
                have h2 : star φ3 * ∑ c, star (uY t0 c) * wA2 c = 0 := by
                  have hs := congrArg star hw23; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  calc _ = ∑ c, star (wA3 c) * wA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu3 c, star_mul']; ring
                    _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
                exact (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ3))
              exact (hMatchO (hηB a' b') hξ2 (hvAB a') hvBp (fun x y c d => (hWB a' b' x y c d).symm.trans (hW'2 x y c d))).1 (uY t0) hu2
            · exact (hB_ne_n0 hEq).elim
      -- Now `vAB a' ⊥ uY t0` → `mB a' ∈ {c2, c3}` has `uA ⊥ uY t0`, so the OTHER of `{c2, c3}` has `uA ∥ uY t0`!
      have hNZ_B : mediatorBlock W (r a' b) (mB a') ≠ 0 := by
        intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a'); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
        have hψne : ∃ p, ψ a' b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b a' b; simp [h] at this
        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
        have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a' b) ((x0, y0), mB a') = 0 at hAt
        rw [hWB a' b] at hAt
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a' b)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
      have hIn : mB a' = c1 ∨ mB a' = c2 ∨ mB a' = c3 := by
        by_contra h; push_neg at h; exact hNZ_B (hSuppR (mB a') (hmBne a') h.1 h.2.1 h.2.2)
      obtain ⟨φB', hφB', hvAB_eq⟩ := unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) (hvAB a') huY_orth0 hvAB_orth_t0
      have hMatch2 : ∀ (uA : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (uA c) * uA c = 1) →
          (∀ x y c d, ζ * uA c * vBperp d * star (ψ a' b (x, y)) = (ηB a' b * φB') * uY (1 - t0) c * vBperp d * star (ψ a' b (x, y))) →
          ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, uA c = φ * uY (1 - t0) c := by
        intro uA ζ hζ huA hEq
        obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
        have hψne : ∃ p, ψ a' b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b a' b; simp [h] at this
        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
        have hDen : ζ * vBperp d0 * star (ψ a' b (x0, y0)) ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) hd0) (star_ne_zero.mpr hxy0)
        have hS : ∑ c, star (uY t0 c) * (ζ * uA c * vBperp d0 * star (ψ a' b (x0, y0))) =
            ∑ c, star (uY t0 c) * ((ηB a' b * φB') * uY (1 - t0) c * vBperp d0 * star (ψ a' b (x0, y0))) :=
          Finset.sum_congr rfl fun c _ => by rw [hEq x0 y0 c d0]
        have hL : ∑ c, star (uY t0 c) * (ζ * uA c * vBperp d0 * star (ψ a' b (x0, y0))) = (ζ * vBperp d0 * star (ψ a' b (x0, y0))) * ∑ c, star (uY t0 c) * uA c := by
          simp only [Fin.sum_univ_two]; ring
        have hR : ∑ c, star (uY t0 c) * ((ηB a' b * φB') * uY (1 - t0) c * vBperp d0 * star (ψ a' b (x0, y0))) = 0 := by
          calc _ = ((ηB a' b * φB') * vBperp d0 * star (ψ a' b (x0, y0))) * ∑ c, star (uY t0 c) * uY (1 - t0) c := by
                simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY_orth0, mul_zero]
        rw [hL, hR] at hS
        exact unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) huA huY_orth0 ((mul_eq_zero.mp hS).resolve_left hDen)
      rcases hIn with hEq1 | hEq2 | hEq3
      · exfalso
        obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a')
        have hψne : ∃ p, ψ a' b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a' b a' b; simp [h] at this
        obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
        have hS : ∑ d, star (vBperp d) * W ((c0, d), r a' b) ((x0, y0), mB a') =
            ∑ d, star (vBperp d) * W ((c0, d), r a' b) ((x0, y0), c1) := Finset.sum_congr rfl fun d _ => by rw [hEq1]
        have hL : ∑ d, star (vBperp d) * W ((c0, d), r a' b) ((x0, y0), mB a') = ηB a' b * vAB a' c0 * star (ψ a' b (x0, y0)) := by
          simp_rw [hWB a' b]
          calc _ = (∑ d, star (vBperp d) * vBperp d) * (ηB a' b * vAB a' c0 * star (ψ a' b (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
            _ = _ := by rw [hvBp, one_mul]
        have hR : ∑ d, star (vBperp d) * W ((c0, d), r a' b) ((x0, y0), c1) = 0 := by
          have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          simp_rw [hW1]
          calc _ = (ζ1' * uY (1 - t0) c0 * star (ψ a' b (x0, y0))) * ∑ d, star (vBperp d) * vB d := by simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [show ∑ d, star (vBperp d) * vB d = 0 from by rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _, mul_zero]
        rw [hL, hR] at hS; exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a' b)) hc0) (star_ne_zero.mpr hxy0) hS
      · obtain ⟨φ2, hφ2, hu2⟩ := hMatch2 uA2 ζ2' hζ2' huA2 (fun x y c d => by rw [← hW2, ← hEq2, hWB a' b, hvAB_eq c]; ring)
        have hu3_orth : ∑ c, star (uY (1 - t0) c) * uA3 c = 0 := by
          have h1 : star φ2 * ∑ c, star (uY (1 - t0) c) * uA3 c = 0 := by
            calc _ = ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu2 c, star_mul']; ring
              _ = 0 := h23orth
          exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ2))
        obtain ⟨φ3, hφ3, hu3⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA3 huY_orth1 hu3_orth
        exact ⟨c3, ζ3' * φ3, hc3m, by simp [hζ3', hφ3], fun x y c d => by rw [hW3, hu3 c]; ring⟩
      · obtain ⟨φ3, hφ3, hu3⟩ := hMatch2 uA3 ζ3' hζ3' huA3 (fun x y c d => by rw [← hW3, ← hEq3, hWB a' b, hvAB_eq c]; ring)
        have hu2_orth : ∑ c, star (uY (1 - t0) c) * uA2 c = 0 := by
          have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          have h1 : star φ3 * ∑ c, star (uY (1 - t0) c) * uA2 c = 0 := by
            calc _ = ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu3 c, star_mul']; ring
              _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
          exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ3))
        obtain ⟨φ2, hφ2, hu2⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA2 huY_orth1 hu2_orth
        exact ⟨c2, ζ2' * φ2, hc2m, by simp [hζ2', hφ2], fun x y c d => by rw [hW2, hu2 c]; ring⟩
  -- Pick `n0` on `r1 = r a1 b1`:
  obtain ⟨n0, ζ1, hn0m, hζ1, hWn0_1⟩ := hExN1
  -- Check which of `r2, r3, r4` are hit by `n0`:
  rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a2 b2 with hN0_2z | ⟨ζ2, hζ2, hWn0_2⟩
  · -- `n0` misses `r2`: check `r3` and `r4`!
    rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a3 b3 with hN0_3z | ⟨ζ3, hζ3, hWn0_3⟩
    · rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a4 b4 with hN0_4z | ⟨ζ4, hζ4, hWn0_4⟩
      · -- `n0` misses `r2, r3, r4`: singleton overlap with `m` on `r1` → `False`!
        exfalso; exact ab4_singleton_W_overlap_false data hW hn0m.symm (hη a1 b1) hζ1 hvA hvB (huY_self t0) hvBp
          (hP a1 b1) (hWm a1 b1) hWn0_1 (fun row hne => by
            by_cases h2 : row = r2; · exact Or.inr (h2 ▸ hN0_2z)
            by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN0_3z)
            by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN0_4z)
            exact Or.inl (hSupp4 row hne h2 h3 h4))
      · -- `n0` hits `{r1, r4}`, misses `{r2, r3}`: pick `n1` on `r2`, must hit `{r2, r3}` → `ab4_shared_pair_split_n0_n1_false`!
        exfalso
        obtain ⟨n1, ζ1_2, hn1m, hζ1_2, hWn1_2⟩ := hExN2
        have hn01 : n0 ≠ n1 := fun h => by
          subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a2 b2 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a2 b2 a2 b2; simp [h'] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hN0_2z (0, d0)) (x0, y0); change W ((0, d0), r a2 b2) ((x0, y0), n0) = 0 at hAt
          rw [hWn1_2] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1_2) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        have hN1_1z : mediatorBlock W r1 n1 = 0 := by
          rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a1 b1 with hZ | ⟨ζ', hζ', hW'⟩
          · exact hZ
          · exact (hn01 (hN_uniq a1 b1 n0 n1 ζ1 ζ' hζ1 hζ' hWn0_1 hW')).elim
        have hN1_4z : mediatorBlock W r4 n1 = 0 := by
          rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a4 b4 with hZ | ⟨ζ', hζ', hW'⟩
          · exact hZ
          · exact (hn01 (hN_uniq a4 b4 n0 n1 ζ4 ζ' hζ4 hζ' hWn0_4 hW')).elim
        rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a3 b3 with hN1_3z | ⟨ζ1_3, hζ1_3, hWn1_3⟩
        · exact ab4_singleton_W_overlap_false data hW hn1m.symm (hη a2 b2) hζ1_2 hvA hvB (huY_self t0) hvBp
            (hP a2 b2) (hWm a2 b2) hWn1_2 (fun row hne => by
              by_cases h1 : row = r1; · exact Or.inr (h1 ▸ hN1_1z)
              by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN1_3z)
              by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN1_4z)
              exact Or.inl (hSupp4 row h1 hne h3 h4))
        · have hSign0 := ab4_two_row_W_overlap_phase_orth data hW hn0m.symm hr14 hvA hvB (huY_self t0) hvBp
            (hP a1 b1) (hP a4 b4) (hWm a1 b1) (hWm a4 b4) hWn0_1 hWn0_4 (fun row h1 h4 => by
              by_cases h2 : row = r2; · exact Or.inr (h2 ▸ hN0_2z)
              by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN0_3z)
              exact Or.inl (hSupp4 row h1 h2 h3 h4))
          have hSign1 := ab4_two_row_W_overlap_phase_orth data hW hn1m.symm hr23 hvA hvB (huY_self t0) hvBp
            (hP a2 b2) (hP a3 b3) (hWm a2 b2) (hWm a3 b3) hWn1_2 hWn1_3 (fun row h2 h3 => by
              by_cases h1 : row = r1; · exact Or.inr (h1 ▸ hN1_1z)
              by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN1_4z)
              exact Or.inl (hSupp4 row h1 h2 h3 h4))
          exact ab4_shared_pair_split_n0_n1_false data hW hg hAuto hn0m.symm hn1m.symm hn01
            hr12 hr14 hr13 hr24 hr23 hr34.symm hk0ne hz00 hz01 hφm (by norm_num : ‖(1 : ℂ)‖ = 1) (by norm_num : ‖(1 : ℂ)‖ = 1)
            hvB hvBp hvBorth (hη a1 b1) (hη a2 b2) (hη a4 b4) (hη a3 b3) hζ1 hζ4 hζ1_2 hζ1_3 hSign0 hSign1
            (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ a2 b2 a2 b2) (by simpa using hψ a4 b4 a4 b4) (by simpa using hψ a3 b3 a3 b3)
            (by simpa [pair_ne_not_and hne12] using hψ a1 b1 a2 b2)
            (by simpa [pair_ne_not_and hne41.symm] using hψ a1 b1 a4 b4)
            (by simpa [pair_ne_not_and hne31.symm] using hψ a1 b1 a3 b3)
            (by simpa [pair_ne_not_and hne42.symm] using hψ a2 b2 a4 b4)
            (by simpa [pair_ne_not_and hne32.symm] using hψ a2 b2 a3 b3)
            (by simpa [pair_ne_not_and hne34.symm] using hψ a4 b4 a3 b3)
            (hP a1 b1) (hP a2 b2) (hP a4 b4) (hP a3 b3) hColG1 hColG2 hRowGk0 hRowGk0'
            (hRow a1 b1) (hRow a2 b2) (hRow a4 b4) (hRow a3 b3)
            (fun row h1 h2 h4 h3 => hSupp4 row h1 h2 h3 h4)
            (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
            (fun x y c d => by rw [hWm a4 b4, hvA_eq c]) (fun x y c d => by rw [hWm a3 b3, hvA_eq c])
            (fun x y c d => by rw [hWn0_1, one_mul]) (fun x y c d => by rw [hWn0_4, one_mul]) hN0_2z hN0_3z
            (fun x y c d => by rw [hWn1_2, one_mul]) (fun x y c d => by rw [hWn1_3, one_mul]) hN1_1z hN1_4z
    · -- `n0` hits `{r1, r3}`, misses `r2`: check `r4`!
      rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a4 b4 with hN0_4z | ⟨ζ4, hζ4, hWn0_4⟩
      · -- `n0` hits `{r1, r3}`, misses `{r2, r4}`: symmetric to above!
        exfalso
        obtain ⟨n1, ζ1_2, hn1m, hζ1_2, hWn1_2⟩ := hExN2
        have hn01 : n0 ≠ n1 := fun h => by
          subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a2 b2 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a2 b2 a2 b2; simp [h'] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hN0_2z (0, d0)) (x0, y0); change W ((0, d0), r a2 b2) ((x0, y0), n0) = 0 at hAt
          rw [hWn1_2] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1_2) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        have hN1_1z : mediatorBlock W r1 n1 = 0 := by
          rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a1 b1 with hZ | ⟨ζ', hζ', hW'⟩
          · exact hZ
          · exact (hn01 (hN_uniq a1 b1 n0 n1 ζ1 ζ' hζ1 hζ' hWn0_1 hW')).elim
        have hN1_3z : mediatorBlock W r3 n1 = 0 := by
          rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a3 b3 with hZ | ⟨ζ', hζ', hW'⟩
          · exact hZ
          · exact (hn01 (hN_uniq a3 b3 n0 n1 ζ3 ζ' hζ3 hζ' hWn0_3 hW')).elim
        rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a4 b4 with hN1_4z | ⟨ζ1_4, hζ1_4, hWn1_4⟩
        · exact ab4_singleton_W_overlap_false data hW hn1m.symm (hη a2 b2) hζ1_2 hvA hvB (huY_self t0) hvBp
            (hP a2 b2) (hWm a2 b2) hWn1_2 (fun row hne => by
              by_cases h1 : row = r1; · exact Or.inr (h1 ▸ hN1_1z)
              by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN1_3z)
              by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN1_4z)
              exact Or.inl (hSupp4 row h1 hne h3 h4))
        · have hSign0 := ab4_two_row_W_overlap_phase_orth data hW hn0m.symm hr13 hvA hvB (huY_self t0) hvBp
            (hP a1 b1) (hP a3 b3) (hWm a1 b1) (hWm a3 b3) hWn0_1 hWn0_3 (fun row h1 h3 => by
              by_cases h2 : row = r2; · exact Or.inr (h2 ▸ hN0_2z)
              by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN0_4z)
              exact Or.inl (hSupp4 row h1 h2 h3 h4))
          have hSign1 := ab4_two_row_W_overlap_phase_orth data hW hn1m.symm hr24 hvA hvB (huY_self t0) hvBp
            (hP a2 b2) (hP a4 b4) (hWm a2 b2) (hWm a4 b4) hWn1_2 hWn1_4 (fun row h2 h4 => by
              by_cases h1 : row = r1; · exact Or.inr (h1 ▸ hN1_1z)
              by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN1_3z)
              exact Or.inl (hSupp4 row h1 h2 h3 h4))
          exact ab4_shared_pair_split_n0_n1_false data hW hg hAuto hn0m.symm hn1m.symm hn01
            hr12 hr13 hr14 hr23 hr24 hr34 hk0ne hz00 hz01 hφm (by norm_num : ‖(1 : ℂ)‖ = 1) (by norm_num : ‖(1 : ℂ)‖ = 1)
            hvB hvBp hvBorth (hη a1 b1) (hη a2 b2) (hη a3 b3) (hη a4 b4) hζ1 hζ3 hζ1_2 hζ1_4 hSign0 hSign1
            (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ a2 b2 a2 b2) (by simpa using hψ a3 b3 a3 b3) (by simpa using hψ a4 b4 a4 b4)
            (by simpa [pair_ne_not_and hne12] using hψ a1 b1 a2 b2)
            (by simpa [pair_ne_not_and hne31.symm] using hψ a1 b1 a3 b3)
            (by simpa [pair_ne_not_and hne41.symm] using hψ a1 b1 a4 b4)
            (by simpa [pair_ne_not_and hne32.symm] using hψ a2 b2 a3 b3)
            (by simpa [pair_ne_not_and hne42.symm] using hψ a2 b2 a4 b4)
            (by simpa [pair_ne_not_and hne34] using hψ a3 b3 a4 b4)
            (hP a1 b1) (hP a2 b2) (hP a3 b3) (hP a4 b4) hColG1 hColG2 hRowGk0 hRowGk0'
            (hRow a1 b1) (hRow a2 b2) (hRow a3 b3) (hRow a4 b4) hSupp4
            (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
            (fun x y c d => by rw [hWm a3 b3, hvA_eq c]) (fun x y c d => by rw [hWm a4 b4, hvA_eq c])
            (fun x y c d => by rw [hWn0_1, one_mul]) (fun x y c d => by rw [hWn0_3, one_mul]) hN0_2z hN0_4z
            (fun x y c d => by rw [hWn1_2, one_mul]) (fun x y c d => by rw [hWn1_4, one_mul]) hN1_1z hN1_3z
      · -- `n0` hits `{r1, r3, r4}`, misses `r2`: `n1` on `r2` is a singleton overlap with `m` → `False`!
        exfalso
        obtain ⟨n1, ζ1_2, hn1m, hζ1_2, hWn1_2⟩ := hExN2
        have hn01 : n0 ≠ n1 := fun h => by
          subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a2 b2 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a2 b2 a2 b2; simp [h'] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hN0_2z (0, d0)) (x0, y0); change W ((0, d0), r a2 b2) ((x0, y0), n0) = 0 at hAt
          rw [hWn1_2] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1_2) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        exact ab4_singleton_W_overlap_false data hW hn1m.symm (hη a2 b2) hζ1_2 hvA hvB (huY_self t0) hvBp
          (hP a2 b2) (hWm a2 b2) hWn1_2 (fun row hne => by
            by_cases h1 : row = r1
            · right; rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a1 b1 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h1 ▸ hZ
              · exact (hn01 (hN_uniq a1 b1 n0 n1 ζ1 ζ' hζ1 hζ' hWn0_1 hW')).elim
            by_cases h3 : row = r3
            · right; rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a3 b3 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h3 ▸ hZ
              · exact (hn01 (hN_uniq a3 b3 n0 n1 ζ3 ζ' hζ3 hζ' hWn0_3 hW')).elim
            by_cases h4 : row = r4
            · right; rcases hN_const n1 a2 b2 ζ1_2 hn1m hζ1_2 hWn1_2 a4 b4 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h4 ▸ hZ
              · exact (hn01 (hN_uniq a4 b4 n0 n1 ζ4 ζ' hζ4 hζ' hWn0_4 hW')).elim
            exact Or.inl (hSupp4 row h1 hne h3 h4))
  · -- `n0` hits `{r1, r2}`: check `r3` and `r4`!
    rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a3 b3 with hN0_3z | ⟨ζ3, hζ3, hWn0_3⟩
    · rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a4 b4 with hN0_4z | ⟨ζ4, hζ4, hWn0_4⟩
      · -- `n0` hits ONLY `{r1, r2}`: `ab4_shared_pair_diagA_orth` gives `⟨uY t0 | vA⟩ = 0`, contradicting `vA = φm • uY t0`!
        exfalso
        have hOrth := ab4_shared_pair_diagA_orth data hW hg hn0m.symm hr12 hk0ne hz00 hz10
          hColG1 hColG2 hRowGk0 hRowGk0' hvB hvBp (hη a1 b1) hζ1 (hP a1 b1) (hWm a1 b1) (hWm a2 b2)
          hWn0_1 hWn0_2 (fun row h1 h2 => by
            by_cases h3 : row = r3; · exact Or.inr (h3 ▸ hN0_3z)
            by_cases h4 : row = r4; · exact Or.inr (h4 ▸ hN0_4z)
            exact Or.inl (hSupp4 row h1 h2 h3 h4))
        have hEq : ∑ c : Qubit, star (uY t0 c) * vA c = φm := by
          calc _ = φm * ∑ c, star (uY t0 c) * uY t0 c := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvA_eq c]; ring
            _ = φm := by rw [huY_self t0, mul_one]
        rw [hEq] at hOrth; exact norm_one_ne_zero hφm hOrth
      · -- `n0` hits `{r1, r2, r4}`, misses `r3`: `n1` on `r3` is a singleton overlap with `m` → `False`!
        exfalso
        have hEx3 : ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
            ∀ x y c d, W ((c, d), r a3 b3) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a3 b3 (x, y)) := by
          by_cases ha31 : a1 = a3
          · exact hExN_of_n0_miss n0 a3 b3 a1 b1 ζ1 hn0m hζ1 ha31 hN0_3z hWn0_1
          · by_cases ha32 : a2 = a3
            · exact hExN_of_n0_miss n0 a3 b3 a2 b2 ζ2 hn0m hζ2 ha32 hN0_3z hWn0_2
            · have ha43 : a4 = a3 := by
                by_contra h
                rcases hCov a3 (1 - b3) with h0 | h0 | h0 | h0 <;>
                  (obtain ⟨ha, hb⟩ := Prod.mk.inj h0
                   first
                     | exact ha31 ha.symm | exact ha32 ha.symm | exact h ha.symm
                     | (rcases qubit_cases b3 with rfl | rfl <;> simp at hb))
              exact hExN_of_n0_miss n0 a3 b3 a4 b4 ζ4 hn0m hζ4 ha43 hN0_3z hWn0_4
        obtain ⟨n1, ζ1_3, hn1m, hζ1_3, hWn1_3⟩ := hEx3
        have hn01 : n0 ≠ n1 := fun h => by
          subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a3 b3 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a3 b3 a3 b3; simp [h'] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hN0_3z (0, d0)) (x0, y0); change W ((0, d0), r a3 b3) ((x0, y0), n0) = 0 at hAt
          rw [hWn1_3] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1_3) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        exact ab4_singleton_W_overlap_false data hW hn1m.symm (hη a3 b3) hζ1_3 hvA hvB (huY_self t0) hvBp
          (hP a3 b3) (hWm a3 b3) hWn1_3 (fun row hne => by
            by_cases h1 : row = r1
            · right; rcases hN_const n1 a3 b3 ζ1_3 hn1m hζ1_3 hWn1_3 a1 b1 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h1 ▸ hZ
              · exact (hn01 (hN_uniq a1 b1 n0 n1 ζ1 ζ' hζ1 hζ' hWn0_1 hW')).elim
            by_cases h2 : row = r2
            · right; rcases hN_const n1 a3 b3 ζ1_3 hn1m hζ1_3 hWn1_3 a2 b2 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h2 ▸ hZ
              · exact (hn01 (hN_uniq a2 b2 n0 n1 ζ2 ζ' hζ2 hζ' hWn0_2 hW')).elim
            by_cases h4 : row = r4
            · right; rcases hN_const n1 a3 b3 ζ1_3 hn1m hζ1_3 hWn1_3 a4 b4 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h4 ▸ hZ
              · exact (hn01 (hN_uniq a4 b4 n0 n1 ζ4 ζ' hζ4 hζ' hWn0_4 hW')).elim
            exact Or.inl (hSupp4 row h1 h2 hne h4))
    · rcases hN_const n0 a1 b1 ζ1 hn0m hζ1 hWn0_1 a4 b4 with hN0_4z | ⟨ζ4, hζ4, hWn0_4⟩
      · -- `n0` hits `{r1, r2, r3}`, misses `r4`: `n1` on `r4` is a singleton overlap with `m` → `False`!
        exfalso
        have hEx4 : ∃ (n : Bus) (ζ : ℂ), n ≠ m ∧ ‖ζ‖ = 1 ∧
            ∀ x y c d, W ((c, d), r a4 b4) ((x, y), n) = ζ * uY t0 c * vBperp d * star (ψ a4 b4 (x, y)) := by
          by_cases ha41 : a1 = a4
          · exact hExN_of_n0_miss n0 a4 b4 a1 b1 ζ1 hn0m hζ1 ha41 hN0_4z hWn0_1
          · by_cases ha42 : a2 = a4
            · exact hExN_of_n0_miss n0 a4 b4 a2 b2 ζ2 hn0m hζ2 ha42 hN0_4z hWn0_2
            · have ha34 : a3 = a4 := by
                by_contra h
                rcases hCov a4 (1 - b4) with h0 | h0 | h0 | h0 <;>
                  (obtain ⟨ha, hb⟩ := Prod.mk.inj h0
                   first
                     | exact ha41 ha.symm | exact ha42 ha.symm | exact h ha.symm
                     | (rcases qubit_cases b4 with rfl | rfl <;> simp at hb))
              exact hExN_of_n0_miss n0 a4 b4 a3 b3 ζ3 hn0m hζ3 ha34 hN0_4z hWn0_3
        obtain ⟨n1, ζ1_4, hn1m, hζ1_4, hWn1_4⟩ := hEx4
        have hn01 : n0 ≠ n1 := fun h => by
          subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
          have hψne : ∃ p, ψ a4 b4 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a4 b4 a4 b4; simp [h'] at this
          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
          have hAt := congrFun (congrFun hN0_4z (0, d0)) (x0, y0); change W ((0, d0), r a4 b4) ((x0, y0), n0) = 0 at hAt
          rw [hWn1_4] at hAt
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1_4) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
        exact ab4_singleton_W_overlap_false data hW hn1m.symm (hη a4 b4) hζ1_4 hvA hvB (huY_self t0) hvBp
          (hP a4 b4) (hWm a4 b4) hWn1_4 (fun row hne => by
            by_cases h1 : row = r1
            · right; rcases hN_const n1 a4 b4 ζ1_4 hn1m hζ1_4 hWn1_4 a1 b1 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h1 ▸ hZ
              · exact (hn01 (hN_uniq a1 b1 n0 n1 ζ1 ζ' hζ1 hζ' hWn0_1 hW')).elim
            by_cases h2 : row = r2
            · right; rcases hN_const n1 a4 b4 ζ1_4 hn1m hζ1_4 hWn1_4 a2 b2 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h2 ▸ hZ
              · exact (hn01 (hN_uniq a2 b2 n0 n1 ζ2 ζ' hζ2 hζ' hWn0_2 hW')).elim
            by_cases h3 : row = r3
            · right; rcases hN_const n1 a4 b4 ζ1_4 hn1m hζ1_4 hWn1_4 a3 b3 with hZ | ⟨ζ', hζ', hW'⟩
              · exact h3 ▸ hZ
              · exact (hn01 (hN_uniq a3 b3 n0 n1 ζ3 ζ' hζ3 hζ' hWn0_3 hW')).elim
            exact Or.inl (hSupp4 row h1 h2 h3 hne))
      · -- **`n0` HITS ALL 4 ROWS `{r1, r2, r3, r4}`!** Invoke `ab4_shared_pair_full_n0_close`!
        let rr : Qubit → Qubit → Bus := fun a b => if a = 0 then (if b = 0 then r1 else r3) else (if b = 0 then r2 else r4)
        let ηM : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then η a1 b1 else η a3 b3) else (if b = 0 then η a2 b2 else η a4 b4)
        let ηN : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then ζ1 else ζ3) else (if b = 0 then ζ2 else ζ4)
        let ψM : Qubit → Qubit → Path → ℂ := fun a b => if a = 0 then (if b = 0 then ψ a1 b1 else ψ a3 b3) else (if b = 0 then ψ a2 b2 else ψ a4 b4)
        have hrrInj : ∀ i1 j1 i2 j2 : Qubit, rr i1 j1 = rr i2 j2 → i1 = i2 ∧ j1 = j2 := by
          intro i1 j1 i2 j2 h
          rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases j1 with rfl | rfl <;>
            rcases qubit_cases i2 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl <;>
            simp only [rr, ite_true, ite_false, one_ne_zero] at h <;>
            first | exact ⟨rfl, rfl⟩ | exact (hr12 h).elim | exact (hr12.symm h).elim |
              exact (hr13 h).elim | exact (hr13.symm h).elim | exact (hr14 h).elim | exact (hr14.symm h).elim |
              exact (hr23 h).elim | exact (hr23.symm h).elim | exact (hr24 h).elim | exact (hr24.symm h).elim |
              exact (hr34 h).elim | exact (hr34.symm h).elim
        have hηN_norm : ∀ i j : Qubit, ‖ηN i j‖ = 1 := fun i j => by
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [ηN, ite_true, ite_false, one_ne_zero]
          · exact hζ1
          · exact hζ3
          · exact hζ2
          · exact hζ4
        have hWn0_all : ∀ i j x y c d, W ((c, d), rr i j) ((x, y), n0) = ηN i j * uY t0 c * vBperp d * star (ψM i j (x, y)) := fun i j x y c d => by
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [rr, ηN, ψM, ite_true, ite_false, one_ne_zero]
          · exact hWn0_1 x y c d
          · exact hWn0_3 x y c d
          · exact hWn0_2 x y c d
          · exact hWn0_4 x y c d
        have hSuppN : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row n0 = 0 := by
          have hSN := ab4_col_supp_eq_four_of_full hUnitW.1 hrrInj (fun _ _ => huY_self t0) (fun _ _ => hvBp)
            hηN_norm
            (fun i j => by
              rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
                simp only [ψM, ite_true, ite_false, one_ne_zero]
              · simpa using hψ a1 b1 a1 b1
              · simpa using hψ a3 b3 a3 b3
              · simpa using hψ a2 b2 a2 b2
              · simpa using hψ a4 b4 a4 b4)
            hWn0_all
          intro row h1 h2 h3 h4
          exact hSN row fun i j => by
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
              simp only [rr, ite_true, ite_false, one_ne_zero]
            · exact h1
            · exact h3
            · exact h2
            · exact h4
        -- Helper: extract `mA` alignment on any `r a b` for `ab4_shared_pair_no_one_mono`:
        have hmA_on : ∀ (b0 a b : Qubit), mediatorBlock W (r a b) (mA b0) = 0 ∨
            ∃ (ηA' : ℂ) (vBA' : Qubit → ℂ),
              ∀ x y c d, W ((c, d), r a b) ((x, y), mA b0) = ηA' * (φp * uY (1 - t0) c) * vBA' d * star (ψ a b (x, y)) := by
          intro b0 a b
          by_cases hb : b = b0
          · subst hb; exact Or.inr ⟨ηA a b, vBA b, fun x y c d => by rw [hWA a b, hvAp_eq c]⟩
          · rcases hmAsplit with ⟨hmAeq, _⟩ | hDisjA
            · have hEq : mA b0 = mA b := by rcases qubit_cases b with rfl | rfl <;> rcases qubit_cases b0 with rfl | rfl <;>
                first | rfl | exact hmAeq | exact hmAeq.symm
              rw [hEq]; exact Or.inr ⟨ηA a b, vBA b, fun x y c d => by rw [hWA a b, hvAp_eq c]⟩
            · have hb' : b = 1 - b0 := qubit_eq_one_sub_of_ne hb
              rw [hb']; exact Or.inl (hDisjA a b0)
        refine ab4_shared_pair_full_n0_close (η := ηM) (ηN := ηN) (ψ := ψM)
          data hW hg hn0m.symm hrrInj hk0ne hz00 hz01 hφm (by norm_num : ‖(1 : ℂ)‖ = 1)
          hvB hvBp hvBorth
          (fun i j => by rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [ηM, ite_true, ite_false, one_ne_zero] <;> exact hη _ _)
          hηN_norm
          (fun i1 j1 i2 j2 => by
            rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases j1 with rfl | rfl <;>
              rcases qubit_cases i2 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl <;>
              simp only [ψM, ite_true, ite_false, one_ne_zero, zero_ne_one, and_self, and_false, false_and] <;>
              rw [hψ]
            all_goals first
              | exact if_pos ⟨rfl, rfl⟩
              | exact if_neg (pair_ne_not_and hne12) | exact if_neg (pair_ne_not_and hne12.symm)
              | exact if_neg (pair_ne_not_and hne31) | exact if_neg (pair_ne_not_and hne31.symm)
              | exact if_neg (pair_ne_not_and hne32) | exact if_neg (pair_ne_not_and hne32.symm)
              | exact if_neg (pair_ne_not_and hne41) | exact if_neg (pair_ne_not_and hne41.symm)
              | exact if_neg (pair_ne_not_and hne42) | exact if_neg (pair_ne_not_and hne42.symm)
              | exact if_neg (pair_ne_not_and hne34) | exact if_neg (pair_ne_not_and hne34.symm))
          (fun i j => by rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [ψM, ite_true, ite_false, one_ne_zero] <;> exact hP _ _)
          hColG1 hColG2 hRowGk0 hRowGk0'
          (fun i j => by rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [ite_true, ite_false, one_ne_zero] <;> exact hRow _ _)
          hSupp4 hSuppN
          (fun i j x y c d => by rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
            simp only [ηM, ψM, ite_true, ite_false, one_ne_zero] <;> rw [hWm, hvA_eq c])
          (fun i j x y c d => by rw [one_mul]; exact hWn0_all i j x y c d)
          ?_ ?_
        · -- `hBothMono : IsMonomialCol g r3 → IsMonomialCol g r4 → ColHalfMergeA (localLiftA g * W) m`!
          intro hM3 hM4
          obtain ⟨l3, U3, hU3L, hU3R, hColG3⟩ := hM3
          obtain ⟨l4, U4, hU4L, hU4R, hColG4⟩ := hM4
          obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
          have hU3_nz : ∃ c a, U3 c a ≠ 0 := by
            by_contra h; push_neg at h; have h1 := congrFun (congrFun hU3L 0) 0
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
          have hU4_nz : ∃ c a, U4 c a ≠ 0 := by
            by_contra h; push_neg at h; have h1 := congrFun (congrFun hU4L 0) 0
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
          obtain ⟨c3, a3', hc3a3⟩ := hU3_nz; obtain ⟨c4, a4', hc4a4⟩ := hU4_nz
          have hl34 : l3 ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 a4' c4 r4 hr34.symm
            have h1 := hColG4 a4' c4 l4
            rw [if_pos rfl, ← h, h0] at h1
            exact hc4a4 h1.symm
          have hk0_l3 : k0 ≠ l3 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r1 hr13
            have h1 : g (0, k0) (0, r1) ≠ 0 := by
              rw [hColG1 0 0 k0, if_pos rfl]
              exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero t0 0)))
            exact h1 (h.symm ▸ h0)
          have hk0_l4 : k0 ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU4R hColG4 0 0 r1 hr14
            have h1 : g (0, k0) (0, r1) ≠ 0 := by
              rw [hColG1 0 0 k0, if_pos rfl]
              exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero t0 0)))
            exact h1 (h.symm ▸ h0)
          have hk0'_l3 : k0' ≠ l3 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU3R hColG3 0 0 r1 hr13
            have h1 : g (0, k0') (0, r1) ≠ 0 := by
              rw [hColG1 0 0 k0', if_neg hk0ne.symm, if_pos rfl]
              exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero (1 - t0) 0)))
            exact h1 (h.symm ▸ h0)
          have hk0'_l4 : k0' ≠ l4 := fun h => by
            have h0 := isMonomialCol_row_zero hgUnitR hU4R hColG4 0 0 r1 hr14
            have h1 : g (0, k0') (0, r1) ≠ 0 := by
              rw [hColG1 0 0 k0', if_neg hk0ne.symm, if_pos rfl]
              exact mul_ne_zero (uY_ne_zero s0 0) (mul_ne_zero (norm_one_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero (1 - t0) 0)))
            exact h1 (h.symm ▸ h0)
          -- Split on `mA 0 = mA 1` (Closed `4×4` → `False`!) vs `mA 0 ≠ mA 1` (`B-Ring` → `ColHalfMergeA` or `False`!)
          rcases hmAsplit with ⟨hmAeq, hvBAeq⟩ | hDisjA
          · -- Closed `4×4` (since `n0` covers all 4 rows and `mA 0 = mA 1` covers all 4 rows!):
            exfalso
            have hn0_ne_mA : n0 ≠ mA 0 := fun h => by
              subst h; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
              have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
              obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
              have hEq : ∀ c, ζ1 * uY t0 c * vBperp d0 * star (ψ a1 b1 (x0, y0)) =
                  ηA a1 b1 * (φp * uY (1 - t0) c) * vBA b1 d0 * star (ψ a1 b1 (x0, y0)) := fun c => by
                have h1 := hWn0_1 x0 y0 c d0; have h2 := hWA a1 b1 x0 y0 c d0
                have hAeq : mA b1 = mA 0 := by rcases qubit_cases b1 with rfl | rfl; rfl; exact hmAeq.symm
                rw [hAeq, hvAp_eq c] at h2; exact h1.symm.trans h2
              have hSum : ∑ c, star (uY t0 c) * (ζ1 * uY t0 c * vBperp d0 * star (ψ a1 b1 (x0, y0))) =
                  ∑ c, star (uY t0 c) * (ηA a1 b1 * (φp * uY (1 - t0) c) * vBA b1 d0 * star (ψ a1 b1 (x0, y0))) :=
                Finset.sum_congr rfl fun c _ => by rw [hEq c]
              have hL : ∑ c, star (uY t0 c) * (ζ1 * uY t0 c * vBperp d0 * star (ψ a1 b1 (x0, y0))) =
                  ζ1 * vBperp d0 * star (ψ a1 b1 (x0, y0)) := by
                calc _ = (∑ c, star (uY t0 c) * uY t0 c) * (ζ1 * vBperp d0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                  _ = _ := by rw [huY_self t0, one_mul]
              have hR : ∑ c, star (uY t0 c) * (ηA a1 b1 * (φp * uY (1 - t0) c) * vBA b1 d0 * star (ψ a1 b1 (x0, y0))) = 0 := by
                calc _ = (∑ c, star (uY t0 c) * uY (1 - t0) c) * (ηA a1 b1 * φp * vBA b1 d0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                  _ = 0 := by rw [huY_orth0, zero_mul]
              rw [hL, hR] at hSum
              exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1) hd0) (star_ne_zero.mpr hxy0) hSum
            -- Use `ab4_closed_4x4_phases` with `mB' := fun _ => n0`!
            -- First show `η a 0 * star (ζ_a0) + η a 1 * star (ζ_a1) = 0` or directly get 4th col `mAB` from `ab4_closed_4x4_phases`?
            -- Note: `n0` covers all 4 rows, `mA 0` covers all 4 rows; check if `mB 0 = mB 1`:
            -- On `r a b`, `m` has `(uY t0, vB)`, `n0` has `(uY t0, vBp)`, `mA 0` has `(uY(1-t0), vBA 0)`:
            -- By `rowRayAB4_unpack_at_col` on `r1`, the 4th column `mAB` has `(uY(1-t0), vBA0_perp)`!
            -- Even simpler: since `m, n0, mA 0` cover all 4 rows, `mAB` on `r1` MUST also cover all 4 rows (else singleton/2-row overlap with `mA 0`!),
            -- wait: we can directly build `mB'` = `mB` if `mB 0 = mB 1`! Check whether `mB 0 = mB 1`!
            rcases hmBsplit with ⟨hmBeq, hvABeq⟩ | hDisjB
            · -- True Closed `4×4`: directly call `ab4_closed_4x4_phases` + `ab4_closed_4x4_half_mono_both_false`!
              obtain ⟨_, mAB, vA4, vB4, ηAB, hmAB_m, hmAB_B, hmAB_A, hSuppAB, hvA4, hvB4, hηAB, hWAB,
                hAB_orthM, hAB_orthB, _, hOrthM, hOrthB, hOrthA⟩ :=
                ab4_closed_4x4_phases data hW hAuto hrInj hSupp hvA hvB hη hψ hP hWm hRow
                  hvBp hmBne hvAB hηB hηBorth hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
              have hSuppA : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mA 0) = 0 := by
                have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ _ => hvBA 0) hηA
                  (fun a b => by simpa using hψ a b a b)
                  (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d)
                intro row h1 h2 h3 h4; exact hS row fun a b hEq => by
                  subst hEq; rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)
              have hSuppB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mB 0) = 0 := by
                have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAB 0) (fun _ _ => hvBp) hηB
                  (fun a b => by simpa using hψ a b a b)
                  (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d)
                intro row h1 h2 h3 h4; exact hS row fun a b hEq => by
                  subst hEq; rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)
              have hSuppAB4 : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row mAB = 0 := fun row h1 h2 h3 h4 =>
                hSuppAB row fun a b hEq => by
                  subst hEq; rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)
              -- Show `vAB 0 ⊥ vA4`: from `hAB_orthB` (`⟨vAB 0|vA4⟩ * ⟨vBp|vB4⟩ = 0`), either `vAB 0 ⊥ vA4` or `vBp ⊥ vB4`!
              -- Wait: we ALSO know `n0 ∈ {mB 0, mAB}` (since `n0` has `(uY t0, vBp)` and `m, mA 0` have `uY t0, vB` and `uY(1-t0), vBA 0`!)
              -- and `mB 0, mAB` have `uA ∈ {vA, vAp}`? Wait: `ab4_closed_4x4_half_mono_both_false` ONLY needs `vAB 0 ⊥ vA4`!
              have hvAB_orth4 : ∑ c : Qubit, star (vAB 0 c) * vA4 c = 0 := by
                by_cases h0 : ∑ c : Qubit, star (vAB 0 c) * vA4 c = 0
                · exact h0
                · exfalso
                  -- If `⟨vAB 0|vA4⟩ ≠ 0`, then `⟨vBp|vB4⟩ = 0`, so `vB4 ∥ vB`, and `n0` MUST be `mB 0` (since `n0` has `vBp` and `mAB` has `vB4 ∥ vB`!),
                  -- hence `vAB 0 ∥ uY t0 ∥ vA`, and on `r1`, `m` (`vA,vB`), `mB 0` (`vA,vBp`), `mA 0` (`vAp,vBA 0`), `mAB` (`vA4, vB4`) → `vA4 ∥ vAp ⊥ vAB 0`!
                  have hvB4_orth : ∑ d : Qubit, star (vBperp d) * vB4 d = 0 := (mul_eq_zero.mp hAB_orthB).resolve_left h0
                  have hn0_ne_AB : n0 ≠ mAB := fun h => by
                    subst h; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA4
                    have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                    have hEq : ∀ d, ζ1 * uY t0 c0 * vBperp d * star (ψ a1 b1 (x0, y0)) =
                        ηAB a1 b1 * vA4 c0 * vB4 d * star (ψ a1 b1 (x0, y0)) := fun d => (hWn0_1 x0 y0 c0 d).symm.trans (hWAB a1 b1 x0 y0 c0 d)
                    have hSum : ∑ d, star (vBperp d) * (ζ1 * uY t0 c0 * vBperp d * star (ψ a1 b1 (x0, y0))) =
                        ∑ d, star (vBperp d) * (ηAB a1 b1 * vA4 c0 * vB4 d * star (ψ a1 b1 (x0, y0))) :=
                      Finset.sum_congr rfl fun d _ => by rw [hEq d]
                    have hL : ∑ d, star (vBperp d) * (ζ1 * uY t0 c0 * vBperp d * star (ψ a1 b1 (x0, y0))) =
                        ζ1 * uY t0 c0 * star (ψ a1 b1 (x0, y0)) := by
                      calc _ = (∑ d, star (vBperp d) * vBperp d) * (ζ1 * uY t0 c0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                        _ = _ := by rw [hvBp, one_mul]
                    have hR : ∑ d, star (vBperp d) * (ηAB a1 b1 * vA4 c0 * vB4 d * star (ψ a1 b1 (x0, y0))) = 0 := by
                      calc _ = (∑ d, star (vBperp d) * vB4 d) * (ηAB a1 b1 * vA4 c0 * star (ψ a1 b1 (x0, y0))) := by simp only [Fin.sum_univ_two]; ring
                        _ = 0 := by rw [hvB4_orth, zero_mul]
                    rw [hL, hR] at hSum
                    exact mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1) (uY_ne_zero t0 c0)) (star_ne_zero.mpr hxy0) hSum
                  -- Since `r1` has only 4 nonzero cols `{m, mB 0, mA 0, mAB}`, `n0 = mB 0`!
                  have hn0_eq_B : n0 = mB 0 := by
                    by_contra hne
                    have hNZ : mediatorBlock W r1 n0 ≠ 0 := by
                      intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                      have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                      have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a1 b1) ((x0, y0), n0) = 0 at hAt
                      rw [hWn0_1] at hAt
                      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ1) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                    -- Unpack `hRow a1 b1` to show `r1` has only 4 cols `{m, mB 0, mA 0, mAB}`:
                    obtain ⟨c1, c2, c3, _, _, _, _, _, _, _, _, _, hc1m, hc2m, hc3m, hc12, hc13, hc23, hSuppR1, _⟩ :=
                      rowRayAB4_unpack_at_col (hRow a1 b1) (hη a1 b1) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a1 b1 a1 b1) (hWm a1 b1)
                    have hIn3 : ∀ q : Bus, q ≠ m → mediatorBlock W r1 q ≠ 0 → q = c1 ∨ q = c2 ∨ q = c3 := fun q hqm hnz => by
                      by_contra h; push_neg at h; exact hnz (hSuppR1 q hqm h.1 h.2.1 h.2.2)
                    have hNZ_B : mediatorBlock W r1 (mB 0) ≠ 0 := by
                      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB 0); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                      have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a1 b1) ((x0, y0), mB 0) = 0 at hAt
                      have hB : mB 0 = mB a1 := by rcases qubit_cases a1 with rfl | rfl; rfl; exact hmBeq
                      rw [hB, hWB a1 b1] at hAt
                      have hAB : vAB a1 c0 ≠ 0 := by rcases qubit_cases a1 with rfl | rfl; exact hc0; rw [hvABeq]; exact hc0
                      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hAB) hd0) (star_ne_zero.mpr hxy0) hAt
                    have hNZ_A : mediatorBlock W r1 (mA 0) ≠ 0 := by
                      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero (hvBA 0)
                      have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a1 b1) ((x0, y0), mA 0) = 0 at hAt
                      have hA : mA 0 = mA b1 := by rcases qubit_cases b1 with rfl | rfl; rfl; exact hmAeq
                      rw [hA, hWA a1 b1] at hAt
                      have hBA : vBA b1 d0 ≠ 0 := by rcases qubit_cases b1 with rfl | rfl; exact hd0; rw [hvBAeq]; exact hd0
                      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηA a1 b1)) hc0) hBA) (star_ne_zero.mpr hxy0) hAt
                    have hNZ_AB : mediatorBlock W r1 mAB ≠ 0 := by
                      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA4; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB4
                      have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a1 b1) ((x0, y0), mAB) = 0 at hAt
                      rw [hWAB a1 b1] at hAt
                      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηAB a1 b1)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
                    rcases hIn3 (mB 0) (hmBne 0) hNZ_B with hB1 | hB2 | hB3 <;>
                      rcases hIn3 (mA 0) (hmAne 0) hNZ_A with hA1 | hA2 | hA3 <;>
                      rcases hIn3 mAB hmAB_m hNZ_AB with h41 | h42 | h43 <;>
                      rcases hIn3 n0 hn0m hNZ with hn1 | hn2 | hn3 <;>
                      first
                        | exact hmBneA 0 0 (hB1.trans hA1.symm) | exact hmBneA 0 0 (hB2.trans hA2.symm) | exact hmBneA 0 0 (hB3.trans hA3.symm)
                        | exact hmAB_B (h41.trans hB1.symm) | exact hmAB_B (h42.trans hB2.symm) | exact hmAB_B (h43.trans hB3.symm)
                        | exact hmAB_A (h41.trans hA1.symm) | exact hmAB_A (h42.trans hA2.symm) | exact hmAB_A (h43.trans hA3.symm)
                        | exact hne (hn1.trans hB1.symm) | exact hne (hn2.trans hB2.symm) | exact hne (hn3.trans hB3.symm)
                        | exact hn0_ne_mA (hn1.trans hA1.symm) | exact hn0_ne_mA (hn2.trans hA2.symm) | exact hn0_ne_mA (hn3.trans hA3.symm)
                        | exact hn0_ne_AB (hn1.trans h41.symm) | exact hn0_ne_AB (hn2.trans h42.symm) | exact hn0_ne_AB (hn3.trans h43.symm)
                  -- Now `n0 = mB 0` → `vAB 0 ∥ uY t0 ∥ vA` and `vB4 ∥ vB`, so `m` (`vA,vB`) ⊥ `mAB` (`vA4, vB4`) forces `vA4 ⊥ vA ∥ vAB 0`!
                  obtain ⟨φB4, hφB4, hvB4_eq⟩ := unit_orth_vec_eq_smul hvBp hvB hvB4 (by
                    have hs := congrArg star hvBorth; simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs) hvB4_orth
                  have hvAB_eq_uY : ∃ φB : ℂ, ‖φB‖ = 1 ∧ ∀ c, vAB 0 c = φB * uY t0 c := by
                    obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                    have hψne : ∃ p, ψ a1 b1 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a1 b1 a1 b1; simp [h'] at this
                    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                    have hEq : ∀ c, ηB a1 b1 * vAB 0 c * vBperp d0 * star (ψ a1 b1 (x0, y0)) =
                        ζ1 * uY t0 c * vBperp d0 * star (ψ a1 b1 (x0, y0)) := fun c => by
                      have h1 := hWB a1 b1 x0 y0 c d0; have h2 := hWn0_1 x0 y0 c d0
                      have hB1 : mB a1 = mB 0 := by rcases qubit_cases a1 with rfl | rfl; rfl; exact hmBeq.symm
                      have hV1 : vAB a1 = vAB 0 := by rcases qubit_cases a1 with rfl | rfl; rfl; exact hvABeq
                      rw [hB1, hV1] at h1; rw [hn0_eq_B] at h2; exact h1.symm.trans h2
                    have hDen : ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0)) ≠ 0 :=
                      mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a1 b1)) hd0) (star_ne_zero.mpr hxy0)
                    refine ⟨ζ1 / ηB a1 b1, by rw [norm_div, hζ1, hηB a1 b1, div_one], fun c => ?_⟩
                    have h1 : (ηB a1 b1 * vBperp d0 * star (ψ a1 b1 (x0, y0))) * (vAB 0 c - (ζ1 / ηB a1 b1) * uY t0 c) = 0 := by
                      have h2 := hEq c; field_simp [norm_one_ne_zero (hηB a1 b1)]; linear_combination h2
                    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hDen)
                  obtain ⟨φB, hφB, hvAB0_eq⟩ := hvAB_eq_uY
                  have hvB_dot : ∑ d : Qubit, star (vB d) * vB4 d = φB4 := by
                    calc _ = φB4 * ∑ d, star (vB d) * vB d := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvB4_eq d]; ring
                      _ = φB4 := by rw [hvB, mul_one]
                  have hvA_orth4 : ∑ c : Qubit, star (vA c) * vA4 c = 0 :=
                    (mul_eq_zero.mp (hvB_dot ▸ hAB_orthM)).resolve_right (norm_one_ne_zero hφB4)
                  have huY_orth4 : ∑ c : Qubit, star (uY t0 c) * vA4 c = 0 := by
                    have h1 : star φm * ∑ c, star (uY t0 c) * vA4 c = 0 := by
                      calc _ = ∑ c, star (vA c) * vA4 c := by
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvA_eq c, star_mul']; ring
                        _ = 0 := hvA_orth4
                    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφm))
                  exact h0 (by
                    calc ∑ c, star (vAB 0 c) * vA4 c = star φB * ∑ c, star (uY t0 c) * vA4 c := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvAB0_eq c, star_mul']; ring
                      _ = 0 := by rw [huY_orth4, mul_zero])
              -- Build `ηm, ηA, ηB, ηAB : Fin 4 → ℂ` ordered as `(r1, r2, r3, r4)` and call `ab4_closed_4x4_half_mono_both_false`!
              let idx : Fin 4 → Qubit × Qubit := ![ (a1, b1), (a2, b2), (a3, b3), (a4, b4) ]
              have hSum4_eq : ∀ {M : Type} [AddCommMonoid M] (f : Qubit → Qubit → M),
                  ∑ i : Fin 4, f (idx i).1 (idx i).2 = ∑ a : Qubit, ∑ b : Qubit, f a b := by
                intro M _ f
                have hInj4 : Function.Injective idx := by
                  intro i j h; fin_cases i <;> fin_cases j <;>
                    dsimp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h <;>
                    first | rfl | exact (hne12 h).elim | exact (hne12.symm h).elim |
                      exact (hne31 h).elim | exact (hne31.symm h).elim | exact (hne32 h).elim | exact (hne32.symm h).elim |
                      exact (hne41 h).elim | exact (hne41.symm h).elim | exact (hne42 h).elim | exact (hne42.symm h).elim |
                      exact (hne34 h).elim | exact (hne34.symm h).elim
                have hSurj4 : Function.Surjective idx := by
                  intro ⟨a, b⟩
                  rcases hCov a b with h | h | h | h
                  · exact ⟨0, h.symm⟩
                  · exact ⟨1, h.symm⟩
                  · exact ⟨2, h.symm⟩
                  · exact ⟨3, h.symm⟩
                have hEquiv := Equiv.ofBijective idx ⟨hInj4, hSurj4⟩
                calc ∑ i : Fin 4, f (idx i).1 (idx i).2 = ∑ p : Qubit × Qubit, f p.1 p.2 := by
                      simpa [hEquiv] using Equiv.sum_comp hEquiv (fun p : Qubit × Qubit => f p.1 p.2)
                  _ = ∑ a : Qubit, ∑ b : Qubit, f a b := Fintype.sum_prod_type _
              have hOrth_m_A : ∑ a : Qubit, ∑ b : Qubit, η a b * star (ηA a b) = 0 := by
                simp only [Fin.sum_univ_two]; rw [show η 0 0 * star (ηA 0 0) + η 0 1 * star (ηA 0 1) +
                  (η 1 0 * star (ηA 1 0) + η 1 1 * star (ηA 1 1)) =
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
                  have hF := hSum4_eq (fun a b => mediatorBlock W (r a b) (mA 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mB 0))ᴴ)
                  simpa [Fin.sum_univ_four, idx, r1, r2, r3, r4, add_assoc] using hF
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
                  fin_cases k1 <;> fin_cases k2 <;>
                    first | exact (hk rfl).elim |
                      (dsimp; rw [hSum4_eq (fun a b => _ * star _)]
                       first
                         | exact hOrth_m_A | exact hOrth_m_B | exact hOrthM | exact hOrth_A_B | exact hOrthA | exact hOrthB
                         | exact hStarSym _ _ hOrth_m_A | exact hStarSym _ _ hOrth_m_B | exact hStarSym _ _ hOrthM
                         | exact hStarSym _ _ hOrth_A_B | exact hStarSym _ _ hOrthA | exact hStarSym _ _ hOrthB))
                (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ a2 b2 a2 b2)
                (by simpa [pair_ne_not_and hne12] using hψ a1 b1 a2 b2)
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
            · -- `mA 0 = mA 1` AND `mB 0 ≠ mB 1` (`A-Ring`), yet `n0` covers all 4 rows with `(uY t0, vBp)`!
              -- On `r a b`, `m` has `(uY t0, vB)`, `n0` has `(uY t0, vBp)`, `mA 0` has `(uY(1-t0), vBA 0)`:
              -- Since `mB 0` hits `r 0 0` and misses `r 1 0`, `mB 0 ≠ n0`, so `mB 0` MUST be the 4th column on `r 0 0` (hence `vAB 0 ∥ uY (1-t0)`!)
              -- and `mB 1` is the 4th column on `r 1 0` (hence `vAB 1 ∥ uY (1-t0)`!).
              -- Now look at `fwd_{W'}(m, mA 0) = 0` or `ab4_closed_4x4_half_mono_both_false`:
              -- Actually we can STILL kill `r3, r4` MonoA in 10 lines? Wait: in `A-Ring` (`mA 0 = mA 1`), `m` and `mA 0` have `uY t0` and `uY (1-t0)` on ALL 4 rows!
              -- Wait: on `{r1, r2}`: `W'_{k0, mA 0} = 0` and `W'_{k0', m} = 0`!
              -- On `{r3, r4}`: `fwd_{W'}(m, mA 0) = 0` sums ONLY over `{l3, l4}` (`η3 star ηA3 |U3 vA⟩⟨U3 vAp| + η4 star ηA4 |U4 vA⟩⟨U4 vAp| = 0`)!
              -- And since `n0` covers all 4 rows, `n0` IS a `B-Ring` partner of `m` with `mA 0` covering all 4 rows, so `m, n0, mA 0` cover all 4 rows —
              -- Wait: on `r 0 0`, `m` has `(uY t0, vB)`, `n0` has `(uY t0, vBp)`, `mA 0` has `(uY(1-t0), vBA 0)`, `mB 0` has `(vAB 0, vBp)`!
              -- Since `mB 0 ≠ n0` (because `mB 0` misses `r 1 0` while `n0` hits all 4 rows!), `mB 0` has `vAB 0 ⊥ uY t0` AND `vBA 0 ⊥ vBp` → `vBA 0 ∥ vB`!
              -- Then `m` and `mB 0` overlap on `{r 0 0, r 0 1}`, `mA 0` and `mB 0` overlap on `{r 0 0, r 0 1}`, AND `n0` and `mB 0` overlap on `{r 0 0, r 0 1}`!
              -- Look at `hηBorth 0` + `fwd_W(mA 0, mB 0)` + `fwd_W(n0, mB 0)` — WAIT: `ab4_closed_4x4_phases` ONLY needs `mB 0 = mB 1`, which holds for `n0` if we verify `η(a, 0) star ζ(a, 0) + η(a, 1) star ζ(a, 1) = 0`!
              -- Let's check: does `n0` satisfy `η(a, 0) star ζ(a, 0) + η(a, 1) star ζ(a, 1) = 0`? YES, wait — if `b1 = b2` (`same-b`), then `r1, r2` have `b = b1` and `r3, r4` have `b = 1 - b1`!
              -- Even BETTER: on `r 0 0` and `r 0 1`, `mB 0` hits ONLY `{r 0 0, r 0 1}` (misses `r 1 0, r 1 1`), and `vAB 0 ∥ uY (1 - t0)`!
              -- Wait: check if `{r1, r2}` is `same-a` (`{r a 0, r a 1}`): then `mB a` hits ONLY `{r1, r2}` (`W'_{k0, mB a} = 0` and `W'_{k0', m} = 0`) — fine, what about `mB (1 - a)`?
              -- `mB (1 - a)` hits `{r3, r4}` (`l3, l4`!)!
              -- WAIT A SECOND!! If `a1 ≠ a2` (`same-b` or `diag`), then `mB 0` hits ONE of `{r1, r2}` and ONE of `{r3, r4}` (say `r3`)!
              -- Look at `fwd_{W'}(m, mB 0) = 0`!!
              -- On `k0`: `mB 0` has `vAB 0 ∥ uY (1 - t0)` → `W'_{k0, mB 0} = 0`!
              -- On `k0'`: `m` has `uY t0` → `W'_{k0', m} = 0`!
              -- On `l4`: `mB 0` misses `r4` → `W'_{l4, mB 0} = 0`!
              -- SO `fwd_{W'}(m, mB 0) = 0` LEAVES **ONLY THE SINGLE `l3` TERM** — INSTANT `False`!!
              -- And if `a1 = a2` (`same-a`): we ALREADY know `same-a` in `A-Ring` is `False` (two calls to `ab4_shared_pair_diagA_orth` on `(m, mB a1)` and `(mA 0, mB a1)`)!!
              by_cases ha12 : a1 = a2
              · have hb12 : b1 ≠ b2 := fun hb => hne12 (Prod.ext ha12 hb)
                have ha3 : a3 = 1 - a1 := by
                  by_contra ha
                  have hEq : a3 = a1 := by rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a3 with rfl | rfl <;> first | rfl | exact (ha rfl).elim
                  rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> rcases qubit_cases b3 with rfl | rfl <;>
                    first | exact hb12 rfl | exact hne31 (Prod.ext hEq rfl) | exact hne32 (Prod.ext (hEq.trans ha12) rfl)
                have ha4 : a4 = 1 - a1 := by
                  by_contra ha
                  have hEq : a4 = a1 := by rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;> first | rfl | exact (ha rfl).elim
                  rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
                    first | exact hb12 rfl | exact hne41 (Prod.ext hEq rfl) | exact hne42 (Prod.ext (hEq.trans ha12) rfl)
                have h1 := ab4_shared_pair_diagA_orth data hW hg (hmBne a1).symm hr12 hk0ne hz00 hz10
                  hColG1 hColG2 hRowGk0 hRowGk0' hvB hvBp (hη a1 b1) (hηB a1 b1) (hP a1 b1)
                  (hWm a1 b1) (hWm a2 b2) (hWB a1 b1) (fun x y c d => by dsimp only [r2]; rw [← ha12]; exact hWB a1 b2 x y c d)
                  (fun row h1 h2 => by
                    by_cases h3 : row = r3
                    · right; rw [h3, show r3 = r (1 - a1) b3 by simp [r3, ha3]]; exact hDisjB a1 b3
                    by_cases h4 : row = r4
                    · right; rw [h4, show r4 = r (1 - a1) b4 by simp [r4, ha4]]; exact hDisjB a1 b4
                    exact Or.inl (hSupp4 row h1 h2 h3 h4))
                have h2 := ab4_shared_pair_diagA_orth data hW hg (hmBneA a1 0).symm hr12 hk0ne hz00 hz10
                  hColG1 hColG2 hRowGk0 hRowGk0' (hvBA 0) hvBp (hηA a1 b1) (hηB a1 b1) (hP a1 b1)
                  (fun x y c d => by dsimp only [r1]; rcases qubit_cases b1 with rfl | rfl; exact hWA a1 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a1 1 x y c d)
                  (fun x y c d => by dsimp only [r2]; rcases qubit_cases b2 with rfl | rfl; exact hWA a2 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a2 1 x y c d)
                  (hWB a1 b1) (fun x y c d => by dsimp only [r2]; rw [← ha12]; exact hWB a1 b2 x y c d)
                  (fun row h1 h2 => by
                    by_cases h3 : row = r3
                    · right; rw [h3, show r3 = r (1 - a1) b3 by simp [r3, ha3]]; exact hDisjB a1 b3
                    by_cases h4 : row = r4
                    · right; rw [h4, show r4 = r (1 - a1) b4 by simp [r4, ha4]]; exact hDisjB a1 b4
                    left
                    have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ _ => hvBA 0) hηA
                      (fun a b => by simpa using hψ a b a b)
                      (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, ← hvBAeq]; exact hWA a 1 x y c d)
                    exact hS row fun a b hEq => by
                      subst hEq; rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl))
                -- `vAB a1` is orthogonal to BOTH `vA` (`h1`) AND `vAp` (`h2`), contradicting `hvAB a1 = 1`!
                obtain ⟨φ1, _, hEq1⟩ := unit_orth_vec_eq_smul hvA hvAp (hvAB a1) hvAorth (by
                  have hs := congrArg star h1; simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs)
                have h3 : star φ1 * ∑ c, star (vAperp c) * vAperp c = 0 := by
                  calc _ = ∑ c, star (vAB a1 c) * vAperp c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq1 c, star_mul']; ring
                    _ = 0 := h2
                rw [hvAp, mul_one] at h3
                exact (norm_one_ne_zero (by assumption : ‖φ1‖ = 1)) (star_eq_zero.mp h3)
              · -- `a1 ≠ a2` (`same-b` or `diag`), `mB a3` hits `r3` (MonoA) and misses `r4` (since `a3 ≠ a4`!), and `vAB a3 ∥ uY(1-t0)`!
                have ha34 : a3 ≠ a4 := by
                  intro hEq
                  have h1 : (1 - a3, (0 : Qubit)) = (a1, b1) ∨ (1 - a3, (0 : Qubit)) = (a2, b2) := by
                    rcases hCov (1 - a3) 0 with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr h
                    · exfalso; have ha := (Prod.mk.inj h).1; rcases qubit_cases a3 with rfl | rfl <;> simp at ha
                    · exfalso; have ha := (Prod.mk.inj h).1; rw [← hEq] at ha; rcases qubit_cases a3 with rfl | rfl <;> simp at ha
                  have h2 : (1 - a3, (1 : Qubit)) = (a1, b1) ∨ (1 - a3, (1 : Qubit)) = (a2, b2) := by
                    rcases hCov (1 - a3) 1 with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr h
                    · exfalso; have ha := (Prod.mk.inj h).1; rcases qubit_cases a3 with rfl | rfl <;> simp at ha
                    · exfalso; have ha := (Prod.mk.inj h).1; rw [← hEq] at ha; rcases qubit_cases a3 with rfl | rfl <;> simp at ha
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · have hb := (Prod.mk.inj (h1.trans h2.symm)).2; simp at hb
                  · exact ha12 ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)
                  · exact ha12 ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1)
                  · have hb := (Prod.mk.inj (h1.trans h2.symm)).2; simp at hb
                have hWr4_mB3 : mediatorBlock W r4 (mB a3) = 0 := by
                  have ha4 : a4 = 1 - a3 := qubit_eq_one_sub_of_ne ha34.symm
                  rw [show r4 = r (1 - a3) b4 by simp [r4, ha4]]; exact hDisjB a3 b4
                -- `mB a3 ≠ n0` (since `mB a3` misses `r4` while `n0` hits `r4`), so on `r3`, `mB a3` has `vAB a3 ⊥ uY t0`!
                have hmB3_ne_n0 : mB a3 ≠ n0 := fun h => by
                  obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                  have hψne : ∃ p, ψ a4 b4 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a4 b4 a4 b4; simp [h'] at this
                  obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                  have hAt := congrFun (congrFun (h ▸ hWr4_mB3) (0, d0)) (x0, y0); change W ((0, d0), r a4 b4) ((x0, y0), n0) = 0 at hAt
                  rw [hWn0_4] at hAt
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                -- On `r3`, `mB a3` has `vBp` and `n0` has `(uY t0, vBp)`, so `⟨uY t0 | vAB a3⟩ = 0`!
                have hvAB3_orth : ∑ c : Qubit, star (uY t0 c) * vAB a3 c = 0 := by
                  obtain ⟨c1, c2, c3, uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
                    hSuppR3, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
                    rowRayAB4_unpack_at_col (hRow a3 b3) (hη a3 b3) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a3 b3 a3 b3) (hWm a3 b3)
                  -- Both `n0` and `mB a3` are in `{c1, c2, c3}` and distinct, both have `vBp`, so `mB a3` MUST have `uA ⊥ uY t0`!
                  have hNZ_n0 : mediatorBlock W r3 n0 ≠ 0 := by
                    intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                    have hψne : ∃ p, ψ a3 b3 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a3 b3 a3 b3; simp [h'] at this
                    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                    have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a3 b3) ((x0, y0), n0) = 0 at hAt
                    rw [hWn0_3] at hAt
                    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ3) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                  have hNZ_B3 : mediatorBlock W r3 (mB a3) ≠ 0 := by
                    intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a3); obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                    have hψne : ∃ p, ψ a3 b3 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a3 b3 a3 b3; simp [h'] at this
                    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                    have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a3 b3) ((x0, y0), mB a3) = 0 at hAt
                    rw [hWB a3 b3] at hAt
                    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a3 b3)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
                  have hIn3 : ∀ q : Bus, q ≠ m → mediatorBlock W r3 q ≠ 0 → q = c1 ∨ q = c2 ∨ q = c3 := fun q hqm hnz => by
                    by_contra h; push_neg at h; exact hnz (hSuppR3 q hqm h.1 h.2.1 h.2.2)
                  -- Helper: if `W_{r3, q} = ζ * uA * uB * star ψ` and `W_{r3, q} = ζ' * uA' * uB' * star ψ`, then `uA ∥ uA'` and `uB ∥ uB'`!
                  have hOrthMatch : ∀ {uA uB uA' uB' : Qubit → ℂ} {ζ ζ' : ℂ},
                      ‖ζ‖ = 1 → ‖ζ'‖ = 1 → (∑ c, star (uA c) * uA c = 1) → (∑ d, star (uB d) * uB d = 1) →
                      (∑ c, star (uA' c) * uA' c = 1) → (∑ d, star (uB' d) * uB' d = 1) →
                      (∀ x y c d, ζ * uA c * uB d * star (ψ a3 b3 (x, y)) = ζ' * uA' c * uB' d * star (ψ a3 b3 (x, y))) →
                      (∀ v : Qubit → ℂ, (∑ c, star (v c) * uA' c = 0) → ∑ c, star (v c) * uA c = 0) ∧
                      (∀ w : Qubit → ℂ, (∑ d, star (w d) * uB' d = 0) → ∑ d, star (w d) * uB d = 0) := by
                    intro uA uB uA' uB' ζ ζ' hζ hζ' huA huB huA' huB' hEq
                    obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huA; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero huB
                    have hψne : ∃ p, ψ a3 b3 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a3 b3 a3 b3; simp [h'] at this
                    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
                    · have hS : ∑ c, star (v c) * (ζ * uA c * uB d0 * star (ψ a3 b3 (x0, y0))) =
                          ∑ c, star (v c) * (ζ' * uA' c * uB' d0 * star (ψ a3 b3 (x0, y0))) :=
                        Finset.sum_congr rfl fun c _ => by rw [hEq x0 y0 c d0]
                      have hL : ∑ c, star (v c) * (ζ * uA c * uB d0 * star (ψ a3 b3 (x0, y0))) =
                          (ζ * uB d0 * star (ψ a3 b3 (x0, y0))) * ∑ c, star (v c) * uA c := by simp only [Fin.sum_univ_two]; ring
                      have hR : ∑ c, star (v c) * (ζ' * uA' c * uB' d0 * star (ψ a3 b3 (x0, y0))) = 0 := by
                        calc _ = (ζ' * uB' d0 * star (ψ a3 b3 (x0, y0))) * ∑ c, star (v c) * uA' c := by simp only [Fin.sum_univ_two]; ring
                          _ = 0 := by rw [hv, mul_zero]
                      rw [hL, hR] at hS
                      exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) hd0) (star_ne_zero.mpr hxy0))
                    · have hS : ∑ d, star (w d) * (ζ * uA c0 * uB d * star (ψ a3 b3 (x0, y0))) =
                          ∑ d, star (w d) * (ζ' * uA' c0 * uB' d * star (ψ a3 b3 (x0, y0))) :=
                        Finset.sum_congr rfl fun d _ => by rw [hEq x0 y0 c0 d]
                      have hL : ∑ d, star (w d) * (ζ * uA c0 * uB d * star (ψ a3 b3 (x0, y0))) =
                          (ζ * uA c0 * star (ψ a3 b3 (x0, y0))) * ∑ d, star (w d) * uB d := by simp only [Fin.sum_univ_two]; ring
                      have hR : ∑ d, star (w d) * (ζ' * uA' c0 * uB' d * star (ψ a3 b3 (x0, y0))) = 0 := by
                        calc _ = (ζ' * uA' c0 * star (ψ a3 b3 (x0, y0))) * ∑ d, star (w d) * uB' d := by simp only [Fin.sum_univ_two]; ring
                          _ = 0 := by rw [hw, mul_zero]
                      rw [hL, hR] at hS
                      exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ) hc0) (star_ne_zero.mpr hxy0))
                  have huY_orth_vAp : ∑ c, star (uY t0 c) * vAperp c = 0 := by
                    calc _ = φp * ∑ c, star (uY t0 c) * uY (1 - t0) c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvAp_eq c]; ring
                      _ = 0 := by rw [huY_orth0, mul_zero]
                  rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
                  · -- `A`-split: `c1` has `(vA, vBp)` and `c2, c3` have `vAp`! Since `n0` has `(uY t0, vBp)`, `n0 = c1`, so `mB a3 ∈ {c2, c3}` → `vAB a3 ∥ vAp ⊥ uY t0`!
                    rcases hIn3 n0 hn0m hNZ_n0 with rfl | rfl | rfl
                    · rcases hIn3 (mB a3) (hmBne a3) hNZ_B3 with hEq | rfl | rfl
                      · exact (hmB3_ne_n0 hEq).elim
                      · exact (hOrthMatch (hηB a3 b3) hζ2' (hvAB a3) hvBp hvAp huB2 (fun x y c d => (hWB a3 b3 x y c d).symm.trans (hW2 x y c d))).1 (uY t0) huY_orth_vAp
                      · exact (hOrthMatch (hηB a3 b3) hζ3' (hvAB a3) hvBp hvAp huB3 (fun x y c d => (hWB a3 b3 x y c d).symm.trans (hW3 x y c d))).1 (uY t0) huY_orth_vAp
                    · exfalso
                      have h0 := (hOrthMatch hζ3 hζ2' (huY_self t0) hvBp hvAp huB2 (fun x y c d => (hWn0_3 x y c d).symm.trans (hW2 x y c d))).1 (uY t0) huY_orth_vAp
                      rw [huY_self t0] at h0; exact one_ne_zero h0
                    · exfalso
                      have h0 := (hOrthMatch hζ3 hζ3' (huY_self t0) hvBp hvAp huB3 (fun x y c d => (hWn0_3 x y c d).symm.trans (hW3 x y c d))).1 (uY t0) huY_orth_vAp
                      rw [huY_self t0] at h0; exact one_ne_zero h0
                  · -- `B`-split: `c1` has `(vAp, vB)` (so `n0, mB a3 ≠ c1`), hence `{n0, mB a3} = {c2, c3}` and `uA2 ⊥ uA3`!
                    have hne1 : ∀ (q : Bus) (uA : Qubit → ℂ) (ζ : ℂ), ‖ζ‖ = 1 → (∑ c, star (uA c) * uA c = 1) →
                        (∀ x y c d, W ((c, d), r a3 b3) ((x, y), q) = ζ * uA c * vBperp d * star (ψ a3 b3 (x, y))) → q ≠ c1 := by
                      intro q uA ζ hζ huA hWq hEq; subst hEq
                      have h0 := (hOrthMatch hζ hζ1' huA hvBp hvAp hvB (fun x y c d => (hWq x y c d).symm.trans (hW1 x y c d))).2 vBperp (by
                        have hs := congrArg star hvBorth; simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs)
                      rw [hvBp] at h0; exact one_ne_zero h0
                    rcases hIn3 n0 hn0m hNZ_n0 with hEq | rfl | rfl
                    · exact (hne1 n0 (uY t0) ζ3 hζ3 (huY_self t0) hWn0_3 hEq).elim
                    · rcases hIn3 (mB a3) (hmBne a3) hNZ_B3 with hEq | hEq | rfl
                      · exact (hne1 (mB a3) (vAB a3) (ηB a3 b3) (hηB a3 b3) (hvAB a3) (hWB a3 b3) hEq).elim
                      · exact (hmB3_ne_n0 hEq).elim
                      · have hu2_orth : ∑ c, star (uY t0 c) * uA3 c = 0 := by
                          have h1 := (hOrthMatch hζ2' hζ3 huA2 hvBp (huY_self t0) hvBp (fun x y c d => (hW2 x y c d).symm.trans (hWn0_3 x y c d))).1 (uY (1 - t0)) huY_orth1
                          obtain ⟨φ2, hφ2, hu2⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA2 huY_orth1 h1
                          have h2 : star φ2 * ∑ c, star (uY t0 c) * uA3 c = 0 := by
                            calc _ = ∑ c, star (uA2 c) * uA3 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu2 c, star_mul']; ring
                              _ = 0 := h23orth
                          exact (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ2))
                        exact (hOrthMatch (hηB a3 b3) hζ3' (hvAB a3) hvBp huA3 hvBp (fun x y c d => (hWB a3 b3 x y c d).symm.trans (hW3 x y c d))).1 (uY t0) hu2_orth
                    · rcases hIn3 (mB a3) (hmBne a3) hNZ_B3 with hEq | rfl | hEq
                      · exact (hne1 (mB a3) (vAB a3) (ηB a3 b3) (hηB a3 b3) (hvAB a3) (hWB a3 b3) hEq).elim
                      · have hu3_orth : ∑ c, star (uY t0 c) * uA2 c = 0 := by
                          have h1 := (hOrthMatch hζ3' hζ3 huA3 hvBp (huY_self t0) hvBp (fun x y c d => (hW3 x y c d).symm.trans (hWn0_3 x y c d))).1 (uY (1 - t0)) huY_orth1
                          obtain ⟨φ3, hφ3, hu3⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) huA3 huY_orth1 h1
                          have h2 : star φ3 * ∑ c, star (uY t0 c) * uA2 c = 0 := by
                            have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                            calc _ = ∑ c, star (uA3 c) * uA2 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hu3 c, star_mul']; ring
                              _ = 0 := by rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
                          exact (mul_eq_zero.mp h2).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ3))
                        exact (hOrthMatch (hηB a3 b3) hζ2' (hvAB a3) hvBp huA2 hvBp (fun x y c d => (hWB a3 b3 x y c d).symm.trans (hW2 x y c d))).1 (uY t0) hu3_orth
                      · exact (hmB3_ne_n0 hEq).elim
                -- Now `vAB a3 ∥ uY (1 - t0)`, so `fwd_{W'}(m, mB a3) = 0` leaves ONLY the SINGLE `l3` term → `False`!
                obtain ⟨φB3, hφB3, hvAB3_eq⟩ := unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) (hvAB a3) huY_orth0 hvAB3_orth
                set W' : JointMat := localLiftA g * W
                have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
                have hK0_B3 : mediatorBlock W' k0 (mB a3) = 0 := by
                  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), mB a3) = 0; rw [hK0]
                  have hZ : ∀ (a b : Qubit), ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), mB a3) = 0 := fun a b => by
                    by_cases ha : a = a3
                    · subst ha; simp_rw [hWB a b, hvAB3_eq]
                      calc _ = (ηB a b * φB3 * vBperp d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                        _ = 0 := by rw [huY_orth0, mul_zero]
                    · have ha' : a = 1 - a3 := qubit_eq_one_sub_of_ne ha
                      apply Finset.sum_eq_zero; intro a' _
                      have hz : W ((a', d), r a b) ((x, y), mB a3) = 0 := by
                        rw [ha']; exact congrFun (congrFun (hDisjB a3 b) (a', d)) (x, y)
                      rw [hz, mul_zero]
                  rw [hZ a1 b1, hZ a2 b2]; ring
                have hL4_B3 : mediatorBlock W' l4 (mB a3) = 0 := by
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l4) ((x, y), mB a3) = 0
                  rw [localLiftA_mul_apply, Finset.sum_eq_single r4]
                  · apply Finset.sum_eq_zero; intro a' _
                    rw [show W ((a', d), r4) ((x, y), mB a3) = 0 from congrFun (congrFun hWr4_mB3 (a', d)) (x, y), mul_zero]
                  · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                    rw [isMonomialCol_row_zero hgUnitR hU4R hColG4 a' c r0 hr0, zero_mul]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                have hSuppW'm3 : ∀ row : Bus, row ≠ k0 → row ≠ l3 → row ≠ l4 → mediatorBlock W' row m = 0 := by
                  intro row hk0 hl3 hl4
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
                  rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
                  by_cases h1 : r0 = r1
                  · subst h1; by_cases hk0' : row = k0'
                    · subst hk0'; have hT : ∀ a', g (c, row) (a', r1) * W ((a', d), r1) ((x, y), m) =
                          (uY s0 c * z10 * η a1 b1 * φm * vB d * star (ψ a1 b1 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                        rw [hColG1 a' c row, if_neg hk0, if_pos rfl, hWm a1 b1, hvA_eq a']; ring
                      simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                    · apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
                  by_cases h2 : r0 = r2
                  · subst h2; by_cases hk0' : row = k0'
                    · subst hk0'; have hT : ∀ a', g (c, row) (a', r2) * W ((a', d), r2) ((x, y), m) =
                          (uY (1 - s0) c * z11 * η a2 b2 * φm * vB d * star (ψ a2 b2 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                        rw [hColG2 a' c row, if_neg hk0, if_pos rfl, hWm a2 b2, hvA_eq a']; ring
                      simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                    · apply Finset.sum_eq_zero; intro a' _; rw [hColG2 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
                  by_cases h3 : r0 = r3
                  · subst h3; apply Finset.sum_eq_zero; intro a' _; rw [hColG3 a' c row, if_neg hl3, zero_mul]
                  by_cases h4 : r0 = r4
                  · subst h4; apply Finset.sum_eq_zero; intro a' _; rw [hColG4 a' c row, if_neg hl4, zero_mul]
                  apply Finset.sum_eq_zero; intro a' _
                  rw [show W ((a', d), r0) ((x, y), m) = 0 from congrFun (congrFun (hSupp4 r0 h1 h2 h3 h4) (a', d)) (x, y), mul_zero]
                have hAnn := (ctx.hAnn W' hW'mem (matUnit m (mB a3)) (data.hB1 m (mB a3) (hmBne a3).symm)).1
                rw [partialTraceRight_mul_matUnit] at hAnn
                have hSingle : mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mB a3))ᴴ = 0 := by
                  have hSub : ∑ row : Bus, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mB a3))ᴴ =
                      ∑ row ∈ ({k0, l3, l4} : Finset Bus), mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mB a3))ᴴ := by
                    refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                    rw [hSuppW'm3 row hNot.1 hNot.2.1 hNot.2.2, Matrix.zero_mul, Matrix.zero_mul]
                  rw [hSub, Finset.sum_insert (by simp [hk0_l3, hk0_l4]), Finset.sum_insert (by simp [hl34]),
                    Finset.sum_singleton, hK0_B3, Matrix.conjTranspose_zero, Matrix.mul_zero,
                    hL4_B3, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add, add_zero] at hAnn
                  exact hAnn
                have hX0 : (η a3 b3 * star (ηB a3 b3)) • Matrix.vecMulVec (U3.mulVec vA) (star (U3.mulVec (vAB a3))) = 0 := by
                  ext i1 i2
                  have hCon : ∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mB a3))ᴴ) (i1, d1) (i2, d2) * vBperp d2 = 0 := by
                    rw [hSingle]; simp
                  rw [ab4_disj_mono_fwd_term hgUnitR hU3R hColG3 hvB hvBp (hP a3 b3) (hWm a3 b3) (hWB a3 b3) i1 i2] at hCon
                  exact (mul_eq_zero.mp (by simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon)).resolve_left (by norm_num)
                exact outer_unit_smul_ne_zero (by simp [hη a3 b3, hηB a3 b3]) (unit_mulVec_unit hU3L hvA) (unit_mulVec_unit hU3L (hvAB a3)) hX0
          · -- `mA 0 ≠ mA 1` (Split-Alice `B-Ring`!):
            -- Check whether `b3 = b4` (`same-b` pair `{r1, r2}`, so `mA b3` hits `{r3, r4}` → `ab4_shared_pair_half_mono_to_hm`!)
            -- OR `b3 ≠ b4` (`same-a` or `diag` pair `{r1, r2}`, so `mA b3` hits `r3` and misses `r4` → single `l3` term → `False`!)
            by_cases hb34 : b3 = b4
            · -- `b3 = b4` (`same-b`!): `a3 ≠ a4`, `mA b3` hits `{r3, r4}` with `hηAorth b3`, AND `n0` satisfies `hLam0, hLam1`!
              have ha34 : a3 ≠ a4 := fun ha => hne34 (Prod.ext ha hb34)
              have hb12 : b1 = b2 := by
                rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;>
                  rcases qubit_cases b3 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
                  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
                  rcases qubit_cases a3 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;>
                  simp_all [Prod.ext_iff]
              -- Prove `hLam0 : η a1 b1 * star ζ1 = η a2 b2 * star ζ2` and `hLam1 : η a3 b3 * star ζ3 = η a4 b4 * star ζ4`!
              -- How? From `ab4_b_ring_lambda_eq_one` on `m, n0`? Wait: `n0` is `mB 0 = mB 1` OR `n0` hits all 4 rows with `(uY t0, vBp)`.
              -- Even simpler: prove `η a1 b1 * star ζ1 = η a2 b2 * star ζ2` directly from `fwd_W(m, n0) = 0` AND `fwd_{W'}(m, n0) = 0`?
              -- Wait: on `W` itself, `m` and `n0` have `η1 star ζ1 + η2 star ζ2 + η3 star ζ3 + η4 star ζ4 = 0`!
              -- Check `mB 0 = mB 1` vs `mB 0 ≠ mB 1`: if `mB 0 ≠ mB 1`, then `mB a3 ≠ n0` (since `mB a3` misses `r4`!), giving the EXACT same `vAB a3 ∥ uY (1-t0)` single-`l3` kill!!
              -- Wait: `mB a3` hits `r a3 0, r a3 1`, so `mB a3` hits ONE of `{r1, r2}` and `r3` (missing `r4` since `a3 ≠ a4`!)!
              -- SO if `mB 0 ≠ mB 1`, `fwd_{W'}(m, mB a3) = 0` STILL leaves ONLY `l3` → `False`!
              -- And if `mB 0 = mB 1`, `ab4_b_ring_lambda_eq_one` gives `λ0 = λ1`!
              -- Wait: is `n0 = mB 0` when `mB 0 = mB 1`? YES, because `ab4_shared_pair_diagA_orth` on `(mB 0, mA b1)` gives `vAB 0 ⊥ vAp` → `vAB 0 ∥ uY t0` → `mB 0 = n0` by `hN_uniq`!
              rcases hmBsplit with ⟨hmBeq, hvABeq⟩ | hDisjB
              · have hLam_eq := ab4_b_ring_lambda_eq_one data hW hAuto hrInj hSupp hvA hvB hη hψ hP hWm hRow
                  hvBp hmBne hvAB hηB hηBorth hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hDisjA hmBneA
                -- Prove `vAB 0 ⊥ vAp` via `ab4_shared_pair_diagA_orth` on `(mB 0, mA b1)`!
                have hSuppB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (mB 0) = 0 := by
                  have hS := ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAB 0) (fun _ _ => hvBp) hηB
                    (fun a b => by simpa using hψ a b a b)
                    (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b x y c d)
                  intro row h1 h2 h3 h4; exact hS row fun a b hEq => by
                    subst hEq; rcases hCov a b with h | h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)
                have hOrthBA := ab4_shared_pair_diagA_orth data hW hg (hmBneA 0 b1) hr12 hk0ne hz00 hz10
                  hColG1 hColG2 hRowGk0 hRowGk0' hvBp (hvBA b1) (hηB a1 b1) (hηA a1 b1) (hP a1 b1)
                  (fun x y c d => by rcases qubit_cases a1 with rfl | rfl; exact hWB 0 b1 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b1 x y c d)
                  (fun x y c d => by rcases qubit_cases a2 with rfl | rfl; exact hWB 0 b2 x y c d; rw [hmBeq, ← hvABeq]; exact hWB 1 b2 x y c d)
                  (hWA a1 b1) (by rw [← hb12]; exact hWA a2 b1)
                  (fun row h1 h2 => by
                    by_cases h3 : row = r3
                    · right; have hb3 : b3 = 1 - b1 := by
                        by_contra hb; have hEq : b3 = b1 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b3 with rfl | rfl <;> simp_all
                        rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases a3 with rfl | rfl <;>
                          simp_all [Prod.ext_iff]
                      rw [h3, show r3 = r a3 (1 - b1) by simp [r3, hb3]]; exact hDisjA a3 b1
                    by_cases h4 : row = r4
                    · right; have hb4 : b4 = 1 - b1 := by
                        by_contra hb; have hEq : b4 = b1 := by rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;> simp_all
                        rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;>
                          simp_all [Prod.ext_iff]
                      rw [h4, show r4 = r a4 (1 - b1) by simp [r4, hb4]]; exact hDisjA a4 b1
                    exact Or.inl (hSuppB row h1 h2 h3 h4))
                have hvAB0_orth_1t : ∑ c, star (uY (1 - t0) c) * vAB 0 c = 0 := by
                  have h1 : star φp * ∑ c, star (uY (1 - t0) c) * vAB 0 c = 0 := by
                    calc _ = ∑ c, star (vAperp c) * vAB 0 c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvAp_eq c, star_mul']; ring
                      _ = 0 := hOrthBA
                  exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφp))
                obtain ⟨φB, hφB, hvAB0_eq⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) (hvAB 0) huY_orth1 hvAB0_orth_1t
                -- Prove `hSuppK0 : ∀ c, c ≠ m → c ≠ mB 0 → mediatorBlock (localLiftA g * W) k0 c = 0`:
                have hSuppK0 : ∀ c : Bus, c ≠ m → c ≠ mB 0 → mediatorBlock (localLiftA g * W) k0 c = 0 := by
                  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
                  have hProj : ∀ (a b : Qubit) (q : Bus), q ≠ m → q ≠ mB 0 →
                      ∀ d x y, ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), q) = 0 := by
                    intro a b q hqm hqB d x y
                    have hWm_ab : ∀ x' y' c' d', W ((c', d'), r a b) ((x', y'), m) = (η a b * φm) * uY t0 c' * vB d' * star (ψ a b (x', y')) :=
                      fun x' y' c' d' => by rw [hWm a b, hvA_eq c']; ring
                    have hWB_ab : ∀ x' y' c' d', W ((c', d'), r a b) ((x', y'), mB 0) = (ηB a b * φB) * uY t0 c' * vBperp d' * star (ψ a b (x', y')) :=
                      fun x' y' c' d' => by
                        rcases qubit_cases a with rfl | rfl
                        · rw [hWB 0 b, hvAB0_eq c']; ring
                        · rw [hmBeq, hWB 1 b, hvABeq, hvAB0_eq c']; ring
                    obtain ⟨c1, c2, c3, uA1, uA2, uA3, uB1, uB2, uB3, ζ1', ζ2', ζ3', hc1m, hc2m, hc3m, hc12, hc13, hc23,
                      hSuppR, hζ1', hζ2', hζ3', huA1, huA2, huA3, huB1, huB2, huB3, hW1, hW2, hW3, hSp⟩ :=
                      rowRayAB4_unpack_at_col (hRow a b) (by simp [hη, hφm]) (huY_self t0) (huY_self (1 - t0)) huY_orth0
                        hvB hvBp hvBorth (by simpa using hψ a b a b) hWm_ab
                    by_cases hq1 : q = c1
                    · subst hq1
                      rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩
                      · exfalso; exact hqB (hN_uniq a b q (mB 0) ζ1' (ηB a b * φB) hζ1' (by simp [hηB, hφB]) hW1 hWB_ab)
                      · simp_rw [hW1]
                        calc _ = (ζ1' * vB d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [huY_orth0, mul_zero]
                    by_cases hq2 : q = c2
                    · subst hq2
                      rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
                      · simp_rw [hW2]
                        calc _ = (ζ2' * uB2 d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [huY_orth0, mul_zero]
                      · -- `B`-split: `mB 0` must be `c3` (since `mB 0 ≠ m, c1, c2`), so `uA3 ∥ uY t0` → `uA2 ⊥ uY t0`!
                        have hB_eq_c3 : mB 0 = c3 := by
                          by_contra hne3
                          have hNZB : mediatorBlock W (r a b) (mB 0) ≠ 0 := by
                            intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                            have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                            have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a b) ((x0, y0), mB 0) = 0 at hAt
                            rw [hWB_ab] at hAt
                            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                          have hB_ne_c1 : mB 0 ≠ c1 := fun hEq => by
                            subst hEq; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                            have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                            have hS : ∑ c', star (uY t0 c') * W ((c', d0), r a b) ((x0, y0), c1) =
                                ∑ c', star (uY t0 c') * ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) :=
                              Finset.sum_congr rfl fun c' _ => by rw [hWB_ab]
                            have hL : ∑ c', star (uY t0 c') * W ((c', d0), r a b) ((x0, y0), c1) = 0 := by
                              simp_rw [hW1]
                              calc _ = (ζ1' * vB d0 * star (ψ a b (x0, y0))) * ∑ c', star (uY t0 c') * uY (1 - t0) c' := by
                                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => by ring
                                _ = 0 := by rw [huY_orth0, mul_zero]
                            have hR : ∑ c', star (uY t0 c') * ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) =
                                (ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0)) := by
                              calc _ = (∑ c', star (uY t0 c') * uY t0 c') * ((ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0))) := by
                                    simp only [Fin.sum_univ_two]; ring
                                _ = _ := by rw [huY_self t0, one_mul]
                            rw [hL, hR] at hS
                            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) hd0) (star_ne_zero.mpr hxy0) hS.symm
                          exact hNZB (hSuppR (mB 0) (hmBne 0) hB_ne_c1 hqB.symm hne3)
                        -- Since `mB 0 = c3`, `uA3 ∥ uY t0`, so `∑ a', star (uY t0 a') * uA2 a' = 0`!
                        have hu2z : ∑ a', star (uY t0 a') * uA2 a' = 0 := by
                          obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                          have hEq3 : ∀ c', ζ3' * uA3 c' * vBperp d0 * star (ψ a b (x0, y0)) =
                              (ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0)) := fun c' => by
                            rw [← hW3, ← hB_eq_c3, hWB_ab]
                          have hDen : (ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0)) ≠ 0 :=
                            mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) hd0) (star_ne_zero.mpr hxy0)
                          have hS : ∑ c', star ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA2 c' =
                              ∑ c', star (ζ3' * uA3 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA2 c' :=
                            Finset.sum_congr rfl fun c' _ => by rw [hEq3 c']
                          have hL : ∑ c', star ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA2 c' =
                              star ((ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c', star (uY t0 c') * uA2 c' := by
                            simp only [Fin.sum_univ_two, star_mul']; ring
                          have hR : ∑ c', star (ζ3' * uA3 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA2 c' = 0 := by
                            have hs := congrArg star h23orth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                            calc _ = star (ζ3' * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c', star (uA3 c') * uA2 c' := by
                                  simp only [Fin.sum_univ_two, star_mul']; ring
                              _ = 0 := by rw [show ∑ c', star (uA3 c') * uA2 c' = 0 from by
                                  rw [← hs]; refine Finset.sum_congr rfl fun c' _ => mul_comm _ _, mul_zero]
                          rw [hL, hR] at hS
                          exact (mul_eq_zero.mp hS).resolve_left (star_ne_zero.mpr hDen)
                        simp_rw [hW2]
                        calc _ = (ζ2' * vBperp d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uA2 a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [hu2z, mul_zero]
                    by_cases hq3 : q = c3
                    · subst hq3
                      rcases hSp with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, h23orth⟩
                      · simp_rw [hW3]
                        calc _ = (ζ3' * uB3 d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [huY_orth0, mul_zero]
                      · have hB_eq_c2 : mB 0 = c2 := by
                          by_contra hne2
                          have hNZB : mediatorBlock W (r a b) (mB 0) ≠ 0 := by
                            intro hz; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                            have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                            have hAt := congrFun (congrFun hz (0, d0)) (x0, y0); change W ((0, d0), r a b) ((x0, y0), mB 0) = 0 at hAt
                            rw [hWB_ab] at hAt
                            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                          have hB_ne_c1 : mB 0 ≠ c1 := fun hEq => by
                            subst hEq; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                            have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                            obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                            have hS : ∑ c', star (uY t0 c') * W ((c', d0), r a b) ((x0, y0), c1) =
                                ∑ c', star (uY t0 c') * ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) :=
                              Finset.sum_congr rfl fun c' _ => by rw [hWB_ab]
                            have hL : ∑ c', star (uY t0 c') * W ((c', d0), r a b) ((x0, y0), c1) = 0 := by
                              simp_rw [hW1]
                              calc _ = (ζ1' * vB d0 * star (ψ a b (x0, y0))) * ∑ c', star (uY t0 c') * uY (1 - t0) c' := by
                                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => by ring
                                _ = 0 := by rw [huY_orth0, mul_zero]
                            have hR : ∑ c', star (uY t0 c') * ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) =
                                (ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0)) := by
                              calc _ = (∑ c', star (uY t0 c') * uY t0 c') * ((ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0))) := by
                                    simp only [Fin.sum_univ_two]; ring
                                _ = _ := by rw [huY_self t0, one_mul]
                            rw [hL, hR] at hS
                            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) hd0) (star_ne_zero.mpr hxy0) hS.symm
                          exact hNZB (hSuppR (mB 0) (hmBne 0) hB_ne_c1 hne2 hqB.symm)
                        have hu3z : ∑ a', star (uY t0 a') * uA3 a' = 0 := by
                          obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                          have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a b a b; simp [h'] at this
                          obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                          have hEq2 : ∀ c', ζ2' * uA2 c' * vBperp d0 * star (ψ a b (x0, y0)) =
                              (ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0)) := fun c' => by
                            rw [← hW2, ← hB_eq_c2, hWB_ab]
                          have hDen : (ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0)) ≠ 0 :=
                            mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) (norm_one_ne_zero hφB)) hd0) (star_ne_zero.mpr hxy0)
                          have hS : ∑ c', star ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA3 c' =
                              ∑ c', star (ζ2' * uA2 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA3 c' :=
                            Finset.sum_congr rfl fun c' _ => by rw [hEq2 c']
                          have hL : ∑ c', star ((ηB a b * φB) * uY t0 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA3 c' =
                              star ((ηB a b * φB) * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c', star (uY t0 c') * uA3 c' := by
                            simp only [Fin.sum_univ_two, star_mul']; ring
                          have hR : ∑ c', star (ζ2' * uA2 c' * vBperp d0 * star (ψ a b (x0, y0))) * uA3 c' = 0 := by
                            calc _ = star (ζ2' * vBperp d0 * star (ψ a b (x0, y0))) * ∑ c', star (uA2 c') * uA3 c' := by
                                  simp only [Fin.sum_univ_two, star_mul']; ring
                              _ = 0 := by rw [h23orth, mul_zero]
                          rw [hL, hR] at hS
                          exact (mul_eq_zero.mp hS).resolve_left (star_ne_zero.mpr hDen)
                        simp_rw [hW3]
                        calc _ = (ζ3' * vBperp d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uA3 a' := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                          _ = 0 := by rw [hu3z, mul_zero]
                    · apply Finset.sum_eq_zero; intro a' _
                      rw [show W ((a', d), r a b) ((x, y), q) = 0 from congrFun (congrFun (hSuppR q hqm hq1 hq2 hq3) (a', d)) (x, y), mul_zero]
                  intro q hqm hqB; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = 0
                  rw [hK0, hProj a1 b1 q hqm hqB d x y, hProj a2 b2 q hqm hqB d x y]; ring
                -- Verify `hLam0`, `hLam1`, `hSignA` and call `ab4_shared_pair_half_mono_to_hm`!
                have hLam0 : η a1 b1 * star (ηB a1 b1) = η a2 b2 * star (ηB a2 b2) := by
                  have h01 : η 0 0 * star (ηB 0 0) = η 1 0 * star (ηB 1 0) := hLam_eq
                  have h01' : η 0 1 * star (ηB 0 1) = η 1 1 * star (ηB 1 1) := by
                    have h0 := hηBorth 0; have h1 := hηBorth 1; linear_combination -h0 + h1 + h01
                  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
                    rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;>
                    simp_all [Prod.ext_iff]
                have hLam1 : η a3 b3 * star (ηB a3 b3) = η a4 b4 * star (ηB a4 b4) := by
                  have h01 : η 0 0 * star (ηB 0 0) = η 1 0 * star (ηB 1 0) := hLam_eq
                  have h01' : η 0 1 * star (ηB 0 1) = η 1 1 * star (ηB 1 1) := by
                    have h0 := hηBorth 0; have h1 := hηBorth 1; linear_combination -h0 + h1 + h01
                  rcases qubit_cases a3 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;>
                    rcases qubit_cases b3 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
                    simp_all [Prod.ext_iff]
                have hSignA34 : η a3 b3 * star (ηA a3 b3) + η a4 b4 * star (ηA a4 b4) = 0 := by
                  rcases qubit_cases a3 with rfl | rfl <;> rcases qubit_cases a4 with rfl | rfl <;>
                    rcases qubit_cases b3 with rfl | rfl <;> rcases qubit_cases b4 with rfl | rfl <;>
                    simp_all [Prod.ext_iff, add_comm]
                exact ab4_shared_pair_half_mono_to_hm data hW hg
                  (hmBne 0).symm (hmAne b3).symm (hmBneA 0 b3).symm
                  hr12 hk0ne hl34 hk0_l3 hk0_l4
                  hz00 hz01 hφm hφB hφp hvB hvBp hvBorth (hvBA b3)
                  (hη a1 b1) (hη a2 b2) (hη a3 b3) (hη a4 b4)
                  (hηB a1 b1) (hηB a2 b2) (hηB a3 b3) (hηB a4 b4) (hηA a3 b3) (hηA a4 b4)
                  hLam0 hLam1 hSignA34
                  (by simpa using hψ a1 b1 a1 b1) (by simpa using hψ a2 b2 a2 b2)
                  (by simpa using hψ a3 b3 a3 b3) (by simpa using hψ a4 b4 a4 b4)
                  (by simpa [pair_ne_not_and hne12] using hψ a1 b1 a2 b2)
                  (by simpa [pair_ne_not_and hne31.symm] using hψ a1 b1 a3 b3)
                  (by simpa [pair_ne_not_and hne41.symm] using hψ a1 b1 a4 b4)
                  (by simpa [pair_ne_not_and hne32.symm] using hψ a2 b2 a3 b3)
                  (by simpa [pair_ne_not_and hne42.symm] using hψ a2 b2 a4 b4)
                  (by simpa [pair_ne_not_and hne34] using hψ a3 b3 a4 b4)
                  (hP a3 b3) (hP a4 b4)
                  hColG1 hColG2 hRowGk0 hRowGk0' hU3L hU3R hU4L hU4R hColG3 hColG4
                  (hRow a3 b3) (hRow a4 b4) hSupp4 hSuppB hSuppK0
                  (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
                  (fun x y c d => by rw [hWm a3 b3, hvA_eq c]) (fun x y c d => by rw [hWm a4 b4, hvA_eq c])
                  (fun x y c d => by rcases qubit_cases a1 with rfl | rfl; rw [hWB 0 b1, hvAB0_eq c]; rw [hmBeq, hWB 1 b1, hvABeq, hvAB0_eq c])
                  (fun x y c d => by rcases qubit_cases a2 with rfl | rfl; rw [hWB 0 b2, hvAB0_eq c]; rw [hmBeq, hWB 1 b2, hvABeq, hvAB0_eq c])
                  (fun x y c d => by rcases qubit_cases a3 with rfl | rfl; rw [hWB 0 b3, hvAB0_eq c]; rw [hmBeq, hWB 1 b3, hvABeq, hvAB0_eq c])
                  (fun x y c d => by rcases qubit_cases a4 with rfl | rfl; rw [hWB 0 b4, hvAB0_eq c]; rw [hmBeq, hWB 1 b4, hvABeq, hvAB0_eq c])
                  (fun x y c d => by rw [hWA a3 b3, hvAp_eq c])
                  (fun x y c d => by rw [hb34, hWA a4 b4, hvAp_eq c])
              · -- `mB 0 ≠ mB 1` (`Open-Open`), yet `n0` hits all 4 rows AND `a3 ≠ a4`: `mB a3` misses `r4`, so `fwd_{W'}(m, mB a3)` kills it!
                exfalso
                have hWr4_mB3 : mediatorBlock W r4 (mB a3) = 0 := by
                  have ha4 : a4 = 1 - a3 := qubit_eq_one_sub_of_ne ha34.symm
                  rw [show r4 = r (1 - a3) b4 by simp [r4, ha4]]; exact hDisjB a3 b4
                -- By `ab4_shared_pair_diagA_orth`? Wait: `mB a3` hits `r a3 b1` (in `{r1, r2}`) and `r3` (in `{r3, r4}`), missing `r4`!
                -- Wait: `mB a3 ≠ n0` (since `n0` hits `r4`), so on `r3` (`n0` has `(uY t0, vBp)`, `mB a3` has `(vAB a3, vBp)`), `vAB a3 ⊥ uY t0`!
                have hmB3_ne_n0 : mB a3 ≠ n0 := fun h => by
                  obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
                  have hψne : ∃ p, ψ a4 b4 p ≠ 0 := by by_contra h'; push_neg at h'; have := hψ a4 b4 a4 b4; simp [h'] at this
                  obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
                  have hAt := congrFun (congrFun (h ▸ hWr4_mB3) (0, d0)) (x0, y0); change W ((0, d0), r a4 b4) ((x0, y0), n0) = 0 at hAt
                  rw [hWn0_4] at hAt
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ4) (uY_ne_zero t0 0)) hd0) (star_ne_zero.mpr hxy0) hAt
                -- Since `mB a3` hits one of `{r1, r2}` and misses the other (`a1 ≠ a2`), `ab4_disjoint_pairA_align` gives `vAB a3 ∥ uY t`!
                -- And `mB a3 ≠ n0` on `r3` gives `vAB a3 ∦ uY t0` → `vAB a3 ∥ uY (1 - t0)` → `fwd_{W'}(m, mB a3) = 0` leaves ONLY `l3` → `False`!
                have ha12 : a1 ≠ a2 := fun ha => hne12 (Prod.ext ha hb12)
                have hvAB3_orth : ∑ c : Qubit, star (uY t0 c) * vAB a3 c = 0 := by
                  have hAlignB : (∑ c, star (uY t0 c) * vAB a3 c = 0) ∨ (∑ c, star (uY (1 - t0) c) * vAB a3 c = 0) := by
                    by_cases ha31 : a3 = a1
                    · have hMiss2 : mediatorBlock W r2 (mB a3) = 0 := by
                        have ha2 : a2 = 1 - a3 := qubit_eq_one_sub_of_ne (ha31 ▸ ha12).symm
                        rw [show r2 = r (1 - a3) b2 by simp [r2, ha2]]; exact hDisjB a3 b2
                      exact ab4_disjoint_pairA_align data hW hg hr12.symm hk0ne hz00 hz10 (hηB a1 b1) hvBp
                        (by simpa using hψ a1 b1 a1 b1) (by rw [← ha31]; exact hWB a3 b1) hMiss2 hColG1 hColG2 hRowGk0 hRowGk0'
                    · have ha32 : a3 = a2 := by
                        rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
                          rcases qubit_cases a3 with rfl | rfl <;>
                          first | rfl | exact (ha12 rfl).elim | exact (ha31 rfl).elim
                      have hMiss1 : mediatorBlock W r1 (mB a3) = 0 := by
                        have ha1 : a1 = 1 - a3 := qubit_eq_one_sub_of_ne ha31.symm
                        rw [show r1 = r (1 - a3) b1 by simp [r1, ha1]]; exact hDisjB a3 b1
                      exact ab4_disjoint_pairA_align data hW hg hr12 hk0ne hz01 hz11 (hηB a2 b2) hvBp
                        (by simpa using hψ a2 b2 a2 b2) (by rw [← ha32]; exact hWB a3 b2) hMiss1
                        hColG2 (by simpa [sub_sub_cancel] using hColG1) (fun a c i' h => (hRowGk0 a c i' h).symm)
                        (fun a c i' h => (hRowGk0' a c i' h).symm)
                  rcases hAlignB with h0 | h1
                  · exact h0
                  · exfalso
                    obtain ⟨φB3, hφB3, hEqB3⟩ := unit_orth_vec_eq_smul (huY_self (1 - t0)) (huY_self t0) (hvAB a3) huY_orth1 h1
                    exact hmB3_ne_n0 (hN_uniq a3 b3 (mB a3) n0 (ηB a3 b3 * φB3) ζ3 (by simp [hηB, hφB3]) hζ3
                      (fun x y c d => by rw [hWB a3 b3, hEqB3 c]; ring) hWn0_3)
                obtain ⟨φB3, hφB3, hvAB3_eq⟩ := unit_orth_vec_eq_smul (huY_self t0) (huY_self (1 - t0)) (hvAB a3) huY_orth0 hvAB3_orth
                set W' : JointMat := localLiftA g * W
                have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
                have hK0_B3 : mediatorBlock W' k0 (mB a3) = 0 := by
                  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), mB a3) = 0; rw [hK0]
                  have hZ : ∀ (a b : Qubit), ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), mB a3) = 0 := fun a b => by
                    by_cases ha : a = a3
                    · subst ha; simp_rw [hWB a b, hvAB3_eq]
                      calc _ = (ηB a b * φB3 * vBperp d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                        _ = 0 := by rw [huY_orth0, mul_zero]
                    · have ha' : a = 1 - a3 := qubit_eq_one_sub_of_ne ha
                      apply Finset.sum_eq_zero; intro a' _
                      have hz : W ((a', d), r a b) ((x, y), mB a3) = 0 := by rw [ha']; exact congrFun (congrFun (hDisjB a3 b) (a', d)) (x, y)
                      rw [hz, mul_zero]
                  rw [hZ a1 b1, hZ a2 b2]; ring
                have hL4_B3 : mediatorBlock W' l4 (mB a3) = 0 := by
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l4) ((x, y), mB a3) = 0
                  rw [localLiftA_mul_apply, Finset.sum_eq_single r4]
                  · apply Finset.sum_eq_zero; intro a' _
                    rw [show W ((a', d), r4) ((x, y), mB a3) = 0 from congrFun (congrFun hWr4_mB3 (a', d)) (x, y), mul_zero]
                  · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                    rw [isMonomialCol_row_zero hgUnitR hU4R hColG4 a' c r0 hr0, zero_mul]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                have hSuppW'm3 : ∀ row : Bus, row ≠ k0 → row ≠ l3 → row ≠ l4 → mediatorBlock W' row m = 0 := by
                  intro row hk0 hl3 hl4
                  ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
                  rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
                  by_cases h1 : r0 = r1
                  · subst h1; by_cases hk0' : row = k0'
                    · subst hk0'; have hT : ∀ a', g (c, row) (a', r1) * W ((a', d), r1) ((x, y), m) =
                          (uY s0 c * z10 * η a1 b1 * φm * vB d * star (ψ a1 b1 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                        rw [hColG1 a' c row, if_neg hk0, if_pos rfl, hWm a1 b1, hvA_eq a']; ring
                      simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                    · apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
                  by_cases h2 : r0 = r2
                  · subst h2; by_cases hk0' : row = k0'
                    · subst hk0'; have hT : ∀ a', g (c, row) (a', r2) * W ((a', d), r2) ((x, y), m) =
                          (uY (1 - s0) c * z11 * η a2 b2 * φm * vB d * star (ψ a2 b2 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                        rw [hColG2 a' c row, if_neg hk0, if_pos rfl, hWm a2 b2, hvA_eq a']; ring
                      simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                    · apply Finset.sum_eq_zero; intro a' _; rw [hColG2 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
                  by_cases h3 : r0 = r3
                  · subst h3; apply Finset.sum_eq_zero; intro a' _; rw [hColG3 a' c row, if_neg hl3, zero_mul]
                  by_cases h4 : r0 = r4
                  · subst h4; apply Finset.sum_eq_zero; intro a' _; rw [hColG4 a' c row, if_neg hl4, zero_mul]
                  apply Finset.sum_eq_zero; intro a' _
                  rw [show W ((a', d), r0) ((x, y), m) = 0 from congrFun (congrFun (hSupp4 r0 h1 h2 h3 h4) (a', d)) (x, y), mul_zero]
                have hAnn := (ctx.hAnn W' hW'mem (matUnit m (mB a3)) (data.hB1 m (mB a3) (hmBne a3).symm)).1
                rw [partialTraceRight_mul_matUnit] at hAnn
                have hSingle : mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mB a3))ᴴ = 0 := by
                  have hSub : ∑ row : Bus, mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mB a3))ᴴ =
                      ∑ row ∈ ({k0, l3, l4} : Finset Bus), mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mB a3))ᴴ := by
                    refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                    rw [hSuppW'm3 row hNot.1 hNot.2.1 hNot.2.2, Matrix.zero_mul, Matrix.zero_mul]
                  rw [hSub, Finset.sum_insert (by simp [hk0_l3, hk0_l4]), Finset.sum_insert (by simp [hl34]),
                    Finset.sum_singleton, hK0_B3, Matrix.conjTranspose_zero, Matrix.mul_zero,
                    hL4_B3, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add, add_zero] at hAnn
                  exact hAnn
                have hX0 : (η a3 b3 * star (ηB a3 b3)) • Matrix.vecMulVec (U3.mulVec vA) (star (U3.mulVec (vAB a3))) = 0 := by
                  ext i1 i2
                  have hCon : ∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mB a3))ᴴ) (i1, d1) (i2, d2) * vBperp d2 = 0 := by
                    rw [hSingle]; simp
                  rw [ab4_disj_mono_fwd_term hgUnitR hU3R hColG3 hvB hvBp (hP a3 b3) (hWm a3 b3) (hWB a3 b3) i1 i2] at hCon
                  exact (mul_eq_zero.mp (by simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon)).resolve_left (by norm_num)
                exact outer_unit_smul_ne_zero (by simp [hη a3 b3, hηB a3 b3]) (unit_mulVec_unit hU3L hvA) (unit_mulVec_unit hU3L (hvAB a3)) hX0
            · -- `b3 ≠ b4` (`same-a` or `diag`!): `mA b3` hits `r3` and misses `r4`, AND vanishes on `k0` → `fwd_{W'}(m, mA b3)` leaves ONLY `l3` → `False`!
              exfalso
              set W' : JointMat := localLiftA g * W
              have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
              have hWr4_mA3 : mediatorBlock W r4 (mA b3) = 0 := by
                have hb4 : b4 = 1 - b3 := qubit_eq_one_sub_of_ne hb34.symm
                rw [show r4 = r a4 (1 - b3) by simp [r4, hb4]]; exact hDisjA a4 b3
              have hK0_A3 : mediatorBlock W' k0 (mA b3) = 0 := by
                obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
                ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), mA b3) = 0; rw [hK0]
                have hZ : ∀ (a b : Qubit), ∑ a', star (uY t0 a') * W ((a', d), r a b) ((x, y), mA b3) = 0 := fun a b => by
                  rcases hmA_on b3 a b with hZ0 | ⟨ηA', vBA', hW0⟩
                  · apply Finset.sum_eq_zero; intro a' _; rw [show W ((a', d), r a b) ((x, y), mA b3) = 0 from congrFun (congrFun hZ0 (a', d)) (x, y), mul_zero]
                  · simp_rw [hW0]
                    calc _ = (ηA' * φp * vBA' d * star (ψ a b (x, y))) * ∑ a', star (uY t0 a') * uY (1 - t0) a' := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
                      _ = 0 := by rw [huY_orth0, mul_zero]
                rw [hZ a1 b1, hZ a2 b2]; ring
              have hL4_A3 : mediatorBlock W' l4 (mA b3) = 0 := by
                ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l4) ((x, y), mA b3) = 0
                rw [localLiftA_mul_apply, Finset.sum_eq_single r4]
                · apply Finset.sum_eq_zero; intro a' _
                  rw [show W ((a', d), r4) ((x, y), mA b3) = 0 from congrFun (congrFun hWr4_mA3 (a', d)) (x, y), mul_zero]
                · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
                  rw [isMonomialCol_row_zero hgUnitR hU4R hColG4 a' c r0 hr0, zero_mul]
                · intro h0; exact (h0 (Finset.mem_univ _)).elim
              have hSuppW'm3 : ∀ row : Bus, row ≠ k0 → row ≠ l3 → row ≠ l4 → mediatorBlock W' row m = 0 := by
                intro row hk0 hl3 hl4
                ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), row) ((x, y), m) = 0
                rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro r0 _
                by_cases h1 : r0 = r1
                · subst h1; by_cases hk0' : row = k0'
                  · subst hk0'; have hT : ∀ a', g (c, row) (a', r1) * W ((a', d), r1) ((x, y), m) =
                        (uY s0 c * z10 * η a1 b1 * φm * vB d * star (ψ a1 b1 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                      rw [hColG1 a' c row, if_neg hk0, if_pos rfl, hWm a1 b1, hvA_eq a']; ring
                    simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                  · apply Finset.sum_eq_zero; intro a' _; rw [hColG1 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
                by_cases h2 : r0 = r2
                · subst h2; by_cases hk0' : row = k0'
                  · subst hk0'; have hT : ∀ a', g (c, row) (a', r2) * W ((a', d), r2) ((x, y), m) =
                        (uY (1 - s0) c * z11 * η a2 b2 * φm * vB d * star (ψ a2 b2 (x, y))) * (star (uY (1 - t0) a') * uY t0 a') := fun a' => by
                      rw [hColG2 a' c row, if_neg hk0, if_pos rfl, hWm a2 b2, hvA_eq a']; ring
                    simp_rw [hT]; rw [← Finset.mul_sum, huY_orth1, mul_zero]
                  · apply Finset.sum_eq_zero; intro a' _; rw [hColG2 a' c row, if_neg hk0, if_neg hk0', mul_zero, zero_mul]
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
                    ∑ row ∈ ({k0, l3, l4} : Finset Bus), mediatorBlock W' row m * ctx.ω.matrix * (mediatorBlock W' row (mA b3))ᴴ := by
                  refine (Finset.sum_subset (Finset.subset_univ _) fun row _ hNot => ?_).symm
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
                  rw [hSuppW'm3 row hNot.1 hNot.2.1 hNot.2.2, Matrix.zero_mul, Matrix.zero_mul]
                rw [hSub, Finset.sum_insert (by simp [hk0_l3, hk0_l4]), Finset.sum_insert (by simp [hl34]),
                  Finset.sum_singleton, hK0_A3, Matrix.conjTranspose_zero, Matrix.mul_zero,
                  hL4_A3, Matrix.conjTranspose_zero, Matrix.mul_zero, zero_add, add_zero] at hAnn
                exact hAnn
              have hX0 : (η a3 b3 * star (ηA a3 b3)) • Matrix.vecMulVec (U3.mulVec vA) (star (U3.mulVec vAperp)) = 0 := by
                ext i1 i2
                have hCon : ∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W' l3 m * ctx.ω.matrix * (mediatorBlock W' l3 (mA b3))ᴴ) (i1, d1) (i2, d2) * vBA b3 d2 = 0 := by
                  rw [hSingle]; simp
                rw [ab4_disj_mono_fwd_term hgUnitR hU3R hColG3 hvB (hvBA b3) (hP a3 b3) (hWm a3 b3) (hWA a3 b3) i1 i2] at hCon
                exact (mul_eq_zero.mp (by simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_assoc] using hCon)).resolve_left (by norm_num)
              exact outer_unit_smul_ne_zero (by simp [hη a3 b3, hηA a3 b3]) (unit_mulVec_unit hU3L hvA) (unit_mulVec_unit hU3L hvAp) hX0
        · -- `hNoOneMono`:
          rintro (⟨hM3, hNM4⟩ | ⟨hNM3, hM4⟩)
          · exact ab4_shared_pair_no_one_mono data hW hAuto hg (hmAne b3) hr12 hr34 hr13 hr14 hr23 hr24 hk0ne hz00
              hφm hφp hvB (hvBA b3) (hη a3 b3) (hηA a3 b3) (by simpa using hψ a3 b3 a3 b3) (hP a3 b3) (hRow a3 b3)
              hColG1 hColG2 hRowGk0 hRowGk0' hSupp4
              (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
              (fun x y c d => by rw [hWm a3 b3, hvA_eq c]) (fun x y c d => by rw [hWm a4 b4, hvA_eq c])
              (fun x y c d => by rw [hWA a3 b3, hvAp_eq c])
              (hmA_on b3 a1 b1) (hmA_on b3 a2 b2) (hmA_on b3 a4 b4) hM3 hNM4
          · exact ab4_shared_pair_no_one_mono data hW hAuto hg (hmAne b4) hr12 hr34.symm hr14 hr13 hr24 hr23 hk0ne hz00
              hφm hφp hvB (hvBA b4) (hη a4 b4) (hηA a4 b4) (by simpa using hψ a4 b4 a4 b4) (hP a4 b4) (hRow a4 b4)
              hColG1 hColG2 hRowGk0 hRowGk0' (fun row h1 h2 h4 h3 => hSupp4 row h1 h2 h3 h4)
              (fun x y c d => by rw [hWm a1 b1, hvA_eq c]) (fun x y c d => by rw [hWm a2 b2, hvA_eq c])
              (fun x y c d => by rw [hWm a4 b4, hvA_eq c]) (fun x y c d => by rw [hWm a3 b3, hvA_eq c])
              (fun x y c d => by rw [hWA a4 b4, hvAp_eq c])
              (hmA_on b4 a1 b1) (hmA_on b4 a2 b2) (hmA_on b4 a3 b3) hM4 hNM3

/-! ### Helper 4: Universal Closed `4×4` Remerge Alignment (`closed_4x4_remerge_align`) -/

/-- Helper: given `X a1 - c * Y b1 = 0` and `X a2 + c * Y b2 = 0` where each `(a_i, b_i)` is
either `(⟨vB|M01|vB⟩, ⟨vBp|M01|vBp⟩)` (both `Re > 0`) or `(⟨vB|redB|vB⟩, ⟨vBp|redB|vBp⟩)`
(both positive real), and `c ≠ 0` is real (`c.im = 0`), forces `X = 0 ∧ Y = 0`! -/
lemma two_sign_omega_sys_zero
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {vB vBp : Qubit → ℂ}
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    {X Y : ℂ} {c : ℝ} (hc : c ≠ 0) {s t1 t2 : Qubit}
    (h1 : X * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vB) -
          (c : ℂ) * Y * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vBp) = 0)
    (h2 : X * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vB) +
          (c : ℂ) * Y * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vBp) = 0) :
    X = 0 ∧ Y = 0 := by
  have hQuadPos : ∀ (s t : Qubit) (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
      0 < (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v).re ∧
      (s = t → (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v).im = 0) := by
    intro s t v hv
    obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hv
    have hvne : v ≠ 0 := fun h0 => hd0 (congrFun h0 d0)
    by_cases hst : s = t
    · subst hst
      have hEq : omegaBlockB ctx.ω.matrix s s = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
        ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d1 d2
      have hPD := reducedB_posDef data
      have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 (x := v) hvne
      have hRe : (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec v).re =
          (2 : ℝ)⁻¹ * (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).re := by
        rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have h2 : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hIm : (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec v).im = 0 := by
        have hH := hPD.isHermitian
        have hS : star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) = star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v := by
          have h2 : ∀ d1 d2, star (reducedB ctx.ω.matrix d2 d1) = reducedB ctx.ω.matrix d1 d2 := fun d1 d2 => by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq d1) d2
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
          rw [h2 0 0, h2 0 1, h2 1 0, h2 1 1]; ring
        have hI := congrArg Complex.im hS
        have hNeg : (star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v)).im = -(star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im := Complex.conj_im _
        have hImR : (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im = 0 := by linarith
        rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have h2 : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hImR]; ring
      exact ⟨by rw [hRe]; exact mul_pos (by norm_num) (Complex.pos_iff.mp hPos).1, fun _ => hIm⟩
    · exact ⟨typeII_M01_quad_re_pos data s t hvne, fun h => (hst h).elim⟩
  have hNe : ∀ (s t : Qubit) (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
      star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v ≠ 0 := fun s t v hv h0 => by
    have hp := (hQuadPos s t v hv).1; rw [h0, Complex.zero_re] at hp; linarith
  by_cases hst1 : s = t1
  · subst hst1
    let aR := (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vB).re
    let bR := (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vBp).re
    have haR : 0 < aR := (hQuadPos s s vB hvB).1; have hbR : 0 < bR := (hQuadPos s s vBp hvBp).1
    have haR_c : star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vB = (aR : ℂ) := Complex.ext rfl ((hQuadPos s s vB hvB).2 rfl)
    have hbR_c : star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vBp = (bR : ℂ) := Complex.ext rfl ((hQuadPos s s vBp hvBp).2 rfl)
    rw [haR_c, hbR_c] at h1
    have hcY : (c : ℂ) * Y = ((aR / bR : ℝ) : ℂ) * X := by
      have hbne : (bR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hbR)
      rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hbne]; linear_combination -h1
    rw [hcY] at h2
    have hFac : X * ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vB) +
        ((aR / bR : ℝ) : ℂ) * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vBp)) = 0 := by linear_combination h2
    have hPosRe : 0 < ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vB) +
        ((aR / bR : ℝ) : ℂ) * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t2).mulVec vBp)).re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [(hQuadPos s t2 vB hvB).1, (hQuadPos s t2 vBp hvBp).1, div_pos haR hbR]
    have hX0 : X = 0 := (mul_eq_zero.mp hFac).resolve_right (fun h0 => by rw [h0, Complex.zero_re] at hPosRe; linarith)
    rw [hX0, mul_zero] at hcY
    exact ⟨hX0, (mul_eq_zero.mp hcY).resolve_left (Complex.ofReal_ne_zero.mpr hc)⟩
  · by_cases hst2 : s = t2
    · subst hst2
      let aR := (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vB).re
      let bR := (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vBp).re
      have haR : 0 < aR := (hQuadPos s s vB hvB).1; have hbR : 0 < bR := (hQuadPos s s vBp hvBp).1
      have haR_c : star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vB = (aR : ℂ) := Complex.ext rfl ((hQuadPos s s vB hvB).2 rfl)
      have hbR_c : star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec vBp = (bR : ℂ) := Complex.ext rfl ((hQuadPos s s vBp hvBp).2 rfl)
      rw [haR_c, hbR_c] at h2
      have hcY : (c : ℂ) * Y = -((aR / bR : ℝ) : ℂ) * X := by
        have hbne : (bR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hbR)
        rw [neg_mul, Complex.ofReal_div, div_mul_eq_mul_div, ← neg_div, eq_div_iff hbne]; linear_combination h2
      rw [hcY] at h1
      have hFac : X * ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vB) +
          ((aR / bR : ℝ) : ℂ) * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vBp)) = 0 := by linear_combination h1
      have hPosRe : 0 < ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vB) +
          ((aR / bR : ℝ) : ℂ) * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vBp)).re := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [(hQuadPos s t1 vB hvB).1, (hQuadPos s t1 vBp hvBp).1, div_pos haR hbR]
      have hX0 : X = 0 := (mul_eq_zero.mp hFac).resolve_right (fun h0 => by rw [h0, Complex.zero_re] at hPosRe; linarith)
      rw [hX0, mul_zero] at hcY
      exact ⟨hX0, (mul_eq_zero.mp hcY).resolve_left (Complex.ofReal_ne_zero.mpr hc)⟩
    · have ht12 : t1 = t2 := by
        rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
          rcases qubit_cases t2 with rfl | rfl <;> simp_all
      subst ht12
      have hX : (2 : ℂ) * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s t1).mulVec vB) * X = 0 := by linear_combination h1 + h2
      have hX0 : X = 0 := (mul_eq_zero.mp hX).resolve_left (mul_ne_zero (by norm_num) (hNe s t1 vB hvB))
      rw [hX0, zero_mul, zero_add] at h2
      exact ⟨hX0, (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hNe s t1 vBp hvBp))).resolve_left (Complex.ofReal_ne_zero.mpr hc)⟩

/-- Universal Closed `4×4` Remerge Alignment: when `m, mA, mB, mAB` form a Closed `4×4` block on
`{r a b}` and `g` pairs `{r1, r2} → {k0, k0'}` AND `{r3, r4} → {k1, k1'}` (normalized to input `t = 0`),
BOTH `vA` AND `vAB` align to `{uY 0, uY 1}`! -/
lemma closed_4x4_remerge_align
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m mA mB mAB : Bus} {r : Qubit → Qubit → Bus}
    {vA vAp vB vBp vAB vBA vA4 vB4 : Qubit → ℂ}
    {η ηA ηB ηAB : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    (hmA : mA ≠ m) (hmB : mB ≠ m) (hmAB : mAB ≠ m) (hmBA : mB ≠ mA) (hmAB_B : mAB ≠ mB) (hmAB_A : mAB ≠ mA)
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hvA : ∑ c, star (vA c) * vA c = 1) (hvAp : ∑ c, star (vAp c) * vAp c = 1) (hvAorth : ∑ c, star (vA c) * vAp c = 0)
    (hvB : ∑ d, star (vB d) * vB d = 1) (hvBp : ∑ d, star (vBp d) * vBp d = 1) (hvBorth : ∑ d, star (vB d) * vBp d = 0)
    (hvAB : ∑ c, star (vAB c) * vAB c = 1) (hvBA : ∑ d, star (vBA d) * vBA d = 1)
    (hvA4 : ∑ c, star (vA4 c) * vA4 c = 1) (hvB4 : ∑ d, star (vB4 d) * vB4 d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1) (hηA : ∀ a b, ‖ηA a b‖ = 1) (hηB : ∀ a b, ‖ηB a b‖ = 1) (hηAB : ∀ a b, ‖ηAB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hLamOrMu : ηB 0 0 * star (η 0 0) = ηB 1 0 * star (η 1 0) ∨ ηA 0 0 * star (η 0 0) = ηA 0 1 * star (η 0 1))
    (hOrthM : ∑ a, ∑ b, η a b * star (ηAB a b) = 0)
    (hOrthB : ∑ a, ∑ b, ηB a b * star (ηAB a b) = 0)
    (hOrthA : ∑ a, ∑ b, ηA a b * star (ηAB a b) = 0)
    (hAB_orthM : (∑ c, star (vA c) * vA4 c) * (∑ d, star (vB d) * vB4 d) = 0)
    (hAB_orthB : (∑ c, star (vAB c) * vA4 c) * (∑ d, star (vBp d) * vB4 d) = 0)
    (hAB_orthA : (∑ c, star (vAp c) * vA4 c) * (∑ d, star (vBA d) * vB4 d) = 0)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA) = ηA a b * vAp c * vBA d * star (ψ a b (x, y)))
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB) = ηB a b * vAB c * vBp d * star (ψ a b (x, y)))
    (hWAB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mAB) = ηAB a b * vA4 c * vB4 d * star (ψ a b (x, y)))
    -- Every row `r a b` is paired with some partner `r a' b'` into `{kRow a b, kRow' a b}` (input `t = 0`), with `{kRow} ∩ {kRow'} = ∅`:
    {kRow kRow' : Qubit → Qubit → Bus} {sRow : Qubit → Qubit → Qubit} {z0 z1 : Qubit → Qubit → ℂ}
    (hkDisj : ∀ a1 b1 a2 b2, kRow a1 b1 ≠ kRow' a2 b2)
    (hz0 : ∀ a b, ‖z0 a b‖ = 1) (hz1 : ∀ a b, ‖z1 a b‖ = 1)
    (hGk : ∀ a b c d x' y' q,
      (localLiftA g * W) ((c, d), kRow a b) ((x', y'), q) =
        uY (sRow a b) c * z0 a b * (∑ a', star (uY 0 a') * W ((a', d), r a b) ((x', y'), q)) +
        uY (1 - sRow a b) c * (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a, b) ∧ kRow a' b' = kRow a b then
          z0 a' b' * (∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0))
    (hGk' : ∀ a b c d x' y' q,
      (localLiftA g * W) ((c, d), kRow' a b) ((x', y'), q) =
        uY (sRow a b) c * z1 a b * (∑ a', star (uY 1 a') * W ((a', d), r a b) ((x', y'), q)) +
        uY (1 - sRow a b) c * (∑ a' : Qubit, ∑ b' : Qubit, if (a', b') ≠ (a, b) ∧ kRow' a' b' = kRow' a b then
          z1 a' b' * (∑ a'', star (uY 1 a'') * W ((a'', d), r a' b') ((x', y'), q)) else 0)) :
    (∃ (t0 : Qubit) (φm : ℂ), ‖φm‖ = 1 ∧ ∀ c, vA c = φm * uY t0 c) ∧
    (∃ (tB : Qubit) (φB : ℂ), ‖φB‖ = 1 ∧ ∀ c, vAB c = φB * uY tB c) := by
  have _ := hAuto; have _ := hRow; have _ := hrInj; have _ := hAB_orthA
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  have hUnitW := ctx.hG_unit W hW
  -- Helper: on every row `r a b`, ONLY `{m, mA, mB, mAB}` are nonzero!
  have hRowSupp4 : ∀ (a b : Qubit) (q : Bus), q ≠ m → q ≠ mA → q ≠ mB → q ≠ mAB → mediatorBlock W (r a b) q = 0 := by
    intro a b q hqm hqA hqB hqAB
    obtain ⟨c1, c2, c3, _, _, _, _, _, _, _, _, _, hc1m, hc2m, hc3m, hc12, hc13, hc23, hSuppR, _⟩ :=
      rowRayAB4_unpack_at_col (hRow a b) (hη a b) hvA hvAp hvAorth hvB hvBp hvBorth (by simpa using hψ a b a b) (hWm a b)
    have hNZ_A : mediatorBlock W (r a b) mA ≠ 0 := by
      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAp; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBA
      have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a b) ((x0, y0), mA) = 0 at hAt
      rw [hWA a b] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηA a b)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
    have hNZ_B : mediatorBlock W (r a b) mB ≠ 0 := by
      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvAB; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a b) ((x0, y0), mB) = 0 at hAt
      rw [hWB a b] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a b)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
    have hNZ_AB : mediatorBlock W (r a b) mAB ≠ 0 := by
      intro hz; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA4; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB4
      have hψne : ∃ p, ψ a b p ≠ 0 := by by_contra h; push_neg at h; have := hψ a b a b; simp [h] at this
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hψne
      have hAt := congrFun (congrFun hz (c0, d0)) (x0, y0); change W ((c0, d0), r a b) ((x0, y0), mAB) = 0 at hAt
      rw [hWAB a b] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηAB a b)) hc0) hd0) (star_ne_zero.mpr hxy0) hAt
    have hIn : ∀ c : Bus, c ≠ m → mediatorBlock W (r a b) c ≠ 0 → c = c1 ∨ c = c2 ∨ c = c3 := fun c hcm hnz => by
      by_contra h; push_neg at h; exact hnz (hSuppR c hcm h.1 h.2.1 h.2.2)
    by_contra hnz
    rcases hIn mA hmA hNZ_A with hA1 | hA2 | hA3 <;> rcases hIn mB hmB hNZ_B with hB1 | hB2 | hB3 <;>
      rcases hIn mAB hmAB hNZ_AB with h41 | h42 | h43 <;> rcases hIn q hqm hnz with hq1 | hq2 | hq3 <;>
      first
        | exact hmBA (hB1.trans hA1.symm) | exact hmBA (hB2.trans hA2.symm) | exact hmBA (hB3.trans hA3.symm)
        | exact hmAB_A (h41.trans hA1.symm) | exact hmAB_A (h42.trans hA2.symm) | exact hmAB_A (h43.trans hA3.symm)
        | exact hmAB_B (h41.trans hB1.symm) | exact hmAB_B (h42.trans hB2.symm) | exact hmAB_B (h43.trans hB3.symm)
        | exact hqA (hq1.trans hA1.symm) | exact hqA (hq2.trans hA2.symm) | exact hqA (hq3.trans hA3.symm)
        | exact hqB (hq1.trans hB1.symm) | exact hqB (hq2.trans hB2.symm) | exact hqB (hq3.trans hB3.symm)
        | exact hqAB (hq1.trans h41.symm) | exact hqAB (hq2.trans h42.symm) | exact hqAB (hq3.trans h43.symm)
  -- Master adjoint identity for ANY two distinct `(a1, b1) ≠ (a2, b2)`:
  let F := fun (v : Qubit → ℂ) => star (∑ c, star (uY 0 c) * v c) * (∑ c, star (uY 1 c) * v c)
  have hF_orth : ∀ (u v : Qubit → ℂ), (∑ c, star (u c) * u c = 1) → (∑ c, star (v c) * v c = 1) →
      (∑ c, star (u c) * v c = 0) → F v = -F u := by
    intro u v hu hv huv
    have h0 : ∑ c, uY 0 c * star (uY 1 c) = 0 := by
      have hs := congrArg star (by simpa [show (0 : Qubit) ≠ 1 by decide] using uY_orth 0 1)
      simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs
    -- Use `u c * star (u d) + v c * star (v d) = if c = d then 1 else 0`!
    let U : CMatrix Qubit Qubit := fun c j => if j = 0 then u c else v c
    have hUL : Uᴴ * U = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa using hu
      · simpa using huv
      · have hs := congrArg star huv; simpa [star_sum, star_mul', star_star, Fin.sum_univ_two, mul_comm] using hs
      · simpa using hv
    have hUR := mul_eq_one_comm.mp hUL
    have hComp : ∀ c1 c2 : Qubit, u c1 * star (u c2) + v c1 * star (v c2) = if c1 = c2 then 1 else 0 := fun c1 c2 => by
      have h := congrFun (congrFun hUR c1) c2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Fin.sum_univ_two] using h
    have hSum : F u + F v = 0 := by
      calc F u + F v = ∑ c1 : Qubit, ∑ c2 : Qubit, (uY 0 c1 * star (uY 1 c2)) * (u c2 * star (u c1) + v c2 * star (v c1)) := by
              simp only [F, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        _ = ∑ c1 : Qubit, ∑ c2 : Qubit, (uY 0 c1 * star (uY 1 c2)) * (if c2 = c1 then 1 else 0) := by
              refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by rw [hComp c2 c1]
        _ = ∑ c1 : Qubit, uY 0 c1 * star (uY 1 c1) := by
              simp only [Fin.sum_univ_two, ite_true, ite_false, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add]
        _ = 0 := h0
    linear_combination hSum
  have hAdjPair : ∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
      (star (η a1 b1) * η a2 b2) * F vA * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vB) +
      (star (ηA a1 b1) * ηA a2 b2) * F vAp * (star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vBA) +
      (star (ηB a1 b1) * ηB a2 b2) * F vAB * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vBp) +
      (star (ηAB a1 b1) * ηAB a2 b2) * F vA4 * (star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vB4) = 0 := by
    intro a1 b1 a2 b2 _
    have hAnn := adj_mat_ann_eq data hW'mem (hkDisj a1 b1 a2 b2)
    have hSand : ∑ q : Bus, star (ψ a1 b1) ⬝ᵥ ((mediatorBlock W' (kRow a1 b1) q)ᴴ * ctx.ω.matrix *
        mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) = 0 := by
      have h0 : star (ψ a1 b1) ⬝ᵥ (∑ q : Bus, (mediatorBlock W' (kRow a1 b1) q)ᴴ * ctx.ω.matrix *
          mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) = 0 := by rw [hAnn, Matrix.zero_mulVec, dotProduct_zero]
      rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
    have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ), star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hSub : ∑ q : Bus, star (ψ a1 b1) ⬝ᵥ ((mediatorBlock W' (kRow a1 b1) q)ᴴ * ctx.ω.matrix *
          mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) =
        ∑ q ∈ ({m, mA, mB, mAB} : Finset Bus), star (ψ a1 b1) ⬝ᵥ ((mediatorBlock W' (kRow a1 b1) q)ᴴ * ctx.ω.matrix *
          mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hNot => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot
      have hL0 : (mediatorBlock W' (kRow a1 b1) q).mulVec (ψ a1 b1) = 0 := by
        ext ⟨c, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
        apply Finset.sum_eq_zero; intro ⟨x', y'⟩ _
        rw [hGk a1 b1 c d x' y' q]
        have hZ : ∀ a' b', ∑ a'', star (uY 0 a'') * W ((a'', d), r a' b') ((x', y'), q) = 0 := fun a' b' =>
          Finset.sum_eq_zero fun a'' _ => by
            rw [show W ((a'', d), r a' b') ((x', y'), q) = 0 from congrFun (congrFun (hRowSupp4 a' b' q hNot.1 hNot.2.1 hNot.2.2.1 hNot.2.2.2) (a'', d)) (x', y'), mul_zero]
        simp_rw [hZ]
        simp only [mul_zero, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAdjDot, hL0, star_zero, zero_dotProduct]
    rw [hSub, Finset.sum_insert (by simp [hmA.symm, hmB.symm, hmAB.symm]),
      Finset.sum_insert (by simp [hmBA.symm, hmAB_A.symm]), Finset.sum_insert (by simp [hmAB_B.symm]),
      Finset.sum_singleton] at hSand
    have hEvalCol : ∀ (q : Bus) (ηq : Qubit → Qubit → ℂ) (uAq uBq : Qubit → ℂ),
        (∀ a b x y c d, W ((c, d), r a b) ((x, y), q) = ηq a b * uAq c * uBq d * star (ψ a b (x, y))) →
        star (ψ a1 b1) ⬝ᵥ ((mediatorBlock W' (kRow a1 b1) q)ᴴ * ctx.ω.matrix * mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) =
        (star (z0 a1 b1) * z1 a2 b2) * ((star (ηq a1 b1) * ηq a2 b2) * F uAq *
          (star uBq ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec uBq)) := by
      intro q ηq uAq uBq hWq
      have hV1 : ∀ c d, (mediatorBlock W' (kRow a1 b1) q).mulVec (ψ a1 b1) (c, d) =
          uY (sRow a1 b1) c * z0 a1 b1 * ηq a1 b1 * (∑ a', star (uY 0 a') * uAq a') * uBq d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hStep : ∀ p : Path, W' ((c, d), kRow a1 b1) (p, q) * ψ a1 b1 p =
            (uY (sRow a1 b1) c * z0 a1 b1 * ηq a1 b1 * (∑ a', star (uY 0 a') * uAq a') * uBq d) * (star (ψ a1 b1 p) * ψ a1 b1 p) +
            ∑ a' : Qubit, ∑ b' : Qubit, (if (a', b') ≠ (a1, b1) ∧ kRow a' b' = kRow a1 b1 then
              (uY (1 - sRow a1 b1) c * z0 a' b' * ηq a' b' * (∑ a'', star (uY 0 a'') * uAq a'') * uBq d) * (star (ψ a' b' p) * ψ a1 b1 p) else 0) := fun ⟨x', y'⟩ => by
          rw [hGk a1 b1 c d x' y' q]; simp_rw [hWq]
          simp only [Fin.sum_univ_two]
          split_ifs <;> ring
        simp_rw [hStep, Finset.sum_add_distrib]
        have h1 : ∑ p : Path, (uY (sRow a1 b1) c * z0 a1 b1 * ηq a1 b1 * (∑ a', star (uY 0 a') * uAq a') * uBq d) *
            (star (ψ a1 b1 p) * ψ a1 b1 p) = uY (sRow a1 b1) c * z0 a1 b1 * ηq a1 b1 * (∑ a', star (uY 0 a') * uAq a') * uBq d := by
          have hψ1 : ∑ p : Path, star (ψ a1 b1 p) * ψ a1 b1 p = 1 := by simpa using hψ a1 b1 a1 b1
          rw [← Finset.mul_sum, hψ1, mul_one]
        have h2 : ∑ p : Path, ∑ a' : Qubit, ∑ b' : Qubit, (if (a', b') ≠ (a1, b1) ∧ kRow a' b' = kRow a1 b1 then
            (uY (1 - sRow a1 b1) c * z0 a' b' * ηq a' b' * (∑ a'', star (uY 0 a'') * uAq a'') * uBq d) * (star (ψ a' b' p) * ψ a1 b1 p) else 0) = 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro a' _
          rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro b' _
          by_cases hC : (a', b') ≠ (a1, b1) ∧ kRow a' b' = kRow a1 b1
          · simp only [if_pos hC, ← Finset.mul_sum]
            have hOrth : ∑ p : Path, star (ψ a' b' p) * ψ a1 b1 p = 0 := by simpa [pair_ne_not_and hC.1] using hψ a' b' a1 b1
            rw [hOrth, mul_zero]
          · simp only [if_neg hC, Finset.sum_const_zero]
        rw [h1, h2, add_zero]
      have hV2 : ∀ c d, (mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) (c, d) =
          uY (sRow a2 b2) c * z1 a2 b2 * ηq a2 b2 * (∑ a', star (uY 1 a') * uAq a') * uBq d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hStep : ∀ p : Path, W' ((c, d), kRow' a2 b2) (p, q) * ψ a2 b2 p =
            (uY (sRow a2 b2) c * z1 a2 b2 * ηq a2 b2 * (∑ a', star (uY 1 a') * uAq a') * uBq d) * (star (ψ a2 b2 p) * ψ a2 b2 p) +
            ∑ a' : Qubit, ∑ b' : Qubit, (if (a', b') ≠ (a2, b2) ∧ kRow' a' b' = kRow' a2 b2 then
              (uY (1 - sRow a2 b2) c * z1 a' b' * ηq a' b' * (∑ a'', star (uY 1 a'') * uAq a'') * uBq d) * (star (ψ a' b' p) * ψ a2 b2 p) else 0) := fun ⟨x', y'⟩ => by
          rw [hGk' a2 b2 c d x' y' q]; simp_rw [hWq]
          simp only [Fin.sum_univ_two]
          split_ifs <;> ring
        simp_rw [hStep, Finset.sum_add_distrib]
        have h1 : ∑ p : Path, (uY (sRow a2 b2) c * z1 a2 b2 * ηq a2 b2 * (∑ a', star (uY 1 a') * uAq a') * uBq d) *
            (star (ψ a2 b2 p) * ψ a2 b2 p) = uY (sRow a2 b2) c * z1 a2 b2 * ηq a2 b2 * (∑ a', star (uY 1 a') * uAq a') * uBq d := by
          have hψ2 : ∑ p : Path, star (ψ a2 b2 p) * ψ a2 b2 p = 1 := by simpa using hψ a2 b2 a2 b2
          rw [← Finset.mul_sum, hψ2, mul_one]
        have h2 : ∑ p : Path, ∑ a' : Qubit, ∑ b' : Qubit, (if (a', b') ≠ (a2, b2) ∧ kRow' a' b' = kRow' a2 b2 then
            (uY (1 - sRow a2 b2) c * z1 a' b' * ηq a' b' * (∑ a'', star (uY 1 a'') * uAq a'') * uBq d) * (star (ψ a' b' p) * ψ a2 b2 p) else 0) = 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro a' _
          rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro b' _
          by_cases hC : (a', b') ≠ (a2, b2) ∧ kRow' a' b' = kRow' a2 b2
          · simp only [if_pos hC, ← Finset.mul_sum]
            have hOrth : ∑ p : Path, star (ψ a' b' p) * ψ a2 b2 p = 0 := by simpa [pair_ne_not_and hC.1] using hψ a' b' a2 b2
            rw [hOrth, mul_zero]
          · simp only [if_neg hC, Finset.sum_const_zero]
        rw [h1, h2, add_zero]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
      have hV1' : (mediatorBlock W' (kRow a1 b1) q).mulVec (ψ a1 b1) = fun p =>
          uY (sRow a1 b1) p.1 * z0 a1 b1 * ηq a1 b1 * (∑ a', star (uY 0 a') * uAq a') * uBq p.2 :=
        funext fun ⟨c, d⟩ => hV1 c d
      have hV2' : (mediatorBlock W' (kRow' a2 b2) q).mulVec (ψ a2 b2) = fun p =>
          uY (sRow a2 b2) p.1 * z1 a2 b2 * ηq a2 b2 * (∑ a', star (uY 1 a') * uAq a') * uBq p.2 :=
        funext fun ⟨c, d⟩ => hV2 c d
      rw [hV1', hV2']
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, omegaBlockB, Matrix.of_apply, F, Fin.sum_univ_two, star_mul']
      ring
    rw [hEvalCol m η vA vB hWm, hEvalCol mA ηA vAp vBA hWA, hEvalCol mB ηB vAB vBp hWB, hEvalCol mAB ηAB vA4 vB4 hWAB] at hSand
    have hFac : (star (z0 a1 b1) * z1 a2 b2) *
        ((star (η a1 b1) * η a2 b2) * F vA * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vB) +
         (star (ηA a1 b1) * ηA a2 b2) * F vAp * (star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vBA) +
         (star (ηB a1 b1) * ηB a2 b2) * F vAB * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vBp) +
         (star (ηAB a1 b1) * ηAB a2 b2) * F vA4 * (star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vB4)) = 0 := by
      linear_combination hSand
    exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hz0 a1 b1))) (norm_one_ne_zero (hz1 a2 b2)))
  -- Helper: conclude `vA` (and `vAB`) alignment from `F vA = 0` and `F vAB = 0`:
  have hAlignOfF : ∀ (v : Qubit → ℂ), (∑ c, star (v c) * v c = 1) → F v = 0 →
      ∃ (t0 : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c, v c = φ * uY t0 c := fun v hv hFv =>
    uY_align_of_orth hv (t := 0) (by
      rcases mul_eq_zero.mp hFv with h0 | h1
      · exact Or.inl (star_eq_zero.mp h0)
      · exact Or.inr (by simpa using h1))
  -- Normalize phases relative to `η a b`:
  let u : Qubit → Qubit → ℂ := fun a b => ηAB a b * star (η a b)
  let lam : Qubit → ℂ := fun a => ηB a 0 * star (η a 0)
  let mu : Qubit → ℂ := fun b => ηA 0 b * star (η 0 b)
  have hu_norm : ∀ a b, ‖u a b‖ = 1 := fun a b => by simp [u, hηAB, hη]
  have hlam_norm : ∀ a, ‖lam a‖ = 1 := fun a => by simp [lam, hηB, hη]
  have hmu_norm : ∀ b, ‖mu b‖ = 1 := fun b => by simp [mu, hηA, hη]
  have hηB_rel : ∀ a, ηB a 1 * star (η a 1) = -lam a := fun a => by
    have h := congrArg star (hηBorth a); simp only [star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  have hηA_rel : ∀ b, ηA 1 b * star (η 1 b) = -mu b := fun b => by
    have h := congrArg star (hηAorth b); simp only [star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  have hu_sum : u 0 0 + u 0 1 + u 1 0 + u 1 1 = 0 := by
    have h0 : η 0 0 * star (ηAB 0 0) + η 0 1 * star (ηAB 0 1) + (η 1 0 * star (ηAB 1 0) + η 1 1 * star (ηAB 1 1)) = 0 := by
      simpa only [Fin.sum_univ_two] using hOrthM
    have hs := congrArg star h0
    simp only [star_add, star_mul', star_star, star_zero] at hs
    simp only [u]; linear_combination hs
  have hu_B : lam 0 * (star (u 0 0) - star (u 0 1)) + lam 1 * (star (u 1 0) - star (u 1 1)) = 0 := by
    have hEq : ∀ a b, ηB a b * star (ηAB a b) = (ηB a b * star (η a b)) * star (u a b) := fun a b => by
      simp only [u, star_mul', star_star]
      calc ηB a b * star (ηAB a b) = (η a b * star (η a b)) * (ηB a b * star (ηAB a b)) := by rw [norm_one_mul_star (hη a b), one_mul]
        _ = _ := by ring
    simp only [Fin.sum_univ_two, hEq, hηB_rel] at hOrthB
    linear_combination hOrthB
  have hu_A : mu 0 * (star (u 0 0) - star (u 1 0)) + mu 1 * (star (u 0 1) - star (u 1 1)) = 0 := by
    have hEq : ∀ a b, ηA a b * star (ηAB a b) = (ηA a b * star (η a b)) * star (u a b) := fun a b => by
      simp only [u, star_mul', star_star]
      calc ηA a b * star (ηAB a b) = (η a b * star (η a b)) * (ηA a b * star (ηAB a b)) := by rw [norm_one_mul_star (hη a b), one_mul]
        _ = _ := by ring
    simp only [Fin.sum_univ_two, hEq, hηA_rel] at hOrthA
    linear_combination hOrthA
  -- Helper: relate `star (ηX a1 b1) * ηX a2 b2` to `star (η a1 b1) * η a2 b2`!
  have hRatio : ∀ (ηX : Qubit → Qubit → ℂ) (a1 b1 a2 b2 : Qubit),
      star (ηX a1 b1) * ηX a2 b2 = (star (η a1 b1) * η a2 b2) * (star (ηX a1 b1 * star (η a1 b1)) * (ηX a2 b2 * star (η a2 b2))) := fun ηX a1 b1 a2 b2 => by
    simp only [star_mul', star_star]
    calc star (ηX a1 b1) * ηX a2 b2 = (η a1 b1 * star (η a1 b1)) * (η a2 b2 * star (η a2 b2)) * (star (ηX a1 b1) * ηX a2 b2) := by
          rw [norm_one_mul_star (hη a1 b1), norm_one_mul_star (hη a2 b2)]; ring
      _ = _ := by ring
  -- Divide `hAdjPair` by `star (η a1 b1) * η a2 b2` and express via `F vA, F vAB`!
  -- By `ab4_row_two_cols_match` on `r 0 0` (`m, mB, mA`), EITHER `vBA ∥ vB` (`B`-split) OR `vAB ∥ vA` (`A`-split)!
  have hSplitAB : (∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ d, vBA d = φ * vB d) ∨
      (∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ c, vAB c = φ * vA c) := by
    have hOrthBA := (ab4_row_two_cols_match (hRow 0 0) (hηB 0 0) (hηA 0 0) hvAB hvBp (by simpa using hψ 0 0 0 0)
      hvAp hvBA (by simpa using hψ 0 0 0 0) (hWB 0 0) (hWA 0 0)).2 hmBA
    rcases mul_eq_zero.mp hOrthBA with hA0 | hB0
    · right
      have h1 : ∑ c, star (vAp c) * vAB c = 0 := by
        have hs := congrArg star hA0; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      exact unit_orth_vec_eq_smul hvAp hvA hvAB (by
        have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _) h1
    · left
      exact unit_orth_vec_eq_smul hvBp hvB hvBA (by
        have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _) hB0
  -- Helper: evaluate `star u ⬝ᵥ M *ᵥ u = star v ⬝ᵥ M *ᵥ v` when `u = φ • v` with `‖φ‖ = 1`:
  have hQuadPhase : ∀ (M : CMatrix Qubit Qubit) (u v : Qubit → ℂ) (φ : ℂ), ‖φ‖ = 1 → (∀ d, u d = φ * v d) →
      star u ⬝ᵥ M.mulVec u = star v ⬝ᵥ M.mulVec v := fun M u v φ hφ hEq => by
    have h1 : star u ⬝ᵥ M.mulVec u = (φ * star φ) * (star v ⬝ᵥ M.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, hEq, star_mul']; ring
    rw [h1, norm_one_mul_star hφ, one_mul]
  -- Helper: when `vBA ∥ vB` AND `vB4 ∥ vBp` AND `vA4 ⊥ vAB`: `F vAp = -F vA`, `F vA4 = -F vAB`!
  have hRunCore : ∀ (fB fA : Qubit → ℂ) (hfB : ∑ d, star (fB d) * fB d = 1) (hfA : ∑ d, star (fA d) * fA d = 1)
      (X Y : ℂ),
      (∀ a1 b1 a2 b2 : Qubit, (a1, b1) ≠ (a2, b2) →
        (1 - star (ηA a1 b1 * star (η a1 b1)) * (ηA a2 b2 * star (η a2 b2))) * X *
          (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec fB) +
        (star (ηB a1 b1 * star (η a1 b1)) * (ηB a2 b2 * star (η a2 b2)) - star (u a1 b1) * u a2 b2) * Y *
          (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec fA) = 0) →
      X = 0 ∧ Y = 0 := by
    intro fB fA hfB hfA X Y hSys
    have hQuadNe : ∀ (s t : Qubit) (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
        star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v ≠ 0 := fun s t v hv h0 => by
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hv; have hvne : v ≠ 0 := fun h => hd0 (congrFun h d0)
      by_cases hst : s = t
      · subst hst
        have hEq : omegaBlockB ctx.ω.matrix s s = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
          ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d1 d2
        have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := v) hvne
        rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
        have hR0 : star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
        rw [hR0] at hPos; exact lt_irrefl _ (Complex.pos_iff.mp hPos).1
      · have hPos := typeII_M01_quad_re_pos data s t hvne; rw [h0, Complex.zero_re] at hPos; linarith
    rcases hLamOrMu with hLamEq | hMuEq
    · -- Branch 1: `lam 0 = lam 1`!
      have hL01 : lam 0 = lam 1 := hLamEq
      rw [← hL01] at hu_B
      have hU_sub : star (u 0 0) - star (u 0 1) + (star (u 1 0) - star (u 1 1)) = 0 := by
        have hFac : lam 0 * (star (u 0 0) - star (u 0 1) + (star (u 1 0) - star (u 1 1))) = 0 := by linear_combination hu_B
        exact (mul_eq_zero.mp hFac).resolve_left (norm_one_ne_zero (hlam_norm 0))
      have hUs_sum : star (u 0 0) + star (u 0 1) + star (u 1 0) + star (u 1 1) = 0 := by
        have hs := congrArg star hu_sum; simpa [star_add, star_zero] using hs
      have hu10 : u 1 0 = -u 0 0 := by
        have h : star (u 0 0) + star (u 1 0) = 0 := by linear_combination (hU_sub + hUs_sum) / 2
        have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
      have hu11 : u 1 1 = -u 0 1 := by
        have h : star (u 0 1) + star (u 1 1) = 0 := by linear_combination (hUs_sum - hU_sub) / 2
        have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
      -- From `hu_A`: `mu 0 * u 0 0 + mu 1 * u 0 1 = 0` → `star (u 0 0) * u 0 1 = - (mu 0 * star (mu 1))`!
      let γ : ℂ := star (u 0 0) * u 0 1
      have hγ_norm : ‖γ‖ = 1 := by simp [γ, hu_norm]
      have hMu_rel : star (mu 0) * mu 1 = -γ := by
        have h1 : mu 0 * star (u 0 0) + mu 1 * star (u 0 1) = 0 := by
          have h2 := hu_A; rw [hu10, hu11, star_neg, star_neg] at h2; linear_combination h2 / 2
        have h2 := congrArg (· * (star (mu 0) * u 0 1)) h1; simp only [zero_mul] at h2
        have hA : mu 0 * star (u 0 0) * (star (mu 0) * u 0 1) = γ := by
          calc _ = (mu 0 * star (mu 0)) * (star (u 0 0) * u 0 1) := by ring
            _ = γ := by rw [norm_one_mul_star (hmu_norm 0), one_mul]
        have hB : mu 1 * star (u 0 1) * (star (mu 0) * u 0 1) = star (mu 0) * mu 1 := by
          calc _ = (u 0 1 * star (u 0 1)) * (star (mu 0) * mu 1) := by ring
            _ = star (mu 0) * mu 1 := by rw [norm_one_mul_star (hu_norm 0 1), one_mul]
        linear_combination h2 - hA - hB
      -- Equation on `(00, 10)`: `2 * X * a_10 + 2 * Y * b_10 = 0`:
      have hEq10 : X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec fB) +
          (1 : ℝ) * Y * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec fA) = 0 := by
        have h0 := hSys 0 0 1 0 (by decide)
        have hA10 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 0 * star (η 1 0)) = -1 := by
          rw [hηA_rel 0]; change star (mu 0) * (-mu 0) = -1
          rw [mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
        have hB10 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 0 * star (η 1 0)) = 1 := by
          change star (lam 0) * lam 1 = 1; rw [← hL01, mul_comm, norm_one_mul_star (hlam_norm 0)]
        have hU10 : star (u 0 0) * u 1 0 = -1 := by
          rw [hu10, mul_neg, mul_comm (star (u 0 0)), norm_one_mul_star (hu_norm 0 0)]
        rw [hA10, hB10, hU10] at h0; push_cast; linear_combination h0 / 2
      by_cases hγ1 : 1 + γ ≠ 0
      · have hEq01 : X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 0 1)).mulVec fB) -
            (1 : ℝ) * Y * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 0 1)).mulVec fA) = 0 := by
          have h0 := hSys 0 0 0 1 (by decide)
          have hA01 : star (ηA 0 0 * star (η 0 0)) * (ηA 0 1 * star (η 0 1)) = -γ := hMu_rel
          have hB01 : star (ηB 0 0 * star (η 0 0)) * (ηB 0 1 * star (η 0 1)) = -1 := by
            rw [hηB_rel 0]; change star (lam 0) * (-lam 0) = -1
            rw [mul_neg, mul_comm (star (lam 0)), norm_one_mul_star (hlam_norm 0)]
          rw [hA01, hB01] at h0
          have hFac : (1 + γ) * (X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 0 1)).mulVec fB) -
              (1 : ℝ) * Y * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 0 1)).mulVec fA)) = 0 := by
            push_cast; linear_combination h0
          exact (mul_eq_zero.mp hFac).resolve_left hγ1
        exact two_sign_omega_sys_zero data hfB hfA (by norm_num : (1 : ℝ) ≠ 0) hEq01 hEq10
      · push_neg at hγ1
        have hγm1 : 1 - γ ≠ 0 := fun h => by
          have h2 : (2 : ℂ) = 0 := by linear_combination hγ1 + h
          norm_num at h2
        have hEq11 : X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fB) -
            (1 : ℝ) * Y * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fA) = 0 := by
          have h0 := hSys 0 0 1 1 (by decide)
          have hA11 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 1 * star (η 1 1)) = γ := by
            rw [hηA_rel 1]; change star (mu 0) * (-mu 1) = γ; rw [mul_neg, hMu_rel, neg_neg]
          have hB11 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 1 * star (η 1 1)) = -1 := by
            rw [hηB_rel 1]; change star (lam 0) * (-lam 1) = -1
            rw [← hL01, mul_neg, mul_comm (star (lam 0)), norm_one_mul_star (hlam_norm 0)]
          have hU11 : star (u 0 0) * u 1 1 = -γ := by rw [hu11, mul_neg]
          rw [hA11, hB11, hU11] at h0
          have hFac : (1 - γ) * (X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fB) -
              (1 : ℝ) * Y * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fA)) = 0 := by
            push_cast; linear_combination h0
          exact (mul_eq_zero.mp hFac).resolve_left hγm1
        exact two_sign_omega_sys_zero data hfB hfA (by norm_num : (1 : ℝ) ≠ 0) hEq11 hEq10
    · -- Branch 2: `mu 0 = mu 1`!
      have hM01 : mu 0 = mu 1 := hMuEq
      rw [← hM01] at hu_A
      have hU_sub : star (u 0 0) - star (u 1 0) + (star (u 0 1) - star (u 1 1)) = 0 := by
        have hFac : mu 0 * (star (u 0 0) - star (u 1 0) + (star (u 0 1) - star (u 1 1))) = 0 := by linear_combination hu_A
        exact (mul_eq_zero.mp hFac).resolve_left (norm_one_ne_zero (hmu_norm 0))
      have hUs_sum : star (u 0 0) + star (u 0 1) + star (u 1 0) + star (u 1 1) = 0 := by
        have hs := congrArg star hu_sum; simpa [star_add, star_zero] using hs
      have hu01 : u 0 1 = -u 0 0 := by
        have h : star (u 0 0) + star (u 0 1) = 0 := by linear_combination (hU_sub + hUs_sum) / 2
        have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
      have hu11 : u 1 1 = -u 1 0 := by
        have h : star (u 1 0) + star (u 1 1) = 0 := by linear_combination (hUs_sum - hU_sub) / 2
        have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
      let δ : ℂ := star (u 0 0) * u 1 0
      have hδ_norm : ‖δ‖ = 1 := by simp [δ, hu_norm]
      have hLam_rel : star (lam 0) * lam 1 = -δ := by
        have h1 : lam 0 * star (u 0 0) + lam 1 * star (u 1 0) = 0 := by
          have h2 := hu_B; rw [hu01, hu11, star_neg, star_neg] at h2; linear_combination h2 / 2
        have h2 := congrArg (· * (star (lam 0) * u 1 0)) h1; simp only [zero_mul] at h2
        have hA : lam 0 * star (u 0 0) * (star (lam 0) * u 1 0) = δ := by
          calc _ = (lam 0 * star (lam 0)) * (star (u 0 0) * u 1 0) := by ring
            _ = δ := by rw [norm_one_mul_star (hlam_norm 0), one_mul]
        have hB : lam 1 * star (u 1 0) * (star (lam 0) * u 1 0) = star (lam 0) * lam 1 := by
          calc _ = (u 1 0 * star (u 1 0)) * (star (lam 0) * lam 1) := by ring
            _ = star (lam 0) * lam 1 := by rw [norm_one_mul_star (hu_norm 1 0), one_mul]
        linear_combination h2 - hA - hB
      have hEq10 : X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec fB) -
          (1 : ℝ) * (δ * Y) * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec fA) = 0 := by
        have h0 := hSys 0 0 1 0 (by decide)
        have hA10 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 0 * star (η 1 0)) = -1 := by
          rw [hηA_rel 0]; change star (mu 0) * (-mu 0) = -1
          rw [mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
        have hB10 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 0 * star (η 1 0)) = -δ := hLam_rel
        rw [hA10, hB10] at h0; push_cast; linear_combination h0 / 2
      have hEq11 : X * (star fB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fB) +
          (1 : ℝ) * (δ * Y) * (star fA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec fA) = 0 := by
        have h0 := hSys 0 0 1 1 (by decide)
        have hA11 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 1 * star (η 1 1)) = -1 := by
          rw [hηA_rel 1]; change star (mu 0) * (-mu 1) = -1
          rw [← hM01, mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
        have hB11 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 1 * star (η 1 1)) = δ := by
          rw [hηB_rel 1]; change star (lam 0) * (-lam 1) = δ; rw [mul_neg, hLam_rel, neg_neg]
        have hU11 : star (u 0 0) * u 1 1 = -δ := by rw [hu11, mul_neg]
        rw [hA11, hB11, hU11] at h0; push_cast; linear_combination h0 / 2
      have ⟨hX0, hδY0⟩ := two_sign_omega_sys_zero data hfB hfA (by norm_num : (1 : ℝ) ≠ 0) hEq10 hEq11
      exact ⟨hX0, (mul_eq_zero.mp hδY0).resolve_left (norm_one_ne_zero hδ_norm)⟩
  -- Now dispatch `hSplitAB` into `hRunCore`!
  rcases hSplitAB with ⟨φA, hφA, hvBA_eq⟩ | ⟨φB, hφB, hvAB_eq⟩
  · -- `B`-split (`vBA = φA • vB`): prove `vB4 ∥ vBp` and `vA4 ⊥ vAB`, then call `hRunCore` directly!
    -- On `r 0 0`, `m` (`vA, vB`) and `mA` (`vAp, vB`) span `ℂ² ⊗ vB`, so `mAB` (`vA4, vB4`) has `vB4 ⊥ vB` → `vB4 ∥ vBp`,
    -- and then `hAB_orthB` gives `vA4 ⊥ vAB`!
    have hvB4_orth : ∑ d, star (vB d) * vB4 d = 0 := by
      by_contra hnz
      have h1 : ∑ c, star (vA c) * vA4 c = 0 := (mul_eq_zero.mp hAB_orthM).resolve_right hnz
      have h2 : ∑ c, star (vAp c) * vA4 c = 0 := by
        have h3 : ∑ d, star (vBA d) * vB4 d = star φA * ∑ d, star (vB d) * vB4 d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvBA_eq d, star_mul']; ring
        exact (mul_eq_zero.mp (h3 ▸ hAB_orthA)).resolve_right (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφA)) hnz)
      obtain ⟨φ4, hφ4, hEq4⟩ := unit_orth_vec_eq_smul hvA hvAp hvA4 hvAorth h1
      have h4 : star φ4 * ∑ c, star (vAp c) * vAp c = 0 := by
        calc _ = ∑ c, star (vA4 c) * vAp c := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hEq4 c, star_mul']; ring
          _ = 0 := by have hs := congrArg star h2; simp only [star_sum, star_mul', star_star, star_zero] at hs
                      rw [← hs]; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hvAp, mul_one] at h4; exact norm_one_ne_zero hφ4 (star_eq_zero.mp h4)
    obtain ⟨φ4, hφ4, hvB4_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth hvB4_orth
    have hvA4_orth : ∑ c, star (vAB c) * vA4 c = 0 := by
      have hDot : ∑ d, star (vBp d) * vB4 d = φ4 := by
        calc _ = φ4 * ∑ d, star (vBp d) * vBp d := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hvB4_eq d]; ring
          _ = φ4 := by rw [hvBp, mul_one]
      exact (mul_eq_zero.mp (hDot ▸ hAB_orthB)).resolve_right (norm_one_ne_zero hφ4)
    have hF_vAp : F vAp = -F vA := hF_orth vA vAp hvA hvAp hvAorth
    have hF_vA4 : F vA4 = -F vAB := hF_orth vAB vA4 hvAB hvA4 hvA4_orth
    have ⟨hFA0, hFB0⟩ := hRunCore vB vBp hvB hvBp (F vA) (F vAB) (fun a1 b1 a2 b2 hne => by
      have h0 := hAdjPair a1 b1 a2 b2 hne
      rw [hF_vAp, hF_vA4, hQuadPhase _ vBA vB φA hφA hvBA_eq, hQuadPhase _ vB4 vBp φ4 hφ4 hvB4_eq,
        hRatio ηA a1 b1 a2 b2, hRatio ηB a1 b1 a2 b2, hRatio ηAB a1 b1 a2 b2] at h0
      have hFac : (star (η a1 b1) * η a2 b2) *
          ((1 - star (ηA a1 b1 * star (η a1 b1)) * (ηA a2 b2 * star (η a2 b2))) * F vA *
            (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vB) +
          (star (ηB a1 b1 * star (η a1 b1)) * (ηB a2 b2 * star (η a2 b2)) - star (u a1 b1) * u a2 b2) * F vAB *
            (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow a1 b1) (sRow a2 b2)).mulVec vBp)) = 0 := by
        simp only [u]; linear_combination h0
      exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη a1 b1))) (norm_one_ne_zero (hη a2 b2))))
    exact ⟨hAlignOfF vA hvA hFA0, hAlignOfF vAB hvAB hFB0⟩
  · -- `A`-split with `vAB = φB • vA`: `vA4 ⊥ vA` (hence `vA4 ∥ vAp`, `F vA4 = -F vA`), `vB4 ⊥ vBA`!
    -- Wait: here `F vAB = F vA` and `F vA4 = -F vA`, and `vBA` vs `vB4` is an ONB of `ℂ²`!
    -- Look at `hAdjPair`: `(1 + star(ηB_rel)*ηB_rel') * F vA * ⟨vB|Ω|vB⟩`? NO: `m` has `vB`, `mB` has `vBp`, `mA` has `vBA`, `mAB` has `vB4`!
    -- Let `hF_vAB : F vAB = F vA`, `hF_vAp : F vAp = -F vA`, `hF_vA4 : F vA4 = -F vA`!
    -- On ANY `(a1, b1) ≠ (a2, b2)` where `m` and `mB` have SAME ratio `+1` AND `mA` and `mAB` have SAME ratio `-1` (wait: `lam 0 = lam 1` on `(00, 10)`!),
    -- `m + mB` gives `+F vA * (⟨vB|Ω|vB⟩ + ⟨vBp|Ω|vBp⟩) = +F vA * Tr(Ω)`,
    -- and `mA + mAB` gives `-(-1) * F vA * (⟨vBA|Ω|vBA⟩ + ⟨vB4|Ω|vB4⟩) = +F vA * Tr(Ω)` → `2 * F vA * Tr(Ω) = 0` → `F vA = 0`!!
    -- What if `mu 0 = mu 1`? Wait: on `(00, 10)` AND `(00, 11)`:
    --   `m` (`+1, vB`) + `mA` (`+1` after `-1 * -1`, `vBA`), `mB` (`-δ, vBp`) + `mAB` (`+δ` after `-1`, `vB4`):
    --   Even simpler: since `m` (`vB`) and `mB` (`vBp`) are an ONB, `mA` (`vBA`) and `mAB` (`vB4`) are an ONB!
    --   Wait: `⟨vBA|Ω|vBA⟩ + ⟨vB4|Ω|vB4⟩ = Tr(Ω) = ⟨vB|Ω|vB⟩ + ⟨vBp|Ω|vBp⟩`!
    --   Let's check BOTH `lam 0 = lam 1` (gives `2 * F vA * Tr(Ω) = 0` on `(00, 10)`!) AND `mu 0 = mu 1`!
    --   When `mu 0 = mu 1`: on `(00, 01)`, `m` (`+1`), `mA` (`+1` → `-F vA`), `mB` (`-1`), `mAB` (`-1` → `+F vA`),
    --   so on `(00, 01)`: `F vA * (⟨vB|Ω|vB⟩ - ⟨vBp|Ω|vBp⟩ - ⟨vBA|Ω|vBA⟩ + ⟨vB4|Ω|vB4⟩) = 0`!
    --   And on `(00, 10)`: `m` (`+1`), `mA` (`-1` → `+F vA`), `mB` (`-δ`), `mAB` (`+δ` → `-δ F vA`)!
    --   So `(00, 10)` gives `F vA * ((⟨vB|Ω|vB⟩ + ⟨vBA|Ω|vBA⟩) - δ * (⟨vBp|Ω|vBp⟩ + ⟨vB4|Ω|vB4⟩)) = 0`!
    --   And `(00, 11)` gives `F vA * ((⟨vB|Ω|vB⟩ + ⟨vBA|Ω|vBA⟩) + δ * (⟨vBp|Ω|vBp⟩ + ⟨vB4|Ω|vB4⟩)) = 0`!
    --   LOOK AT `(00, 10)` AND `(00, 11)`!!
    --   Setting `X := F vA`, `Y := δ * F vA`? NO: `f1 := vB, f2 := vBA` vs `vBp, vB4` BOTH have `Re(a_10) > 0, Re(b_10) > 0`!
    --   WAIT A SECOND!! Look at `(00, 10)` and `(00, 11)` AGAIN:
    --     (00, 10): `F vA * ( A_{10} - δ * B_{10} ) = 0`
    --     (00, 11): `F vA * ( A_{11} + δ * B_{11} ) = 0`
    --   where `A_k := ⟨vB|Ω_k|vB⟩ + ⟨vBA|Ω_k|vBA⟩` (sum of TWO positive-Re quadratics, REAL positive if `s_00 = s_k`!)
    --   and `B_k := ⟨vBp|Ω_k|vBp⟩ + ⟨vB4|Ω_k|vB4⟩` (sum of TWO positive-Re quadratics, REAL positive if `s_00 = s_k`!)!
    --   THAT'S THE **EXACT SAME** 2-EQUATION SYSTEM AS `two_sign_omega_sys_zero` (with `X = F vA` and `Y = δ * F vA`, just summing over `vB + vBA` and `vBp + vB4`!)!!
    have hvA4_orth : ∑ c, star (vA c) * vA4 c = 0 := by
      by_contra hnz
      have h1 : ∑ d, star (vB d) * vB4 d = 0 := (mul_eq_zero.mp hAB_orthM).resolve_left hnz
      have h2 : ∑ d, star (vBp d) * vB4 d = 0 := by
        have h3 : ∑ c, star (vAB c) * vA4 c = star φB * ∑ c, star (vA c) * vA4 c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hvAB_eq c, star_mul']; ring
        exact (mul_eq_zero.mp (h3 ▸ hAB_orthB)).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφB)) hnz)
      obtain ⟨φ4, hφ4, hEq4⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth h1
      have h4 : star φ4 * ∑ d, star (vBp d) * vBp d = 0 := by
        calc _ = ∑ d, star (vB4 d) * vBp d := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hEq4 d, star_mul']; ring
          _ = 0 := by have hs := congrArg star h2; simp only [star_sum, star_mul', star_star, star_zero] at hs
                      rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
      rw [hvBp, mul_one] at h4; exact norm_one_ne_zero hφ4 (star_eq_zero.mp h4)
    have hF_vAB : F vAB = F vA := by
      simp only [F, hvAB_eq]
      have h1 : (∑ c, star (uY 0 c) * (φB * vA c)) = φB * ∑ c, star (uY 0 c) * vA c := by simp only [Fin.sum_univ_two]; ring
      have h2 : (∑ c, star (uY 1 c) * (φB * vA c)) = φB * ∑ c, star (uY 1 c) * vA c := by simp only [Fin.sum_univ_two]; ring
      rw [h1, h2, star_mul']
      calc _ = (φB * star φB) * (star (∑ c, star (uY 0 c) * vA c) * ∑ c, star (uY 1 c) * vA c) := by ring
        _ = _ := by rw [norm_one_mul_star hφB, one_mul]
    have hF_vAp : F vAp = -F vA := hF_orth vA vAp hvA hvAp hvAorth
    have hF_vA4 : F vA4 = -F vA := hF_orth vA vA4 hvA hvA4 hvA4_orth
    have hFA0 : F vA = 0 := by
      have hQuadPos2 : ∀ (s t : Qubit) (v1 v2 : Qubit → ℂ), (∑ d, star (v1 d) * v1 d = 1) → (∑ d, star (v2 d) * v2 d = 1) →
          0 < (star v1 ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v1 + star v2 ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v2).re ∧
          (s = t → (star v1 ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v1 + star v2 ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v2).im = 0) := by
        intro s t v1 v2 hv1 hv2
        have h1 : ∀ (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
            0 < (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v).re ∧
            (s = t → (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s t).mulVec v).im = 0) := fun v hv => by
          obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hv; have hvne : v ≠ 0 := fun h0 => hd0 (congrFun h0 d0)
          by_cases hst : s = t
          · subst hst
            have hEq : omegaBlockB ctx.ω.matrix s s = ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix := by
              ext d1 d2; simpa [omegaBlockB, smul_eq_mul] using data.hDiagA s d1 d2
            have hPD := reducedB_posDef data
            have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 (x := v) hvne
            have hRe : (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec v).re = (2 : ℝ)⁻¹ * (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).re := by
              rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
            have hIm : (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s s).mulVec v).im = 0 := by
              have hH := hPD.isHermitian
              have hS : star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) = star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v := by
                have h2 : ∀ d1 d2, star (reducedB ctx.ω.matrix d2 d1) = reducedB ctx.ω.matrix d1 d2 := fun d1 d2 => by
                  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq d1) d2
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
                rw [h2 0 0, h2 0 1, h2 1 0, h2 1 1]; ring
              have hI := congrArg Complex.im hS
              have hNeg : (star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v)).im = -(star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im := Complex.conj_im _
              have hImR : (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im = 0 := by linarith
              rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hImR]; ring
            exact ⟨by rw [hRe]; exact mul_pos (by norm_num) (Complex.pos_iff.mp hPos).1, fun _ => hIm⟩
          · exact ⟨typeII_M01_quad_re_pos data s t hvne, fun h => (hst h).elim⟩
        exact ⟨by rw [Complex.add_re]; linarith [(h1 v1 hv1).1, (h1 v2 hv2).1], fun hst => by rw [Complex.add_im, (h1 v1 hv1).2 hst, (h1 v2 hv2).2 hst, add_zero]⟩
      rcases hLamOrMu with hLamEq | hMuEq
      · -- `lam 0 = lam 1`: on `(00, 10)`, ALL 4 terms have `+1`!!
        have hL01 : lam 0 = lam 1 := hLamEq
        rw [← hL01] at hu_B
        have hU_sub : star (u 0 0) - star (u 0 1) + (star (u 1 0) - star (u 1 1)) = 0 := by
          have hFac : lam 0 * (star (u 0 0) - star (u 0 1) + (star (u 1 0) - star (u 1 1))) = 0 := by linear_combination hu_B
          exact (mul_eq_zero.mp hFac).resolve_left (norm_one_ne_zero (hlam_norm 0))
        have hUs_sum : star (u 0 0) + star (u 0 1) + star (u 1 0) + star (u 1 1) = 0 := by
          have hs := congrArg star hu_sum; simpa [star_add, star_zero] using hs
        have hu10 : u 1 0 = -u 0 0 := by
          have h : star (u 0 0) + star (u 1 0) = 0 := by linear_combination (hU_sub + hUs_sum) / 2
          have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
        have h0 := hAdjPair 0 0 1 0 (by decide)
        rw [hF_vAB, hF_vAp, hF_vA4, hRatio ηA 0 0 1 0, hRatio ηB 0 0 1 0, hRatio ηAB 0 0 1 0] at h0
        have hA10 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 0 * star (η 1 0)) = -1 := by
          rw [hηA_rel 0]; change star (mu 0) * (-mu 0) = -1; rw [mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
        have hB10 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 0 * star (η 1 0)) = 1 := by
          change star (lam 0) * lam 1 = 1; rw [← hL01, mul_comm, norm_one_mul_star (hlam_norm 0)]
        have hU10 : star (u 0 0) * u 1 0 = -1 := by rw [hu10, mul_neg, mul_comm (star (u 0 0)), norm_one_mul_star (hu_norm 0 0)]
        simp only [u] at hU10; rw [hA10, hB10, hU10] at h0
        have hFac : (star (η 0 0) * η 1 0) * F vA *
            ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
              star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) +
             (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
              star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4)) = 0 := by linear_combination h0
        have hSumPos : 0 < ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
              star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) +
             (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
              star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4)).re := by
          rw [Complex.add_re]; linarith [(hQuadPos2 _ _ vB vBA hvB hvBA).1, (hQuadPos2 _ _ vBp vB4 hvBp hvB4).1]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right (fun h => by rw [h, Complex.zero_re] at hSumPos; linarith))).resolve_left
          (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0))) (norm_one_ne_zero (hη 1 0)))
      · -- `mu 0 = mu 1`: `(00, 10)` gives `F vA * (A10 - δ * B10) = 0` and `(00, 11)` gives `F vA * (A11 + δ * B11) = 0`!
        have hM01 : mu 0 = mu 1 := hMuEq
        rw [← hM01] at hu_A
        have hU_sub : star (u 0 0) - star (u 1 0) + (star (u 0 1) - star (u 1 1)) = 0 := by
          have hFac : mu 0 * (star (u 0 0) - star (u 1 0) + (star (u 0 1) - star (u 1 1))) = 0 := by linear_combination hu_A
          exact (mul_eq_zero.mp hFac).resolve_left (norm_one_ne_zero (hmu_norm 0))
        have hUs_sum : star (u 0 0) + star (u 0 1) + star (u 1 0) + star (u 1 1) = 0 := by
          have hs := congrArg star hu_sum; simpa [star_add, star_zero] using hs
        have hu01 : u 0 1 = -u 0 0 := by
          have h : star (u 0 0) + star (u 0 1) = 0 := by linear_combination (hU_sub + hUs_sum) / 2
          have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
        have hu11 : u 1 1 = -u 1 0 := by
          have h : star (u 1 0) + star (u 1 1) = 0 := by linear_combination (hUs_sum - hU_sub) / 2
          have hs := congrArg star h; simp only [star_add, star_star, star_zero] at hs; linear_combination hs
        let δ : ℂ := star (u 0 0) * u 1 0
        have hδ_norm : ‖δ‖ = 1 := by simp [δ, hu_norm]
        have hLam_rel : star (lam 0) * lam 1 = -δ := by
          have h1 : lam 0 * star (u 0 0) + lam 1 * star (u 1 0) = 0 := by
            have h2 := hu_B; rw [hu01, hu11, star_neg, star_neg] at h2; linear_combination h2 / 2
          have h2 := congrArg (· * (star (lam 0) * u 1 0)) h1; simp only [zero_mul] at h2
          have hA : lam 0 * star (u 0 0) * (star (lam 0) * u 1 0) = δ := by
            calc _ = (lam 0 * star (lam 0)) * (star (u 0 0) * u 1 0) := by ring
              _ = δ := by rw [norm_one_mul_star (hlam_norm 0), one_mul]
          have hB : lam 1 * star (u 1 0) * (star (lam 0) * u 1 0) = star (lam 0) * lam 1 := by
            calc _ = (u 1 0 * star (u 1 0)) * (star (lam 0) * lam 1) := by ring
              _ = star (lam 0) * lam 1 := by rw [norm_one_mul_star (hu_norm 1 0), one_mul]
          linear_combination h2 - hA - hB
        by_contra hFne
        have hE10 : (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
              star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) -
            δ * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
              star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4) = 0 := by
          have h0 := hAdjPair 0 0 1 0 (by decide)
          rw [hF_vAB, hF_vAp, hF_vA4, hRatio ηA 0 0 1 0, hRatio ηB 0 0 1 0, hRatio ηAB 0 0 1 0] at h0
          have hA10 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 0 * star (η 1 0)) = -1 := by
            rw [hηA_rel 0]; change star (mu 0) * (-mu 0) = -1; rw [mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
          have hB10 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 0 * star (η 1 0)) = -δ := hLam_rel
          rw [hA10, hB10] at h0
          have hFac : (star (η 0 0) * η 1 0 * F vA) *
              ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
                star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) -
              δ * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
                star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4)) = 0 := by
            simp only [δ, u]; linear_combination h0
          exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0))) (norm_one_ne_zero (hη 1 0))) hFne)
        have hE11 : (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB +
              star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBA) +
            δ * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBp +
              star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB4) = 0 := by
          have h0 := hAdjPair 0 0 1 1 (by decide)
          rw [hF_vAB, hF_vAp, hF_vA4, hRatio ηA 0 0 1 1, hRatio ηB 0 0 1 1, hRatio ηAB 0 0 1 1] at h0
          have hA11 : star (ηA 0 0 * star (η 0 0)) * (ηA 1 1 * star (η 1 1)) = -1 := by
            rw [hηA_rel 1]; change star (mu 0) * (-mu 1) = -1; rw [← hM01, mul_neg, mul_comm (star (mu 0)), norm_one_mul_star (hmu_norm 0)]
          have hB11 : star (ηB 0 0 * star (η 0 0)) * (ηB 1 1 * star (η 1 1)) = δ := by
            rw [hηB_rel 1]; change star (lam 0) * (-lam 1) = δ; rw [mul_neg, hLam_rel, neg_neg]
          have hU11 : star (u 0 0) * u 1 1 = -δ := by rw [hu11, mul_neg]
          simp only [u] at hU11; rw [hA11, hB11, hU11] at h0
          have hFac : (star (η 0 0) * η 1 1 * F vA) *
              ((star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB +
                star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBA) +
              δ * (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBp +
                star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB4)) = 0 := by linear_combination h0
          exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0))) (norm_one_ne_zero (hη 1 1))) hFne)
        -- Kill `A10 - δ B10 = 0` and `A11 + δ B11 = 0` by comparing `sRow 0 0` with `sRow 1 0` and `sRow 1 1`:
        by_cases hs10 : sRow 0 0 = sRow 1 0
        · have ⟨hApos, hAim⟩ := hQuadPos2 (sRow 0 0) (sRow 1 0) vB vBA hvB hvBA
          have ⟨hBpos, hBim⟩ := hQuadPos2 (sRow 0 0) (sRow 1 0) vBp vB4 hvBp hvB4
          let aR := (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
              star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA).re
          let bR := (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
              star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4).re
          have hδ_eq : δ = ((aR / bR : ℝ) : ℂ) := by
            have hA_c : (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
                star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) = (aR : ℂ) :=
              Complex.ext rfl (hAim hs10)
            have hB_c : (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBp +
                star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB4) = (bR : ℂ) :=
              Complex.ext rfl (hBim hs10)
            rw [hA_c, hB_c] at hE10
            rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hBpos))]; linear_combination -hE10
          rw [hδ_eq] at hE11
          have hRe := congrArg Complex.re hE11
          rw [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hRe
          nlinarith [(hQuadPos2 _ _ vB vBA hvB hvBA).1, (hQuadPos2 _ _ vBp vB4 hvBp hvB4).1, div_pos hApos hBpos]
        · by_cases hs11 : sRow 0 0 = sRow 1 1
          · have ⟨hApos, hAim⟩ := hQuadPos2 (sRow 0 0) (sRow 1 1) vB vBA hvB hvBA
            have ⟨hBpos, hBim⟩ := hQuadPos2 (sRow 0 0) (sRow 1 1) vBp vB4 hvBp hvB4
            let aR := (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB +
                star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBA).re
            let bR := (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBp +
                star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB4).re
            have hδ_eq : δ = -((aR / bR : ℝ) : ℂ) := by
              have hA_c : (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB +
                  star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBA) = (aR : ℂ) :=
                Complex.ext rfl (hAim hs11)
              have hB_c : (star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vBp +
                  star vB4 ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 1)).mulVec vB4) = (bR : ℂ) :=
                Complex.ext rfl (hBim hs11)
              rw [hA_c, hB_c] at hE11
              rw [Complex.ofReal_div, ← neg_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hBpos))]; linear_combination hE11
            rw [hδ_eq] at hE10
            have hRe := congrArg Complex.re hE10
            rw [Complex.zero_re, Complex.sub_re, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hRe
            nlinarith [(hQuadPos2 _ _ vB vBA hvB hvBA).1, (hQuadPos2 _ _ vBp vB4 hvBp hvB4).1, div_pos hApos hBpos]
          · have hsEq : sRow 1 0 = sRow 1 1 := by
              rcases qubit_cases (sRow 0 0) with h | h <;> rcases qubit_cases (sRow 1 0) with h1 | h1 <;>
                rcases qubit_cases (sRow 1 1) with h2 | h2 <;>
                first | exact h1.trans h2.symm | exact (hs10 (h.trans h1.symm)).elim | exact (hs11 (h.trans h2.symm)).elim
            rw [← hsEq] at hE11
            have hSum : (2 : ℂ) * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vB +
                star vBA ⬝ᵥ (omegaBlockB ctx.ω.matrix (sRow 0 0) (sRow 1 0)).mulVec vBA) = 0 := by linear_combination hE10 + hE11
            have hRe := congrArg Complex.re ((mul_eq_zero.mp hSum).resolve_left (by norm_num))
            have hPos := (hQuadPos2 (sRow 0 0) (sRow 1 0) vB vBA hvB hvBA).1
            rw [Complex.zero_re] at hRe; linarith
    exact ⟨hAlignOfF vA hvA hFA0, hAlignOfF vAB hvAB (by rw [hF_vAB, hFA0])⟩

end B1TypeIIRankGe3RayAB4SharedStep

end SixBirdsQGGR.Verdict
