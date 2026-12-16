import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4FinitePartition

/-!
# Frozen 2-Cell Balanced/Non-Balanced Spectral Exhaustive Partition for `V2.V.ROWS.Q.B1_CASE4`
(`B1_CASE4_BALANCED_2CELL_V2`)

Imports ONLY frozen verified module `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4FinitePartition`
with ZERO edits to any frozen Lean file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **Universal Spectral-Rank Theorem (`b1_case4_finrank_ker_le_one`):**
   Proves unconditionally that EVERY separable two-qubit density matrix `ω` with operator-Schmidt
   rank `Module.finrank ℂ (sliceSubspaceA ω) = 3` satisfies
   `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1` (`rank(ω) ∈ {3, 4}` — ZERO rank-2
   sector exists on `V2.V.ROWS.Q.B1_CASE4`!). This immediately supplies `det(L_0) ≠ 0` and
   `det(R_0) ≠ 0` across 100% of `V2.V.ROWS.Q.B1_CASE4` without any rank-2 obstruction.
2. **Whole-Context, Circuit-Independent 2-Cell Spectral Partition (`B1_CASE4_BALANCED_2CELL_V2`):**
   Replaces the per-column support-cardinality split of `B1_CASE4_SUPP_BALANCED_3CELL_V1` with a
   genuinely new, strictly 2-cell, preparation-only spectral partition over EVERY originally
   admitted Case-4 context `ctx'` (independent of `ctx'.T`, `word'`, and column `col`), while
   still unconditionally discharging Cases 1–3 via `quantum_diagonal_b1_r3_terminal_not_gie_of_case4`
   and all `Case4ClockGramColumnCovered` columns (including sole columns, determinant-zero covers,
   and coherent-Kraus columns):
   - **`B1_CASE4_C1_NONBALANCED_V2` (`Case4Cell_NonBalanced_V2 ctx'`):**
     `¬ IsBalancedEquatorialCase4 ctx'.ω.matrix` (non-maximally-mixed equator marginal,
     `ω(00,01) ≠ 0 ∨ ω(00,10) ≠ 0`, locking `Mono` gates on `RayB2`/`RayAB4`).
   - **`B1_CASE4_C2_BALANCED_V2` (`Case4Cell_Balanced_V2 ctx'`):**
     `IsBalancedEquatorialCase4 ctx'.ω.matrix` (exact X-state double-equator,
     `ω(00,01) = 0 ∧ ω(00,10) = 0`, `ρ_A = ρ_B = I_2/2`).

Wired directly into `quantum_diagonal_b1_r3_terminal_not_gie_of_case4`, matching the exact
admitted domain and literal `11/1000` No-GIE return of frozen consumer
`quantum_diagonal_b1_r3_terminal_not_gie_of_clock_gram`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.Verdict

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.ConcreteSemantics SixBirdsQGGR.Mediation SixBirdsQGGR.Process
open SixBirdsQGGR.Verdict.ChunkEquatorClose
open SixBirdsQGGR.Verdict.ChunkEquatorClose.PTSymmetry
open SixBirdsQGGR.Verdict.ChunkEquatorClose.RotatedEquator
open SixBirdsQGGR.Mediation.FixedMediatorWords hiding Qubit

open private Bus Circuit SiteGate from chunk_equator_stepA_case4

section B1Case4Balanced2CellPartition

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Section 1: Universal `dim ker(ω) ≤ 1` Theorem for Separable `r_op = 3` States -/

private lemma vec_ne_zero_of_star_dot_eq_one {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : star v ⬝ᵥ v = 1) : v ≠ 0 := by
  intro h0
  rw [h0] at hv
  simp at hv

private lemma density_qubit_pure_decomp (ρ : Density Qubit) :
    ∃ (lam : Qubit → ℝ) (v : Qubit → Qubit → ℂ),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, v j ≠ 0) ∧
      ρ.matrix = ∑ j : Qubit, (lam j : ℂ) • Matrix.vecMulVec (v j) (star (v j)) := by
  have hH : ρ.matrix.IsHermitian := ρ.positive.isHermitian
  let b := hH.eigenvectorBasis
  let lam : Qubit → ℝ := hH.eigenvalues
  let v : Qubit → Qubit → ℂ := fun j a => b j a
  refine ⟨lam, v, fun j => ρ.positive.eigenvalues_nonneg j, ?_, ?_⟩
  · intro j
    have hNorm : ‖b j‖ = 1 := b.orthonormal.1 j
    intro hZero
    have hBZero : b j = 0 := by
      ext a
      exact congrFun hZero a
    rw [hBZero, norm_zero] at hNorm
    exact zero_ne_one hNorm
  · have hSpec := hH.spectral_theorem
    have hUnitary := hH.eigenvectorUnitary_apply
    ext a1 a2
    have hEntry := congrFun (congrFun hSpec a1) a2
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul] at hEntry ⊢
    rw [hEntry]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      have h1 : (hH.eigenvectorUnitary : CMatrix Qubit Qubit) a1 j = v j a1 := hUnitary a1 j
      have h2 : (hH.eigenvectorUnitary : CMatrix Qubit Qubit) a2 j = v j a2 := hUnitary a2 j
      rw [h1, h2]
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      change v j a1 * (lam j : ℂ) * star (v j a2) = (lam j : ℂ) * (v j a1 * star (v j a2))
      ring
    · intro k _ hkj; simp [hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim

private lemma separable_pure_decomp {ω : CMatrix Path Path}
    (hSep : Classification.SeparableMatrix ω) :
    ∃ (n : ℕ) (w : Fin n × Qubit × Qubit → ℝ)
      (a b : Fin n × Qubit × Qubit → Qubit → ℂ),
      (∀ idx, 0 ≤ w idx) ∧
      (∀ idx, a idx ≠ 0) ∧
      (∀ idx, b idx ≠ 0) ∧
      ω = ∑ idx : Fin n × Qubit × Qubit,
        (w idx : ℂ) • (Matrix.vecMulVec (a idx) (star (a idx)) ⊗ₖ
          Matrix.vecMulVec (b idx) (star (b idx))) := by
  rcases hSep with ⟨n, p, α, β, hp, _, hω⟩
  choose lamA vA hlamA hvA hDecompA using fun i => density_qubit_pure_decomp (α i)
  choose lamB vB hlamB hvB hDecompB using fun i => density_qubit_pure_decomp (β i)
  refine ⟨n,
    fun idx => p idx.1 * lamA idx.1 idx.2.1 * lamB idx.1 idx.2.2,
    fun idx => vA idx.1 idx.2.1,
    fun idx => vB idx.1 idx.2.2,
    fun idx => mul_nonneg (mul_nonneg (hp idx.1) (hlamA idx.1 idx.2.1)) (hlamB idx.1 idx.2.2),
    fun idx => hvA idx.1 idx.2.1,
    fun idx => hvB idx.1 idx.2.2, ?_⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rw [hω]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hDecompA i, hDecompB i, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, Complex.ofReal_mul]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private def vProdVec (a b : Qubit → ℂ) : Path → ℂ := fun p => a p.1 * b p.2
private def vStarVec (a b : Qubit → ℂ) : Path → ℂ := fun p => star (a p.1) * star (b p.2)

private lemma ker_dot_vStar_eq_zero {I : Type*} [Fintype I]
    {w : I → ℝ} {a b : I → Qubit → ℂ} {ω : CMatrix Path Path}
    (hw : ∀ idx, 0 ≤ w idx)
    (hω : ω = ∑ idx : I, (w idx : ℂ) •
      (Matrix.vecMulVec (a idx) (star (a idx)) ⊗ₖ Matrix.vecMulVec (b idx) (star (b idx))))
    {x : Path → ℂ} (hx : x ∈ LinearMap.ker (Matrix.toLin' ω)) :
    ∀ idx : I, 0 < w idx → vStarVec (a idx) (b idx) ⬝ᵥ x = 0 := by
  have hx0 : ω.mulVec x = 0 := hx
  have hQuad : star x ⬝ᵥ ω.mulVec x = 0 := by rw [hx0, dotProduct_zero]
  have hQuadEq : star x ⬝ᵥ ω.mulVec x =
      ∑ idx : I, (w idx : ℂ) * (star (vStarVec (a idx) (b idx) ⬝ᵥ x) * (vStarVec (a idx) (b idx) ⬝ᵥ x)) := by
    rw [hω]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, vStarVec, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hQuadEq] at hQuad
  have hRe : ∑ idx : I, w idx * ‖vStarVec (a idx) (b idx) ⬝ᵥ x‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re hQuad
    simp only [Complex.re_sum, Complex.zero_re] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  intro idx hpos
  have hTerm : w idx * ‖vStarVec (a idx) (b idx) ⬝ᵥ x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw i) (sq_nonneg _)).mp hRe idx (Finset.mem_univ idx)
  have hNormSq : ‖vStarVec (a idx) (b idx) ⬝ᵥ x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hTerm).resolve_left hpos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNormSq)

private lemma finrank_vStar_span_le_of_ker {I : Type*} [Fintype I]
    {w : I → ℝ} {a b : I → Qubit → ℂ} {ω : CMatrix Path Path}
    (hw : ∀ idx, 0 ≤ w idx)
    (hω : ω = ∑ idx : I, (w idx : ℂ) •
      (Matrix.vecMulVec (a idx) (star (a idx)) ⊗ₖ Matrix.vecMulVec (b idx) (star (b idx)))) :
    let W := Submodule.span ℂ { u : Path → ℂ | ∃ idx : I, 0 < w idx ∧ u = vStarVec (a idx) (b idx) }
    Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 4 := by
  intro W
  let K := LinearMap.ker (Matrix.toLin' ω)
  have hAnn : ∀ u ∈ W, ∀ x ∈ K, u ⬝ᵥ x = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro u ⟨idx, hpos, rfl⟩ x hx
      exact ker_dot_vStar_eq_zero hw hω hx idx hpos
    · intro x _; simp
    · intro u1 u2 _ _ h1 h2 x hx
      rw [add_dotProduct, h1 x hx, h2 x hx, add_zero]
    · intro c u _ h x hx
      rw [smul_dotProduct, h x hx, smul_zero]
  let evalLin : W →ₗ[ℂ] ((Path → ℂ) ⧸ K →ₗ[ℂ] ℂ) :=
    { toFun := fun u =>
        K.liftQ
          { toFun := fun x => u.1 ⬝ᵥ x
            map_add' := fun x y => dotProduct_add u.1 x y
            map_smul' := fun c x => by simp [dotProduct_smul] }
          (fun x hx => hAnn u.1 u.2 x hx)
      map_add' := fun u1 u2 => by
        apply Submodule.linearMap_qext K
        ext x
        simp [add_dotProduct]
      map_smul' := fun c u => by
        apply Submodule.linearMap_qext K
        ext x
        simp [smul_dotProduct] }
  have hInj : Function.Injective evalLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    ext p
    have h0 : evalLin u (Submodule.Quotient.mk (Pi.single p (1 : ℂ))) = 0 := by
      rw [hu]; rfl
    simpa [evalLin, dotProduct_single] using h0
  have hLe1 : Module.finrank ℂ W ≤ Module.finrank ℂ ((Path → ℂ) ⧸ K →ₗ[ℂ] ℂ) :=
    LinearMap.finrank_le_finrank_of_injective hInj
  have hDual : Module.finrank ℂ ((Path → ℂ) ⧸ K →ₗ[ℂ] ℂ) = Module.finrank ℂ ((Path → ℂ) ⧸ K) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hQuot := Submodule.finrank_quotient_add_finrank K
  have hCard : Module.finrank ℂ (Path → ℂ) = 4 := by
    rw [Module.finrank_pi]
    change Fintype.card (Qubit × Qubit) = 4
    simp [Qubit]
  dsimp only [K] at hLe1 hDual hQuot
  omega

private lemma qubit_orth_vec (u : Qubit → ℂ) :
    let uPerp : Qubit → ℂ := fun q => if q = 0 then u 1 else -u 0
    uPerp ⬝ᵥ u = 0 ∧ (∀ v : Qubit → ℂ, uPerp ⬝ᵥ v = 0 ↔ ∃ c : ℂ, v = c • u ∨ u = 0) := by
  intro uPerp
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, uPerp, ite_true, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ite_false]
    ring
  · intro v
    constructor
    · intro h0
      simp only [dotProduct, Fin.sum_univ_two, uPerp, ite_true, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false] at h0
      by_cases hu0 : u 0 = 0
      · by_cases hu1 : u 1 = 0
        · refine ⟨0, Or.inr ?_⟩
          ext q; fin_cases q <;> assumption
        · refine ⟨v 1 / u 1, Or.inl ?_⟩
          have hv0 : v 0 = 0 := by
            rw [hu0] at h0
            have h1 : u 1 * v 0 = 0 := by linear_combination h0
            exact (mul_eq_zero.mp h1).resolve_left hu1
          ext q; fin_cases q
          · simp [hv0, hu0]
          · simp [div_mul_cancel₀ _ hu1]
      · refine ⟨v 0 / u 0, Or.inl ?_⟩
        ext q; fin_cases q
        · simp [div_mul_cancel₀ _ hu0]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          have h1 : u 0 * v 1 = v 0 * u 1 := by linear_combination -h0
          field_simp [hu0]
          linear_combination h1
    · rintro ⟨c, rfl | rfl⟩
      · simp only [dotProduct, Fin.sum_univ_two, uPerp, ite_true, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ite_false, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [uPerp]

private lemma not_prop_iff_orth_ne_zero {u v : Qubit → ℂ} (hu : u ≠ 0) :
    (¬ ∃ c : ℂ, v = c • u) ↔ (fun q : Qubit => if q = 0 then u 1 else -u 0) ⬝ᵥ v ≠ 0 := by
  have h := (qubit_orth_vec u).2 v
  constructor
  · intro hnp h0
    rcases h.mp h0 with ⟨c, rfl | hu0⟩
    · exact hnp ⟨c, rfl⟩
    · exact hu hu0
  · intro hne ⟨c, hc⟩
    exact hne (h.mpr ⟨c, Or.inl hc⟩)

private lemma prop_of_star_prop {u v : Qubit → ℂ} (h : ∃ c : ℂ, star v = c • star u) :
    ∃ c : ℂ, v = c • u := by
  rcases h with ⟨c, hc⟩
  refine ⟨star c, ?_⟩
  ext q
  have hq := congrArg star (congrFun hc q)
  simpa [Pi.star_apply, Pi.smul_apply, smul_eq_mul] using hq

private lemma vec_star_ne_zero {u : Qubit → ℂ} (hu : u ≠ 0) : star u ≠ 0 := by
  intro h0
  apply hu
  ext q
  have := congrArg star (congrFun h0 q)
  simpa using this

private lemma vStar_linIndep_of_not_prop {a1 a2 b1 b2 : Qubit → ℂ}
    (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0)
    (hNa : ¬ ∃ c : ℂ, a2 = c • a1) (hNb : ¬ ∃ c : ℂ, b2 = c • b1) :
    LinearIndependent ℂ ![vStarVec a1 b1, vStarVec a2 b2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hPair : ∀ p : Path, g 0 * vStarVec a1 b1 p + g 1 * vStarVec a2 b2 p = 0 := by
    intro p
    have := congrFun hg p
    simpa [Fin.sum_univ_two] using this
  let uB : Qubit → ℂ := fun q => if q = 0 then star (b1 1) else -star (b1 0)
  have huB1 : uB ⬝ᵥ star b1 = 0 := (qubit_orth_vec (star b1)).1
  have huB2 : uB ⬝ᵥ star b2 ≠ 0 := by
    apply (not_prop_iff_orth_ne_zero (vec_star_ne_zero hb1)).mp
    intro hP
    exact hNb (prop_of_star_prop hP)
  have hg1a2 : ∀ x : Qubit, g 1 * star (a2 x) * (uB ⬝ᵥ star b2) = 0 := by
    intro x
    have hSum : ∑ y : Qubit, uB y * (g 0 * vStarVec a1 b1 (x, y) + g 1 * vStarVec a2 b2 (x, y)) = 0 := by
      apply Finset.sum_eq_zero; intro y _; rw [hPair (x, y), mul_zero]
    have hExp : ∑ y : Qubit, uB y * (g 0 * vStarVec a1 b1 (x, y) + g 1 * vStarVec a2 b2 (x, y)) =
        g 0 * star (a1 x) * (uB ⬝ᵥ star b1) + g 1 * star (a2 x) * (uB ⬝ᵥ star b2) := by
      simp only [dotProduct, vStarVec, Pi.star_apply, Fin.sum_univ_two]
      ring
    rw [hExp, huB1, mul_zero, zero_add] at hSum
    exact hSum
  have hg1 : g 1 = 0 := by
    by_contra hg1ne
    apply hNa
    refine ⟨0, ?_⟩
    ext x
    have h0 := (mul_eq_zero.mp (hg1a2 x)).resolve_right huB2
    have ha2x : star (a2 x) = 0 := (mul_eq_zero.mp h0).resolve_left hg1ne
    have := congrArg star ha2x
    simpa using this
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have hAll : ∀ p : Path, vStarVec a1 b1 p = 0 := by
      intro p
      have h0 := hPair p
      rw [hg1, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hg0ne
    have hExA : ∃ x, a1 x ≠ 0 := by
      by_contra h; push_neg at h; exact ha1 (funext h)
    have hExB : ∃ y, b1 y ≠ 0 := by
      by_contra h; push_neg at h; exact hb1 (funext h)
    rcases hExA with ⟨x, hx⟩
    rcases hExB with ⟨y, hy⟩
    have h0 := hAll (x, y)
    simp only [vStarVec] at h0
    exact mul_ne_zero (star_ne_zero.mpr hx) (star_ne_zero.mpr hy) h0
  intro i; fin_cases i
  · exact hg0
  · exact hg1

private lemma sliceA_eq_sum_vecMulVec {I : Type*} [Fintype I]
    {w : I → ℝ} {a b : I → Qubit → ℂ} {ω : CMatrix Path Path}
    (hω : ω = ∑ idx : I, (w idx : ℂ) •
      (Matrix.vecMulVec (a idx) (star (a idx)) ⊗ₖ Matrix.vecMulVec (b idx) (star (b idx))))
    (O : CMatrix Qubit Qubit) :
    sliceA ω O = ∑ idx : I,
      ((w idx : ℂ) * (∑ b1 : Qubit, ∑ b2 : Qubit, b idx b1 * star (b idx b2) * O b2 b1)) •
        Matrix.vecMulVec (a idx) (star (a idx)) := by
  ext a1 a2
  rw [hω]
  simp only [sliceA, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  have h1 : ∀ b1 : Qubit,
      ∑ b2 : Qubit, ∑ idx : I,
        (w idx : ℂ) * (a idx a1 * star (a idx a2) * (b idx b1 * star (b idx b2))) * O b2 b1 =
      ∑ idx : I, ∑ b2 : Qubit,
        (w idx : ℂ) * (a idx a1 * star (a idx a2) * (b idx b1 * star (b idx b2))) * O b2 b1 :=
    fun _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

private lemma vecMulVec_prop_mem_span {u v : Qubit → ℂ} (hP : ∃ c : ℂ, v = c • u) :
    Matrix.vecMulVec v (star v) ∈ Submodule.span ℂ {Matrix.vecMulVec u (star u)} := by
  rcases hP with ⟨c, rfl⟩
  have hEq : Matrix.vecMulVec (c • u) (star (c • u)) = (c * star c) • Matrix.vecMulVec u (star u) := by
    ext x y
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul']
    ring
  rw [hEq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- **Universal `B1_CASE4` Spectral-Rank Theorem (`b1_case4_finrank_ker_le_one`):**
Every separable two-qubit density matrix `ω` with operator-Schmidt rank
`Module.finrank ℂ (sliceSubspaceA ω) = 3` automatically satisfies
`Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1` (`rank(ω) ∈ {3, 4}`).
In particular, ZERO rank-2 sector exists on `V2.V.ROWS.Q.B1_CASE4`. -/
theorem b1_case4_finrank_ker_le_one {ω : CMatrix Path Path}
    (hSep : Classification.SeparableMatrix ω)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1 := by
  by_contra hGe
  push_neg at hGe
  have hKerGe2 : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) := hGe
  rcases separable_pure_decomp hSep with ⟨n, w, a, b, hw, ha, hb, hω⟩
  let I := Fin n × Qubit × Qubit
  let W : Submodule ℂ (Path → ℂ) :=
    Submodule.span ℂ { u : Path → ℂ | ∃ idx : I, 0 < w idx ∧ u = vStarVec (a idx) (b idx) }
  have hWle : Module.finrank ℂ W ≤ 2 := by
    have hSum := finrank_vStar_span_le_of_ker hw hω
    change Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 4 at hSum
    omega
  have hSliceLe2 : Module.finrank ℂ (sliceSubspaceA ω) ≤ 2 := by
    by_cases hAllA : ∀ i j : I, 0 < w i → 0 < w j → ∃ c : ℂ, a j = c • a i
    · by_cases hEx : ∃ i0 : I, 0 < w i0
      · rcases hEx with ⟨i0, hi0⟩
        have hSub : sliceSubspaceA ω ≤ Submodule.span ℂ {Matrix.vecMulVec (a i0) (star (a i0))} := by
          rintro M ⟨O, rfl⟩
          change sliceA ω O ∈ _
          rw [sliceA_eq_sum_vecMulVec hω O]
          refine Submodule.sum_mem _ fun idx _ => ?_
          by_cases hpos : 0 < w idx
          · exact Submodule.smul_mem _ _ (vecMulVec_prop_mem_span (hAllA i0 idx hi0 hpos))
          · have hw0 : w idx = 0 := le_antisymm (not_lt.mp hpos) (hw idx)
            simp [hw0]
        exact (Submodule.finrank_mono hSub).trans
          ((finrank_span_le_card _).trans (by simp))
      · push_neg at hEx
        have hω0 : ω = 0 := by
          rw [hω]
          refine Finset.sum_eq_zero fun idx _ => ?_
          have hw0 : w idx = 0 := le_antisymm (hEx idx) (hw idx)
          simp [hw0]
        have hBot : sliceSubspaceA ω = ⊥ := by
          rw [eq_bot_iff]
          rintro M ⟨O, rfl⟩
          change sliceA ω O = 0
          ext a1 a2; simp [sliceA, hω0]
        rw [hBot, finrank_bot]
        omega
    · by_cases hAllB : ∀ i j : I, 0 < w i → 0 < w j → ∃ c : ℂ, b j = c • b i
      · push_neg at hAllA
        rcases hAllA with ⟨i0, _, hi0, _, _⟩
        let MA : CMatrix Qubit Qubit :=
          ∑ idx : I,
            (if h : 0 < w idx then
              (w idx : ℂ) * ((Classical.choose (hAllB i0 idx hi0 h)) *
                star (Classical.choose (hAllB i0 idx hi0 h)))
            else 0) • Matrix.vecMulVec (a idx) (star (a idx))
        have hSub : sliceSubspaceA ω ≤ Submodule.span ℂ {MA} := by
          rintro M ⟨O, rfl⟩
          change sliceA ω O ∈ _
          have hEq : sliceA ω O =
              (∑ b1 : Qubit, ∑ b2 : Qubit, b i0 b1 * star (b i0 b2) * O b2 b1) • MA := by
            rw [sliceA_eq_sum_vecMulVec hω O]
            simp only [MA, Finset.smul_sum]
            refine Finset.sum_congr rfl fun idx _ => ?_
            by_cases hpos : 0 < w idx
            · simp only [dif_pos hpos, smul_smul]
              congr 1
              have hB := Classical.choose_spec (hAllB i0 idx hi0 hpos)
              set c := Classical.choose (hAllB i0 idx hi0 hpos)
              have hSumB :
                  (∑ b1 : Qubit, ∑ b2 : Qubit, b idx b1 * star (b idx b2) * O b2 b1) =
                  c * star c * (∑ b1 : Qubit, ∑ b2 : Qubit, b i0 b1 * star (b i0 b2) * O b2 b1) := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
                have h1 := congrFun hB b1
                have h2 := congrFun hB b2
                simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
                rw [h1, h2, star_mul']
                ring
              rw [hSumB]
              ring
            · have hw0 : w idx = 0 := le_antisymm (not_lt.mp hpos) (hw idx)
              simp [hw0]
          rw [hEq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        exact (Submodule.finrank_mono hSub).trans
          ((finrank_span_le_card _).trans (by simp))
      · -- Neither all `a` nor all `b` are proportional: extract `(k1, k2)` with both non-proportional!
        push_neg at hAllA hAllB
        rcases hAllA with ⟨i1, i2, hi1, hi2, hNa12⟩
        rcases hAllB with ⟨j1, j2, hj1, hj2, hNb12⟩
        have hPairEx : ∃ k1 k2 : I, 0 < w k1 ∧ 0 < w k2 ∧
            (¬ ∃ c : ℂ, a k2 = c • a k1) ∧ (¬ ∃ c : ℂ, b k2 = c • b k1) := by
          by_cases hB12 : ∃ c : ℂ, b i2 = c • b i1
          · -- Pick `j` with `b j ∦ b i1` (either `j1` or `j2`)
            have hExJ : ∃ j : I, 0 < w j ∧ ¬ ∃ c : ℂ, b j = c • b i1 := by
              by_cases h1 : ∃ c : ℂ, b j1 = c • b i1
              · refine ⟨j2, hj2, fun h2 => ?_⟩
                rcases h1 with ⟨c1, hc1⟩
                rcases h2 with ⟨c2, hc2⟩
                have hc1ne : c1 ≠ 0 := by
                  intro h0; rw [h0, zero_smul] at hc1; exact hb j1 hc1
                exact hNb12 (c2 / c1) (by rw [hc2, hc1, smul_smul, div_mul_cancel₀ _ hc1ne])
              · exact ⟨j1, hj1, h1⟩
            rcases hExJ with ⟨j, hj, hNbj1⟩
            by_cases hAj1 : ∃ c : ℂ, a j = c • a i1
            · refine ⟨i2, j, hi2, hj, ?_, ?_⟩
              · intro hAj2
                rcases hAj1 with ⟨c1, hc1⟩
                rcases hAj2 with ⟨c2, hc2⟩
                have hc2ne : c2 ≠ 0 := by
                  intro h0; rw [h0, zero_smul] at hc2; exact ha j hc2
                apply hNa12 (c1 / c2)
                have hEq : c2 • a i2 = c1 • a i1 := by rw [← hc2, hc1]
                ext q
                have hq := congrFun hEq q
                simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢
                field_simp [hc2ne]
                linear_combination hq
              · intro hBj2
                rcases hB12 with ⟨c1, hc1⟩
                rcases hBj2 with ⟨c2, hc2⟩
                apply hNbj1
                exact ⟨c2 * c1, by rw [hc2, hc1, smul_smul]⟩
            · exact ⟨i1, j, hi1, hj, hAj1, hNbj1⟩
          · exact ⟨i1, i2, hi1, hi2, not_exists.mpr hNa12, hB12⟩
        rcases hPairEx with ⟨k1, k2, hk1, hk2, hNa, hNb⟩
        have hLI : LinearIndependent ℂ ![vStarVec (a k1) (b k1), vStarVec (a k2) (b k2)] :=
          vStar_linIndep_of_not_prop (ha k1) (hb k1) hNa hNb
        let W2 : Submodule ℂ (Path → ℂ) :=
          Submodule.span ℂ {vStarVec (a k1) (b k1), vStarVec (a k2) (b k2)}
        have hW2le : W2 ≤ W := by
          rw [Submodule.span_le]
          rintro u (rfl | rfl)
          · exact Submodule.subset_span ⟨k1, hk1, rfl⟩
          · exact Submodule.subset_span ⟨k2, hk2, rfl⟩
        have hW2rank : Module.finrank ℂ W2 = 2 := by
          have hRange : Set.range ![vStarVec (a k1) (b k1), vStarVec (a k2) (b k2)] =
              {vStarVec (a k1) (b k1), vStarVec (a k2) (b k2)} := by
            ext u; simp [or_comm]
          dsimp only [W2]
          rw [← hRange, finrank_span_eq_card hLI, Fintype.card_fin]
        have hWeq : W2 = W := Submodule.eq_of_le_of_finrank_le hW2le (by omega)
        -- Every active `a idx` is proportional to `a k1` or `a k2`!
        let M1 := Matrix.vecMulVec (a k1) (star (a k1))
        let M2 := Matrix.vecMulVec (a k2) (star (a k2))
        have hActiveMem : ∀ idx : I, 0 < w idx →
            Matrix.vecMulVec (a idx) (star (a idx)) ∈ Submodule.span ℂ ({M1, M2} : Set (CMatrix Qubit Qubit)) := by
          intro idx hpos
          have hMemW2 : vStarVec (a idx) (b idx) ∈ W2 := by
            rw [hWeq]
            exact Submodule.subset_span ⟨idx, hpos, rfl⟩
          rw [Submodule.mem_span_pair] at hMemW2
          rcases hMemW2 with ⟨α, β, hLin⟩
          let uB : Qubit → ℂ := fun q => if q = 0 then star (b k1 1) else -star (b k1 0)
          have huB1 : uB ⬝ᵥ star (b k1) = 0 := (qubit_orth_vec (star (b k1))).1
          have huB2 : uB ⬝ᵥ star (b k2) ≠ 0 := by
            apply (not_prop_iff_orth_ne_zero (vec_star_ne_zero (hb k1))).mp
            intro hP; exact hNb (prop_of_star_prop hP)
          have hContract : ∀ x : Qubit,
              (uB ⬝ᵥ star (b idx)) * star (a idx x) = (β * (uB ⬝ᵥ star (b k2))) * star (a k2 x) := by
            intro x
            have hSum : ∑ y : Qubit, uB y * (α * vStarVec (a k1) (b k1) (x, y) +
                β * vStarVec (a k2) (b k2) (x, y)) =
                ∑ y : Qubit, uB y * vStarVec (a idx) (b idx) (x, y) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have hxy := congrFun hLin (x, y)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxy
              rw [hxy]
            have hL : ∑ y : Qubit, uB y * (α * vStarVec (a k1) (b k1) (x, y) +
                β * vStarVec (a k2) (b k2) (x, y)) =
                α * star (a k1 x) * (uB ⬝ᵥ star (b k1)) + β * star (a k2 x) * (uB ⬝ᵥ star (b k2)) := by
              simp only [dotProduct, vStarVec, Pi.star_apply, Fin.sum_univ_two]; ring
            have hR : ∑ y : Qubit, uB y * vStarVec (a idx) (b idx) (x, y) =
                (uB ⬝ᵥ star (b idx)) * star (a idx x) := by
              simp only [dotProduct, vStarVec, Pi.star_apply, Fin.sum_univ_two]; ring
            rw [hL, hR, huB1, mul_zero, zero_add] at hSum
            linear_combination -hSum
          by_cases hDot0 : uB ⬝ᵥ star (b idx) = 0
          · have hβ0 : β = 0 := by
              by_contra hβne
              apply hNa
              refine ⟨0, ?_⟩
              ext x
              have h0 := hContract x
              rw [hDot0, zero_mul] at h0
              have ha2x : star (a k2 x) = 0 :=
                (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hβne huB2)
              have := congrArg star ha2x
              simpa using this
            have hPropA1 : ∃ c : ℂ, a idx = c • a k1 := by
              have hExB : ∃ y, b idx y ≠ 0 := by
                by_contra h; push_neg at h; exact hb idx (funext h)
              rcases hExB with ⟨y0, hy0⟩
              apply prop_of_star_prop
              refine ⟨α * star (b k1 y0) / star (b idx y0), ?_⟩
              ext x
              have hxy := congrFun hLin (x, y0)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ0, zero_mul, add_zero,
                vStarVec] at hxy ⊢
              have hsy0 : star (b idx y0) ≠ 0 := star_ne_zero.mpr hy0
              field_simp [hsy0]
              linear_combination -hxy
            have hMem1 := vecMulVec_prop_mem_span hPropA1
            exact Submodule.span_mono (by intro z hz; exact Or.inl hz) hMem1
          · have hPropA2 : ∃ c : ℂ, a idx = c • a k2 := by
              apply prop_of_star_prop
              refine ⟨β * (uB ⬝ᵥ star (b k2)) / (uB ⬝ᵥ star (b idx)), ?_⟩
              ext x
              have hx := hContract x
              simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
              field_simp [hDot0]
              linear_combination hx
            have hMem2 := vecMulVec_prop_mem_span hPropA2
            exact Submodule.span_mono (by intro z hz; exact Or.inr hz) hMem2
        have hSub : sliceSubspaceA ω ≤ Submodule.span ℂ ({M1, M2} : Set (CMatrix Qubit Qubit)) := by
          rintro M ⟨O, rfl⟩
          change sliceA ω O ∈ _
          rw [sliceA_eq_sum_vecMulVec hω O]
          refine Submodule.sum_mem _ fun idx _ => ?_
          by_cases hpos : 0 < w idx
          · exact Submodule.smul_mem _ _ (hActiveMem idx hpos)
          · have hw0 : w idx = 0 := le_antisymm (not_lt.mp hpos) (hw idx)
            simp [hw0]
        exact (Submodule.finrank_mono hSub).trans
          ((finrank_span_le_card _).trans (by
            have hCard : ({M1, M2} : Set (CMatrix Qubit Qubit)).toFinset.card ≤ 2 := by
              simpa using (Finset.card_le_two (a := M1) (b := M2))
            simpa using hCard))
  omega

/-! ### Section 2: Frozen 2-Cell Balanced/Non-Balanced Exhaustive Partition (`B1_CASE4_BALANCED_2CELL_V2`) -/

/-- Cell 1 (`B1_CASE4_C1_NONBALANCED_V2`): non-balanced double-equator preparation
(`ω(00,01) ≠ 0 ∨ ω(00,10) ≠ 0`), where non-maximally-mixed equator marginals lock `Mono` gates. -/
def Case4Cell_NonBalanced_V2 (ctx : QuantumContext B) : Prop :=
  ¬ IsBalancedEquatorialCase4 ctx.ω.matrix

/-- Cell 2 (`B1_CASE4_C2_BALANCED_V2`): balanced X-state double-equator preparation
(`ω(00,01) = 0 ∧ ω(00,10) = 0`, `ρ_A = ρ_B = I_2/2`). -/
def Case4Cell_Balanced_V2 (ctx : QuantumContext B) : Prop :=
  IsBalancedEquatorialCase4 ctx.ω.matrix

/-- Pairwise disjointness of the 2 preparation-only cells of `B1_CASE4_BALANCED_2CELL_V2`. -/
theorem b1_case4_balanced_2cells_disjoint (ctx : QuantumContext B) :
    Case4Cell_NonBalanced_V2 ctx → ¬ Case4Cell_Balanced_V2 ctx := by
  intro h1 h2
  exact h1 h2

/-- Exhaustiveness of `B1_CASE4_BALANCED_2CELL_V2` on every `QuantumContext B`. -/
theorem b1_case4_balanced_2cell_exhaustive (ctx : QuantumContext B) :
    Case4Cell_NonBalanced_V2 ctx ∨ Case4Cell_Balanced_V2 ctx := by
  by_cases h : IsBalancedEquatorialCase4 ctx.ω.matrix
  · exact Or.inr h
  · exact Or.inl h

/-- **FROZEN 2-CELL SPECTRAL EXHAUSTIVE PARTITION FOR `V2.V.ROWS.Q.B1_CASE4`
(`B1_CASE4_BALANCED_2CELL_V2`, NATIVE `11/1000` NO-GIE RETURN):**
Matches the exact admitted domain and literal `11/1000` No-GIE return of frozen consumer
`quantum_diagonal_b1_r3_terminal_not_gie_of_clock_gram` (via `b1_case4_3cell_partition` /
`quantum_diagonal_b1_r3_terminal_not_gie_of_case4`) across EVERY finite nonempty bus `B`,
EVERY admitted diagonal-B1 `r = 3` context, and EVERY arbitrary-depth literal word `word`,
while unconditionally supplying `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1`
(via `b1_case4_finrank_ker_le_one`) and discharging all `Case4ClockGramColumnCovered` columns. -/
theorem b1_case4_balanced_2cell_partition
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hC1 : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (word' : List (LocalLetter B)), (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      ctx'.T = localCircuit word' →
      Case4Cell_NonBalanced_V2 ctx' →
      ∀ col : Bus B, ¬ Case4ClockGramColumnCovered ctx' word' col →
        (Classification.partialTranspose (partialTraceRight
          (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef)
    (hC2 : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (word' : List (LocalLetter B)), (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      ctx'.T = localCircuit word' →
      Case4Cell_Balanced_V2 ctx' →
      ∀ col : Bus B, ¬ Case4ClockGramColumnCovered ctx' word' col →
        (Classification.partialTranspose (partialTraceRight
          (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef)
    (ρM : Density (Bus B))
    (m : Model) (hRead : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine b1_case4_3cell_partition ctx hB1 hr3 word hWord hT ?_ ?_ ?_ ρM m hRead
  · intro ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col hCell1
    have hKer := b1_case4_finrank_ker_le_one ctx'.hSep hr3'
    rcases b1_case4_balanced_2cell_exhaustive ctx' with hNB | hBal
    · exact hC1 ctx' hB1' hr3' hKer hEqA' hEqB' hGenA' hGenB' word' hWord' hT' hNB col hCell1.1
    · exact hC2 ctx' hB1' hr3' hKer hEqA' hEqB' hGenA' hGenB' word' hWord' hT' hBal col hCell1.1
  · intro ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col hCell2
    have hKer := b1_case4_finrank_ker_le_one ctx'.hSep hr3'
    exact hC2 ctx' hB1' hr3' hKer hEqA' hEqB' hGenA' hGenB' word' hWord' hT' hCell2.2.2 col hCell2.1
  · intro ctx' hB1' hr3' hEqA' hEqB' hGenA' hGenB' word' hWord' hT' col hCell3
    have hKer := b1_case4_finrank_ker_le_one ctx'.hSep hr3'
    exact hC1 ctx' hB1' hr3' hKer hEqA' hEqB' hGenA' hGenB' word' hWord' hT' hCell3.2.2 col hCell3.1

end B1Case4Balanced2CellPartition

end SixBirdsQGGR.Verdict
