import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAOpRank4Close

/-!
# Cell 2 (`IGGI_A_C2_OPRANK_LE3_V2`, `r_op ≤ 3`) Universal Laws, Lemma E+ PPT,
# All-`r_op` Subbranch B1 Exclusion, Clocked Slice Lifting, & `r_op = 1` / `r_op = 3` Structural Theorems

Strictly additive, self-contained repository Lean 4 module (ZERO `/scratch/` imports, ZERO edits
to ANY frozen file, ZERO edits to `NoCrossOpRankLe3Close.lean`) advancing the sole remaining open
cell `IGGI_A_C2_OPRANK_LE3_V2` of `V2.V.ROWS.Q.2.IGGI_A` under `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`
(arbitrary cross-order `H` admitted; zero `hNoCross` assumption!):

1. **Section 1 (Lemma E+ & Basis-Commuting PPT Closures — ALL `r_op ≤ 3`):**
   - `iggi_a_lemmaE_plus_ppt_A` / `iggi_a_lemmaE_plus_ppt_B`: every two-qubit PSD matrix `σ`
     admitting a nonzero Hermitian Alice- or Bob-annihilator (`∀ b₁ b₂, Tr(N * siteASlice σ b₁ b₂) = 0`)
     is unconditionally PPT (`(Classification.partialTranspose σ).PosSemidef`).
   - `iggi_a_le3_comm_blockDiag_ppt`: whenever a non-scalar Hermitian `N : QMat` commutes with
     `ctx.ω.matrix` on Alice (e.g. `N = ρ_A` for every `r_op = 1` or classical-classical `r_op = 2`
     state) and every `.siteA` letter commutes with `N ⊗ₖ 1` (with COMPLETELY ARBITRARY `.siteB`
     letters and mediator state `ρ`!), `terminalMatter ctx ρ.matrix` is unconditionally PPT!
2. **Section 2 (Unconditional All-`r_op` `hCmpFull` Laws & Subbranch B1 Exclusion):**
   - `iggi_a_H_eq_zero_of_f_ne`: from `hCmpFull` + `hkFull` alone (zero `r_op` or `hNoCross`
     assumption), `f m₁ ≠ f m₂ → H m₁ m₂ = 0` (in particular `H (0, b) (1, b) = 0` for all `b`).
   - `iggi_a_singleEdge_sameOrder_noInact_false` & `iggi_a_singleEdge_noInact_false`: for ALL
     `r_op ∈ {1, 2, 3, 4}` and BOTH same-order (`u.1 = v.1`) AND cross-order (`u.1 ≠ v.1`)
     single-edge `H`, if no letter of `wordLetters` maps any inactive `a ∉ {u, v}` into `{u, v}`,
     then `False`!
   - `iggi_a_scalarK_f_nonconst_on_S0`: whenever `Ktilde * ω = ω ∨ Ktilde * ω = -ω` (in particular
     for EVERY pure product state `r_op = 1`), `f` must be non-constant on `S₀`.
3. **Section 3 (Order-Graded Clocked Slice Lifting & `r_op = 3` Dichotomy — ZERO `hNoCross`):**
   - `clockedSliceSpanA`, `HasClockedFullSliceA / B`, `clockedSliceSpanA_siteA_orderPure_ann`,
     `clockedFullSlice_nonedge_colVec_orth_A / B`, `oprank3_annihilator_det_ne_zero`,
     `oprank3_non_traceless_cross_full`, `oprank3_clock_span_dichotomy`, and
     `scalar_of_commute_siteA_oprank3`.
4. **Section 4 (Unconditional `r_op = 1` Product-State Structural Laws — ZERO `hNoCross`):**
   - `iggi_a_oprank1_not_commute_relClockA / B`, `iggi_a_oprank1_marginals_nonscalar`,
     `iggi_a_oprank1_orderResolved_siteA / B_ann`, and `iggi_a_oprank1_cross_clock_not_commute_rhoA`.
5. **Section 5 (Consumer Adapters into Frozen `iggi_a_v2_1cell_remaining`):**
   - Short-name `< 55`-char top-level exports wired directly into frozen
     `SixBirdsQGGR.Verdict.iggi_a_v2_1cell_remaining` → `iggi_a_oprank_2cell_partition` →
     `quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open NoCrossOpRank4Close
open IGGIAOpRank4Close

namespace IGGIAOpRankLe3Close

abbrev QMat := CMatrix Qubit Qubit
abbrev Matter := CMatrix Path Path
abbrev BusLabel (B : Type) := Qubit × B
abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

/-! ## Section 1: Lemma E+ & Basis-Commuting PPT Closures (ALL `r_op ≤ 3`) -/

section LemmaEPlus

/-- Partial transpose on Alice (`A`-block transpose): `partialTransposeA M (a₁, b₁) (a₂, b₂) = M (a₂, b₁) (a₁, b₂)`. -/
def partialTransposeA (M : Matter) : Matter :=
  fun p q => M (q.1, p.2) (p.1, q.2)

private lemma partialTranspose_eq_transpose_partialTransposeA (M : Matter) :
    Classification.partialTranspose M = (partialTransposeA M)ᵀ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rfl

private lemma partialTransposeA_comm_right_unitary (U : QMat) (M : Matter) :
    partialTransposeA (((1 : QMat) ⊗ₖ Uᴴ) * M * ((1 : QMat) ⊗ₖ U)) =
      ((1 : QMat) ⊗ₖ Uᴴ) * partialTransposeA M * ((1 : QMat) ⊗ₖ U) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTransposeA, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  trans ∑ y : Qubit, (∑ k : Qubit, star (U k b₁) * M (a₂, k) (a₁, y)) * U y b₂
  · rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.sum_eq_single a₂]
      · simp only [↓reduceIte, one_mul]
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [hc]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  · symm
    rw [Finset.sum_eq_single a₂]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte, one_mul]
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [hc]
    · intro hm; exact (hm (Finset.mem_univ a₂)).elim

private lemma partialTranspose_comm_left_unitary (U : QMat) (M : Matter) :
    Classification.partialTranspose ((Uᴴ ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))) =
      (Uᴴ ⊗ₖ (1 : QMat)) * Classification.partialTranspose M * (U ⊗ₖ (1 : QMat)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hL (c d : Qubit) :
      (∑ x : Qubit, ∑ y : Qubit, (star (U x a₁) * if d = y then (1 : ℂ) else 0) * M (x, y) (c, b₁)) =
      ∑ x : Qubit, star (U x a₁) * M (x, d) (c, b₁) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single d]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ d)).elim
  have hL' (c d : Qubit) :
      (∑ x : Qubit, ∑ y : Qubit, (star (U x a₁) * if b₁ = y then (1 : ℂ) else 0) * M (x, d) (c, y)) =
      ∑ x : Qubit, star (U x a₁) * M (x, d) (c, b₁) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  trans ∑ c : Qubit, (∑ x : Qubit, star (U x a₁) * M (x, b₂) (c, b₁)) * U c a₂
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b₁]
    · rw [hL c b₂]; simp
    · intro d _ hd; simp [hd]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  · symm
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b₂]
    · rw [hL' c b₂]; simp
    · intro d _ hd; simp [hd]
    · intro hm; exact (hm (Finset.mem_univ b₂)).elim

private lemma psd_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) (i : ι) :
    0 ≤ (M i i).re ∧ (M i i).im = 0 := by
  have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single i 1)
  have hVal : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single i 1) = M i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hVal, Complex.le_def] at hge
  exact ⟨hge.1, hge.2.symm⟩

private lemma psd_offdiag_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) (i j : ι) (hi : M i i = 0) : M i j = 0 := by
  have hHerm := hM.isHermitian
  have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2
  by_contra hne
  have hij : i ≠ j := by rintro rfl; exact hne hi
  have hMji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq j) i).symm
  have hns_pos : 0 < Complex.normSq (M i j) := Complex.normSq_pos.mpr hne
  let t : ℝ := (|((M j j).re)| + 1) / Complex.normSq (M i j) + 1
  let c : ℂ := -(M i j)
  let v : ι → ℂ := fun k => if k = i then (t : ℂ) * c else if k = j then 1 else 0
  have hVal : star v ⬝ᵥ M.mulVec v =
      (t : ℂ) * star c * M i j + (t : ℂ) * c * M j i + M j j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
    have hInner (k : ι) :
        (∑ l : ι, M k l * (if l = i then (t : ℂ) * c else if l = j then 1 else 0)) =
        M k i * ((t : ℂ) * c) + M k j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))]
      · rw [Finset.sum_pair hij]; simp [Ne.symm hij]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl.1, hl.2]
    simp_rw [hInner]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι))]
    · rw [Finset.sum_pair hij]
      simp only [↓reduceIte, Ne.symm hij, hi, zero_mul, zero_add, star_mul',
        Complex.star_def, Complex.conj_ofReal, star_one, one_mul]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  have hge := hQuad v
  rw [hVal] at hge
  have hRe : (star v ⬝ᵥ M.mulVec v).re = -2 * t * Complex.normSq (M i j) + (M j j).re := by
    rw [hVal, hMji]
    have h1 : star c * M i j = -(Complex.normSq (M i j) : ℂ) := by
      simp only [c, star_neg, neg_mul, Complex.star_def]
      rw [mul_comm, Complex.mul_conj]
    have h2 : c * star (M i j) = -(Complex.normSq (M i j) : ℂ) := by
      simp only [c, neg_mul, Complex.star_def, Complex.mul_conj]
    have hEq : (t : ℂ) * star c * M i j + (t : ℂ) * c * star (M i j) + M j j =
        ((-2 * t * Complex.normSq (M i j) : ℝ) : ℂ) + M j j := by
      rw [mul_assoc, h1, mul_assoc, h2]
      push_cast; ring
    rw [hEq, Complex.add_re, Complex.ofReal_re]
  have hNonneg : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := by
    rw [Complex.le_def] at hge; simpa [hVal] using hge.1
  rw [hRe] at hNonneg
  have ht_mul : t * Complex.normSq (M i j) = |((M j j).re)| + 1 + Complex.normSq (M i j) := by
    dsimp only [t]; field_simp [hns_pos.ne']
  have hMul : -2 * t * Complex.normSq (M i j) = -2 * (t * Complex.normSq (M i j)) := by ring
  have hAbs : (M j j).re ≤ |((M j j).re)| := le_abs_self _
  have hAbs0 : 0 ≤ |((M j j).re)| := abs_nonneg _
  linarith

/-- Core 2×2 block-norm symmetry (`‖K‖ ≤ √c ⇒ ‖Kᴴ‖ ≤ √c`) via Cauchy–Schwarz:
if `[[1, K], [Kᴴ, c • 1]]` is PSD (with `c > 0`), then `[[1, Kᴴ], [K, c • 1]]` is also PSD! -/
private lemma block_norm_adjoint_psd (K : QMat) (c : ℝ) (hc : 0 < c)
    (hPSD : Matrix.PosSemidef ((fun p q : Path =>
      if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
      else if p.1 = 0 ∧ q.1 = 1 then K p.2 q.2
      else if p.1 = 1 ∧ q.1 = 0 then Kᴴ p.2 q.2
      else (c : ℂ) * (1 : QMat) p.2 q.2) : Matter)) :
    Matrix.PosSemidef ((fun p q : Path =>
      if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
      else if p.1 = 0 ∧ q.1 = 1 then Kᴴ p.2 q.2
      else if p.1 = 1 ∧ q.1 = 0 then K p.2 q.2
      else (c : ℂ) * (1 : QMat) p.2 q.2) : Matter) := by
  let M1 : Matter := fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
    else if p.1 = 0 ∧ q.1 = 1 then K p.2 q.2
    else if p.1 = 1 ∧ q.1 = 0 then Kᴴ p.2 q.2
    else (c : ℂ) * (1 : QMat) p.2 q.2
  let M2 : Matter := fun p q =>
    if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
    else if p.1 = 0 ∧ q.1 = 1 then Kᴴ p.2 q.2
    else if p.1 = 1 ∧ q.1 = 0 then K p.2 q.2
    else (c : ℂ) * (1 : QMat) p.2 q.2
  change M1.PosSemidef at hPSD
  change M2.PosSemidef
  let normSqVec : (Qubit → ℂ) → ℝ := fun x => ∑ i : Qubit, Complex.normSq (x i)
  have hDotSelf (x : Qubit → ℂ) : (star x ⬝ᵥ x) = (normSqVec x : ℂ) := by
    simp only [dotProduct, Pi.star_apply, normSqVec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hNorm_nonneg (x : Qubit → ℂ) : 0 ≤ normSqVec x :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hK_bound : ∀ x : Qubit → ℂ, normSqVec (K.mulVec x) ≤ c * normSqVec x := by
    intro x
    let u : Qubit → ℂ := -(K.mulVec x)
    let w : Path → ℂ := fun p => if p.1 = 0 then u p.2 else x p.2
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 w
    have hEval : star w ⬝ᵥ M1.mulVec w =
        ((c * normSqVec x - normSqVec (K.mulVec x) : ℝ) : ℂ) := by
      have hQuad (a b : Qubit → ℂ) :
          let z : Path → ℂ := fun p => if p.1 = 0 then a p.2 else b p.2
          star z ⬝ᵥ M1.mulVec z =
          (star a ⬝ᵥ a) + (star a ⬝ᵥ K.mulVec b) + (star b ⬝ᵥ Kᴴ.mulVec a) +
            (c : ℂ) * (star b ⬝ᵥ b) := by
        intro z
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, z, M1,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
          Matrix.one_apply]
        simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, and_true,
          ↓reduceIte]
        ring
      rw [hQuad u x]
      have hAdj : star x ⬝ᵥ Kᴴ.mulVec u = star (K.mulVec x) ⬝ᵥ u := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hu1 : star u ⬝ᵥ u = (normSqVec (K.mulVec x) : ℂ) := by
        have h1 : star u ⬝ᵥ u = star (K.mulVec x) ⬝ᵥ K.mulVec x := by simp [u, dotProduct]
        rw [h1, hDotSelf]
      have hu2 : star u ⬝ᵥ K.mulVec x = -(normSqVec (K.mulVec x) : ℂ) := by
        have h1 : star u ⬝ᵥ K.mulVec x = -(star (K.mulVec x) ⬝ᵥ K.mulVec x) := by simp [u, dotProduct]
        rw [h1, hDotSelf]
      have hu3 : star x ⬝ᵥ Kᴴ.mulVec u = -(normSqVec (K.mulVec x) : ℂ) := by
        rw [hAdj]
        have h1 : star (K.mulVec x) ⬝ᵥ u = -(star (K.mulVec x) ⬝ᵥ K.mulVec x) := by simp [u, dotProduct]
        rw [h1, hDotSelf]
      rw [hu1, hu2, hu3, hDotSelf]
      push_cast; ring
    rw [hEval, Complex.le_def] at hge
    have h1 : 0 ≤ c * normSqVec x - normSqVec (K.mulVec x) := by simpa using hge.1
    linarith
  have hCS (a b : Qubit → ℂ) : Complex.normSq (star a ⬝ᵥ b) ≤ normSqVec a * normSqVec b := by
    have hDiff : normSqVec a * normSqVec b - Complex.normSq (star a ⬝ᵥ b) =
        Complex.normSq (a 0 * b 1 - a 1 * b 0) := by
      simp only [normSqVec, dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.normSq_apply,
        Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h0 : 0 ≤ Complex.normSq (a 0 * b 1 - a 1 * b 0) := Complex.normSq_nonneg _
    linarith
  have hKh_bound : ∀ y : Qubit → ℂ, normSqVec (Kᴴ.mulVec y) ≤ c * normSqVec y := by
    intro y
    let x : Qubit → ℂ := Kᴴ.mulVec y
    by_cases hx0 : normSqVec x = 0
    · rw [hx0]; exact mul_nonneg hc.le (hNorm_nonneg y)
    · have hx_pos : 0 < normSqVec x := lt_of_le_of_ne (hNorm_nonneg x) (Ne.symm hx0)
      have hEq : star y ⬝ᵥ K.mulVec x = (normSqVec x : ℂ) := by
        have h1 : star y ⬝ᵥ K.mulVec x = star (Kᴴ.mulVec y) ⬝ᵥ x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; exact hDotSelf x
      have hSq : (normSqVec x) ^ 2 ≤ normSqVec y * (c * normSqVec x) := by
        calc (normSqVec x) ^ 2
            = Complex.normSq (normSqVec x : ℂ) := by simp [Complex.normSq_ofReal, sq]
          _ = Complex.normSq (star y ⬝ᵥ K.mulVec x) := by rw [hEq]
          _ ≤ normSqVec y * normSqVec (K.mulVec x) := hCS y (K.mulVec x)
          _ ≤ normSqVec y * (c * normSqVec x) :=
              mul_le_mul_of_nonneg_left (hK_bound x) (hNorm_nonneg y)
      nlinarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases a₂
    · simp [M2, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    · simp [M2, Matrix.conjTranspose_apply]
    · simp [M2, Matrix.conjTranspose_apply]
    · by_cases hb : b₁ = b₂ <;> simp [M2, Matrix.conjTranspose_apply, Matrix.one_apply, hb, eq_comm]
  · let a : Qubit → ℂ := fun b => w (0, b)
    let b : Qubit → ℂ := fun q => w (1, q)
    have hQuad : star w ⬝ᵥ M2.mulVec w =
        (normSqVec a : ℂ) + (star a ⬝ᵥ Kᴴ.mulVec b) + star (star a ⬝ᵥ Kᴴ.mulVec b) +
          (c : ℂ) * (normSqVec b : ℂ) := by
      have hAdj : star b ⬝ᵥ K.mulVec a = star (star a ⬝ᵥ Kᴴ.mulVec b) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← hAdj, ← hDotSelf a, ← hDotSelf b]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, a, b, M2,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        Matrix.one_apply]
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, and_true,
        ↓reduceIte]
      ring
    rw [hQuad]
    let z : ℂ := star a ⬝ᵥ Kᴴ.mulVec b
    have hIm : ((normSqVec a : ℂ) + z + star z + (c : ℂ) * (normSqVec b : ℂ)).im = 0 := by
      simp
    have hRe_eq : ((normSqVec a : ℂ) + z + star z + (c : ℂ) * (normSqVec b : ℂ)).re =
        normSqVec a + 2 * z.re + c * normSqVec b := by
      simp; ring
    rw [Complex.le_def]
    refine ⟨?_, hIm.symm⟩
    rw [Complex.zero_re, hRe_eq]
    have hz_sq : z.re ^ 2 ≤ normSqVec a * (c * normSqVec b) := by
      calc z.re ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by nlinarith
        _ = Complex.normSq z := by simp [Complex.normSq_apply, sq]
        _ ≤ normSqVec a * normSqVec (Kᴴ.mulVec b) := hCS a (Kᴴ.mulVec b)
        _ ≤ normSqVec a * (c * normSqVec b) :=
            mul_le_mul_of_nonneg_left (hKh_bound b) (hNorm_nonneg a)
    have hA_nn := hNorm_nonneg a
    have hB_nn := hNorm_nonneg b
    have hAMGM : (Real.sqrt (normSqVec a) - Real.sqrt (c * normSqVec b)) ^ 2 ≥ 0 := sq_nonneg _
    have hProd : 2 * Real.sqrt (normSqVec a) * Real.sqrt (c * normSqVec b) ≤ normSqVec a + c * normSqVec b := by
      have h1 : Real.sqrt (normSqVec a) ^ 2 = normSqVec a := Real.sq_sqrt hA_nn
      have h2 : Real.sqrt (c * normSqVec b) ^ 2 = c * normSqVec b := Real.sq_sqrt (mul_nonneg hc.le hB_nn)
      nlinarith
    have hz_abs : -z.re ≤ Real.sqrt (normSqVec a) * Real.sqrt (c * normSqVec b) := by
      rw [← Real.sqrt_mul hA_nn]
      calc -z.re ≤ |z.re| := neg_le_abs _
        _ = Real.sqrt (z.re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (normSqVec a * (c * normSqVec b)) := Real.sqrt_le_sqrt hz_sq
    linarith

/-- **LEMMA E+ (ALICE ANNIHILATOR ⇒ PPT, UNCONDITIONAL FOR ALL TWO-QUBIT PSD MATRICES):**
Every two-qubit PSD matrix `σ : CMatrix Path Path` admitting a nonzero Hermitian Alice-annihilator
`N : QMat` (`∀ b₁ b₂, (N * siteASlice σ b₁ b₂).trace = 0`) is unconditionally PPT! -/
theorem iggi_a_lemmaE_plus_ppt_A (σ : Matter) (hσ : σ.PosSemidef)
    (N : QMat) (hNh : N.IsHermitian) (hN_ne : N ≠ 0)
    (hAnn : ∀ b₁ b₂ : Qubit, (N * siteASlice σ b₁ b₂).trace = 0) :
    (Classification.partialTranspose σ).PosSemidef := by
  let U : QMat := (hNh.eigenvectorUnitary : QMat)
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hNh.eigenvectorUnitary.property
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hNh.eigenvectorUnitary.property
  let lam : Qubit → ℝ := hNh.eigenvalues
  have hN_eq : N = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    ext i j
    have h1 := congrFun (congrFun hNh.spectral_theorem i) j
    simpa [U, lam, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1
  have hLam_ne : lam 0 ≠ 0 ∨ lam 1 ≠ 0 := by
    by_contra h0; push_neg at h0
    apply hN_ne; rw [hN_eq]
    have hD0 : Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  let τ : Matter := (Uᴴ ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat))
  have hτ_psd : τ.PosSemidef := by
    have hAdj : (Uᴴ ⊗ₖ (1 : QMat))ᴴ = U ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    rw [show τ = (Uᴴ ⊗ₖ (1 : QMat)) * σ * (Uᴴ ⊗ₖ (1 : QMat))ᴴ by rw [hAdj]]
    exact hσ.mul_mul_conjTranspose_same _
  have hAnn_τ : ∀ b₁ b₂ : Qubit, (lam 0 : ℂ) * τ (0, b₁) (0, b₂) + (lam 1 : ℂ) * τ (1, b₁) (1, b₂) = 0 := by
    intro b₁ b₂
    have hS : siteASlice τ b₁ b₂ = Uᴴ * siteASlice σ b₁ b₂ * U := by
      ext a₁ a₂
      simp only [siteASlice, τ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, mul_one]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro d _ hd; simp [hd]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    have hTr0 : (Matrix.diagonal (fun i => (lam i : ℂ)) * siteASlice τ b₁ b₂).trace = 0 := by
      rw [hS]
      calc (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice σ b₁ b₂ * U)).trace
          = ((Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice σ b₁ b₂)) * U).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice σ b₁ b₂))).trace :=
            Matrix.trace_mul_comm _ U
        _ = ((U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * siteASlice σ b₁ b₂).trace := by
            simp only [Matrix.mul_assoc]
        _ = (N * siteASlice σ b₁ b₂).trace := by rw [← hN_eq]
        _ = 0 := hAnn b₁ b₂
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, siteASlice, Fin.sum_univ_two] using hTr0
  suffices hτ_ppt : (Classification.partialTranspose τ).PosSemidef by
    have hBack : Classification.partialTranspose σ =
        (U ⊗ₖ (1 : QMat)) * Classification.partialTranspose τ * (U ⊗ₖ (1 : QMat))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [partialTranspose_comm_left_unitary]
      have h1 : (U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, hUr, Matrix.mul_one, Matrix.one_kronecker_one]
      calc Classification.partialTranspose σ
          = 1 * Classification.partialTranspose σ * 1 := by simp
        _ = ((U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat))) * Classification.partialTranspose σ *
              ((U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat))) := by rw [h1]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hBack]
    exact hτ_ppt.mul_mul_conjTranspose_same _
  let A : QMat := fun b₁ b₂ => τ (0, b₁) (0, b₂)
  let C : QMat := fun b₁ b₂ => τ (1, b₁) (1, b₂)
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.IsHermitian]; ext b₁ b₂
      simpa [A, Matrix.conjTranspose_apply] using congrFun (congrFun hτ_psd.isHermitian.eq (0, b₁)) (0, b₂),
      fun x => ?_⟩
    let w : Path → ℂ := fun p => if p.1 = 0 then x p.2 else 0
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ_psd).2 w
    have hEq : star w ⬝ᵥ τ.mulVec w = star x ⬝ᵥ A.mulVec x := by
      simp [dotProduct, Matrix.mulVec, Pi.star_apply, w, A,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
    rwa [← hEq]
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.IsHermitian]; ext b₁ b₂
      simpa [C, Matrix.conjTranspose_apply] using congrFun (congrFun hτ_psd.isHermitian.eq (1, b₁)) (1, b₂),
      fun x => ?_⟩
    let w : Path → ℂ := fun p => if p.1 = 1 then x p.2 else 0
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ_psd).2 w
    have hEq : star w ⬝ᵥ τ.mulVec w = star x ⬝ᵥ C.mulVec x := by
      simp [dotProduct, Matrix.mulVec, Pi.star_apply, w, C,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
    rwa [← hEq]
  by_cases hL0 : lam 0 = 0
  · have hL1 : lam 1 ≠ 0 := hLam_ne.resolve_left (not_not.mpr hL0)
    have hC0 : ∀ b₁ b₂, τ (1, b₁) (1, b₂) = 0 := fun b₁ b₂ => by
      have h := hAnn_τ b₁ b₂; rw [hL0, Complex.ofReal_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL1)
    let P0 : QMat := Matrix.single (0 : Qubit) 0 (1 : ℂ)
    have hτ_eq : τ = P0 ⊗ₖ A := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases a₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp [P0, A]
      · simp only [P0, Matrix.kroneckerMap_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
          and_false, ↓reduceIte, zero_mul]
        have h1 : τ (1, b₂) (0, b₁) = 0 := psd_offdiag_zero_of_diag_zero τ hτ_psd (1, b₂) (0, b₁) (hC0 b₂ b₂)
        have h2 := congrFun (congrFun hτ_psd.isHermitian.eq (0, b₁)) (1, b₂)
        simp only [Matrix.conjTranspose_apply] at h2
        rw [← h2, h1, star_zero]
      · simp [P0, Matrix.kroneckerMap_apply]
        exact psd_offdiag_zero_of_diag_zero τ hτ_psd (1, b₁) (0, b₂) (hC0 b₁ b₁)
      · simp [P0, hC0 b₁ b₂]
    rw [hτ_eq]
    have hPT : Classification.partialTranspose (P0 ⊗ₖ A) = P0 ⊗ₖ Aᵀ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Classification.partialTranspose, Matrix.kroneckerMap_apply]
    rw [hPT]
    have hP0_psd : P0.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [P0], fun x => ?_⟩
      have hV : star x ⬝ᵥ P0.mulVec x = x 0 * star (x 0) := by
        simp [P0, dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, Matrix.single_apply, mul_comm]
      rw [hV, Complex.star_def, Complex.mul_conj, Complex.le_def]
      exact ⟨by simpa using Complex.normSq_nonneg (x 0), by simp⟩
    exact hP0_psd.kronecker hA_psd.transpose
  · by_cases hL1 : lam 1 = 0
    · have hA0 : ∀ b₁ b₂, τ (0, b₁) (0, b₂) = 0 := fun b₁ b₂ => by
        have h := hAnn_τ b₁ b₂; rw [hL1, Complex.ofReal_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL0)
      let P1 : QMat := Matrix.single (1 : Qubit) 1 (1 : ℂ)
      have hτ_eq : τ = P1 ⊗ₖ C := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases a₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
        · simp [P1, hA0 b₁ b₂]
        · simp [P1, Matrix.kroneckerMap_apply]
          exact psd_offdiag_zero_of_diag_zero τ hτ_psd (0, b₁) (1, b₂) (hA0 b₁ b₁)
        · simp only [P1, Matrix.kroneckerMap_apply, Matrix.single_apply, Fin.isValue, one_ne_zero,
            and_false, ↓reduceIte, zero_mul]
          have h1 : τ (0, b₂) (1, b₁) = 0 := psd_offdiag_zero_of_diag_zero τ hτ_psd (0, b₂) (1, b₁) (hA0 b₂ b₂)
          have h2 := congrFun (congrFun hτ_psd.isHermitian.eq (1, b₁)) (0, b₂)
          simp only [Matrix.conjTranspose_apply] at h2
          rw [← h2, h1, star_zero]
        · simp [P1, C]
      rw [hτ_eq]
      have hPT : Classification.partialTranspose (P1 ⊗ₖ C) = P1 ⊗ₖ Cᵀ := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Classification.partialTranspose, Matrix.kroneckerMap_apply]
      rw [hPT]
      have hP1_psd : P1.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [P1], fun x => ?_⟩
        have hV : star x ⬝ᵥ P1.mulVec x = x 1 * star (x 1) := by
          simp [P1, dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, Matrix.single_apply, mul_comm]
        rw [hV, Complex.star_def, Complex.mul_conj, Complex.le_def]
        exact ⟨by simpa using Complex.normSq_nonneg (x 1), by simp⟩
      exact hP1_psd.kronecker hC_psd.transpose
    · let c : ℝ := -(lam 0 / lam 1)
      have hC_eq : ∀ b₁ b₂ : Qubit, τ (1, b₁) (1, b₂) = (c : ℂ) * τ (0, b₁) (0, b₂) := fun b₁ b₂ => by
        have h := hAnn_τ b₁ b₂
        have h1 : (lam 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL1
        dsimp only [c]; push_cast
        have h2 : (lam 1 : ℂ) * τ (1, b₁) (1, b₂) = -((lam 0 : ℂ) * τ (0, b₁) (0, b₂)) := eq_neg_of_add_eq_zero_right h
        field_simp [h1]; linear_combination h2
      by_cases hc_pos : 0 < c
      · rw [partialTranspose_eq_transpose_partialTransposeA]
        apply Matrix.PosSemidef.transpose
        have hAh := hA_psd.isHermitian
        let V : QMat := (hAh.eigenvectorUnitary : QMat)
        have hVl : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.property
        have hVr : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.property
        let d : Qubit → ℝ := hAh.eigenvalues
        have hA_diag : Vᴴ * A * V = Matrix.diagonal (fun b => (d b : ℂ)) := by
          have hS : A = V * Matrix.diagonal (fun b => (d b : ℂ)) * Vᴴ := by
            ext i j
            have h1 := congrFun (congrFun hAh.spectral_theorem i) j
            simpa [V, d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
              Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1
          calc Vᴴ * A * V = (Vᴴ * V) * Matrix.diagonal (fun b => (d b : ℂ)) * (Vᴴ * V) := by
                rw [hS]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [hVl, Matrix.one_mul, Matrix.mul_one]
        let ρ : Matter := ((1 : QMat) ⊗ₖ Vᴴ) * τ * ((1 : QMat) ⊗ₖ V)
        have hρ_psd : ρ.PosSemidef := by
          have hAdj : ((1 : QMat) ⊗ₖ Vᴴ)ᴴ = (1 : QMat) ⊗ₖ V := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
          rw [show ρ = ((1 : QMat) ⊗ₖ Vᴴ) * τ * ((1 : QMat) ⊗ₖ Vᴴ)ᴴ by rw [hAdj]]
          exact hτ_psd.mul_mul_conjTranspose_same _
        suffices hρ_ptA : (partialTransposeA ρ).PosSemidef by
          have hBack : partialTransposeA τ =
              ((1 : QMat) ⊗ₖ V) * partialTransposeA ρ * ((1 : QMat) ⊗ₖ V)ᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
            rw [partialTransposeA_comm_right_unitary]
            have h1 : ((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ Vᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hVr, Matrix.one_kronecker_one]
            calc partialTransposeA τ = 1 * partialTransposeA τ * 1 := by simp
              _ = (((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ Vᴴ)) * partialTransposeA τ *
                    (((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ Vᴴ)) := by rw [h1]
              _ = _ := by simp only [Matrix.mul_assoc]
          rw [hBack]
          exact hρ_ptA.mul_mul_conjTranspose_same _
        have hρ_blk : ∀ a₁ a₂ b₁ b₂ : Qubit,
            ρ (a₁, b₁) (a₂, b₂) = (Vᴴ * (Matrix.of fun x y => τ (a₁, x) (a₂, y)) * V) b₁ b₂ := by
          intro a₁ a₂ b₁ b₂
          simp only [ρ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single a₂]
          · simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
            · intro hm; exact (hm (Finset.mem_univ a₁)).elim
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ a₂)).elim
        have hρ00 : ∀ b₁ b₂ : Qubit, ρ (0, b₁) (0, b₂) = if b₁ = b₂ then (d b₁ : ℂ) else 0 := fun b₁ b₂ => by
          rw [hρ_blk 0 0 b₁ b₂]
          have h1 := congrFun (congrFun hA_diag b₁) b₂
          simpa [A, Matrix.diagonal_apply] using h1
        have hρ11 : ∀ b₁ b₂ : Qubit, ρ (1, b₁) (1, b₂) = if b₁ = b₂ then ((c * d b₁ : ℝ) : ℂ) else 0 := fun b₁ b₂ => by
          rw [hρ_blk 1 1 b₁ b₂]
          have hEq : (Matrix.of fun x y => τ (1, x) (1, y)) = (c : ℂ) • A := by ext x y; exact hC_eq x y
          rw [hEq, Matrix.mul_smul, Matrix.smul_mul, hA_diag]
          by_cases h : b₁ = b₂ <;> simp [h]
        have hd_nn : ∀ b : Qubit, 0 ≤ d b := fun b => by
          have h1 := psd_diag_nonneg ρ hρ_psd (0, b)
          simpa [hρ00 b b] using h1.1
        let M : QMat := fun b₁ b₂ => ρ (0, b₁) (1, b₂)
        have hρ10 : ∀ b₁ b₂ : Qubit, ρ (1, b₁) (0, b₂) = Mᴴ b₁ b₂ := fun b₁ b₂ => by
          simpa [M, Matrix.conjTranspose_apply] using (congrFun (congrFun hρ_psd.isHermitian.eq (1, b₁)) (0, b₂)).symm
        by_cases hd0 : d 0 = 0
        · by_cases hd1 : d 1 = 0
          · have hρ0 : ρ = 0 := by
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              refine psd_offdiag_zero_of_diag_zero ρ hρ_psd (a₁, b₁) (a₂, b₂) ?_
              fin_cases a₁ <;> fin_cases b₁ <;> simp [hρ00, hρ11, hd0, hd1]
            rw [hρ0]; change (0 : Matter).PosSemidef; exact Matrix.PosSemidef.zero
          · have hM00 : M 0 0 = 0 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (0, 0) (1, 0) (by simp [hρ00, hd0])
            have hM01 : M 0 1 = 0 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (0, 0) (1, 1) (by simp [hρ00, hd0])
            have hM10 : M 1 0 = 0 := by
              have h1 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (1, 0) (0, 1) (by simp [hρ11, hd0])
              rw [hρ10 0 1] at h1; simpa [Matrix.conjTranspose_apply] using h1
            have hEq : partialTransposeA ρ = ρᵀ := by
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
                simp [partialTransposeA, hρ00, hρ11, hρ10, M, Matrix.conjTranspose_apply, hM00, hM01, hM10]
            rw [hEq]; exact hρ_psd.transpose
        · by_cases hd1 : d 1 = 0
          · have hM10 : M 1 0 = 0 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (0, 1) (1, 0) (by simp [hρ00, hd1])
            have hM11 : M 1 1 = 0 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (0, 1) (1, 1) (by simp [hρ00, hd1])
            have hM01 : M 0 1 = 0 := by
              have h1 := psd_offdiag_zero_of_diag_zero ρ hρ_psd (1, 1) (0, 0) (by simp [hρ11, hd1])
              rw [hρ10 1 0] at h1; simpa [Matrix.conjTranspose_apply] using h1
            have hEq : partialTransposeA ρ = ρᵀ := by
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
                simp [partialTransposeA, hρ00, hρ11, hρ10, M, Matrix.conjTranspose_apply, hM10, hM11, hM01]
            rw [hEq]; exact hρ_psd.transpose
          · have hd0_pos : 0 < d 0 := lt_of_le_of_ne (hd_nn 0) (Ne.symm hd0)
            have hd1_pos : 0 < d 1 := lt_of_le_of_ne (hd_nn 1) (Ne.symm hd1)
            have hsd_pos : ∀ b : Qubit, 0 < Real.sqrt (d b) := fun b => by
              fin_cases b
              · exact Real.sqrt_pos.mpr hd0_pos
              · exact Real.sqrt_pos.mpr hd1_pos
            let S : QMat := Matrix.diagonal (fun b => ((Real.sqrt (d b))⁻¹ : ℂ))
            let Sinv : QMat := Matrix.diagonal (fun b => ((Real.sqrt (d b) : ℝ) : ℂ))
            let K : QMat := S * M * S
            have hS_herm : Sᴴ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
            have hSinv_herm : Sinvᴴ = Sinv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sinv]
            have hSS : ∀ b : Qubit, ((Real.sqrt (d b))⁻¹ : ℂ) * (d b : ℂ) * ((Real.sqrt (d b))⁻¹ : ℂ) = 1 := fun b => by
              have h1 : ((Real.sqrt (d b) : ℝ) : ℂ) * ((Real.sqrt (d b) : ℝ) : ℂ) = (d b : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nn b)]
              have hne : ((Real.sqrt (d b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsd_pos b).ne'
              rw [← h1]; field_simp [hne]
            have hS_conj_psd : (((1 : QMat) ⊗ₖ S) * ρ * ((1 : QMat) ⊗ₖ S)ᴴ).PosSemidef :=
              hρ_psd.mul_mul_conjTranspose_same _
            let KBlk1 : Matter := fun p q =>
              if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
              else if p.1 = 0 ∧ q.1 = 1 then K p.2 q.2
              else if p.1 = 1 ∧ q.1 = 0 then Kᴴ p.2 q.2
              else (c : ℂ) * (1 : QMat) p.2 q.2
            let KBlk2 : Matter := fun p q =>
              if p.1 = 0 ∧ q.1 = 0 then (1 : QMat) p.2 q.2
              else if p.1 = 0 ∧ q.1 = 1 then Kᴴ p.2 q.2
              else if p.1 = 1 ∧ q.1 = 0 then K p.2 q.2
              else (c : ℂ) * (1 : QMat) p.2 q.2
            have hScaled_eq : ((1 : QMat) ⊗ₖ S) * ρ * ((1 : QMat) ⊗ₖ S)ᴴ = KBlk1 := by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hS_herm]
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              have hE : (((1 : QMat) ⊗ₖ S) * ρ * ((1 : QMat) ⊗ₖ S)) (a₁, b₁) (a₂, b₂) =
                  ((Real.sqrt (d b₁))⁻¹ : ℂ) * ρ (a₁, b₁) (a₂, b₂) * ((Real.sqrt (d b₂))⁻¹ : ℂ) := by
                simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, S,
                  Matrix.diagonal_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                rw [Finset.sum_eq_single a₂]
                · rw [Finset.sum_eq_single b₂]
                  · simp only [↓reduceIte, one_mul]
                    rw [Finset.sum_eq_single a₁]
                    · rw [Finset.sum_eq_single b₁]
                      · simp
                      · intro y _ hy; simp [Ne.symm hy]
                      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
                    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
                    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                  · intro y _ hy; simp [hy]
                  · intro hm; exact (hm (Finset.mem_univ b₂)).elim
                · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
                · intro hm; exact (hm (Finset.mem_univ a₂)).elim
              rw [hE]
              have hK_entry : K b₁ b₂ = ((Real.sqrt (d b₁))⁻¹ : ℂ) * M b₁ b₂ * ((Real.sqrt (d b₂))⁻¹ : ℂ) := by
                simp [K, S, Matrix.diagonal_mul, Matrix.mul_diagonal]
              have hKh_entry : Kᴴ b₁ b₂ = ((Real.sqrt (d b₁))⁻¹ : ℂ) * Mᴴ b₁ b₂ * ((Real.sqrt (d b₂))⁻¹ : ℂ) := by
                simp only [K, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc,
                  S, Matrix.diagonal_mul, Matrix.mul_diagonal]
              fin_cases a₁ <;> fin_cases a₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
              · simp only [KBlk1, Fin.isValue, and_self, ↓reduceIte, hρ00, Matrix.one_apply]
                by_cases hb : b₁ = b₂
                · subst hb; simp [hSS b₁]
                · simp [hb]
              · simp only [KBlk1, Fin.isValue, one_ne_zero, and_false, and_true, ↓reduceIte]
                exact hK_entry.symm
              · simp only [KBlk1, Fin.isValue, one_ne_zero, false_and, and_self, and_true, ↓reduceIte, hρ10]
                exact hKh_entry.symm
              · simp only [KBlk1, Fin.isValue, one_ne_zero, and_false, false_and, ↓reduceIte, hρ11, Matrix.one_apply]
                by_cases hb : b₁ = b₂
                · subst hb; simp only [↓reduceIte, mul_one, Complex.ofReal_mul]
                  calc ((Real.sqrt (d b₁))⁻¹ : ℂ) * ((c : ℂ) * (d b₁ : ℂ)) * ((Real.sqrt (d b₁))⁻¹ : ℂ)
                      = (c : ℂ) * (((Real.sqrt (d b₁))⁻¹ : ℂ) * (d b₁ : ℂ) * ((Real.sqrt (d b₁))⁻¹ : ℂ)) := by ring
                    _ = (c : ℂ) := by rw [hSS b₁, mul_one]
                · simp [hb]
            rw [hScaled_eq] at hS_conj_psd
            have hAdjPSD : KBlk2.PosSemidef := block_norm_adjoint_psd K c hc_pos hS_conj_psd
            have hBack_ρ : partialTransposeA ρ =
                ((1 : QMat) ⊗ₖ Sinv) * KBlk2 * ((1 : QMat) ⊗ₖ Sinv)ᴴ := by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hSinv_herm]
              ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              have hE (F : Matter) :
                  (((1 : QMat) ⊗ₖ Sinv) * F * ((1 : QMat) ⊗ₖ Sinv)) (a₁, b₁) (a₂, b₂) =
                  ((Real.sqrt (d b₁) : ℝ) : ℂ) * F (a₁, b₁) (a₂, b₂) * ((Real.sqrt (d b₂) : ℝ) : ℂ) := by
                simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Sinv,
                  Matrix.diagonal_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                rw [Finset.sum_eq_single a₂]
                · rw [Finset.sum_eq_single b₂]
                  · simp only [↓reduceIte, one_mul]
                    rw [Finset.sum_eq_single a₁]
                    · rw [Finset.sum_eq_single b₁]
                      · simp
                      · intro y _ hy; simp [Ne.symm hy]
                      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
                    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
                    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                  · intro y _ hy; simp [hy]
                  · intro hm; exact (hm (Finset.mem_univ b₂)).elim
                · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
                · intro hm; exact (hm (Finset.mem_univ a₂)).elim
              rw [hE]
              have hCancel (b : Qubit) : ((Real.sqrt (d b) : ℝ) : ℂ) * ((Real.sqrt (d b))⁻¹ : ℂ) = 1 := by
                have hne : ((Real.sqrt (d b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsd_pos b).ne'
                field_simp [hne]
              have hSqC (b : Qubit) : ((Real.sqrt (d b) : ℝ) : ℂ) * ((Real.sqrt (d b) : ℝ) : ℂ) = (d b : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nn b)]
              fin_cases a₁ <;> fin_cases a₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
              · simp only [KBlk2, partialTransposeA, Fin.isValue, and_self, ↓reduceIte, hρ00, Matrix.one_apply]
                by_cases hb : b₁ = b₂
                · subst hb; simp [hSqC b₁]
                · simp [hb]
              · simp only [KBlk2, partialTransposeA, Fin.isValue, one_ne_zero, and_false, and_true, ↓reduceIte, hρ10]
                have hKh : Kᴴ b₁ b₂ = ((Real.sqrt (d b₁))⁻¹ : ℂ) * Mᴴ b₁ b₂ * ((Real.sqrt (d b₂))⁻¹ : ℂ) := by
                  simp only [K, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc,
                    S, Matrix.diagonal_mul, Matrix.mul_diagonal]
                rw [hKh]
                calc Mᴴ b₁ b₂ = 1 * Mᴴ b₁ b₂ * 1 := by simp
                  _ = (((Real.sqrt (d b₁) : ℝ) : ℂ) * ((Real.sqrt (d b₁))⁻¹ : ℂ)) * Mᴴ b₁ b₂ *
                        (((Real.sqrt (d b₂) : ℝ) : ℂ) * ((Real.sqrt (d b₂))⁻¹ : ℂ)) := by
                      rw [hCancel b₁, hCancel b₂]
                  _ = _ := by ring
              · simp only [KBlk2, partialTransposeA, Fin.isValue, one_ne_zero, false_and, and_self, and_true, ↓reduceIte]
                have hK : K b₁ b₂ = ((Real.sqrt (d b₁))⁻¹ : ℂ) * M b₁ b₂ * ((Real.sqrt (d b₂))⁻¹ : ℂ) := by
                  simp [K, S, Matrix.diagonal_mul, Matrix.mul_diagonal]
                rw [hK]
                calc M b₁ b₂ = 1 * M b₁ b₂ * 1 := by simp
                  _ = (((Real.sqrt (d b₁) : ℝ) : ℂ) * ((Real.sqrt (d b₁))⁻¹ : ℂ)) * M b₁ b₂ *
                        (((Real.sqrt (d b₂) : ℝ) : ℂ) * ((Real.sqrt (d b₂))⁻¹ : ℂ)) := by
                      rw [hCancel b₁, hCancel b₂]
                  _ = _ := by ring
              · simp only [KBlk2, partialTransposeA, Fin.isValue, one_ne_zero, and_false, false_and, ↓reduceIte,
                  hρ11, Matrix.one_apply]
                by_cases hb : b₁ = b₂
                · subst hb; simp only [↓reduceIte, mul_one, Complex.ofReal_mul]
                  calc (c : ℂ) * (d b₁ : ℂ)
                      = (c : ℂ) * (((Real.sqrt (d b₁) : ℝ) : ℂ) * ((Real.sqrt (d b₁) : ℝ) : ℂ)) := by rw [hSqC b₁]
                    _ = _ := by ring
                · simp [hb]
            rw [hBack_ρ]
            exact hAdjPSD.mul_mul_conjTranspose_same _
      · push_neg at hc_pos
        have hc_neg : c < 0 := lt_of_le_of_ne hc_pos (neg_ne_zero.mpr (div_ne_zero hL0 hL1))
        have hDiag0 : ∀ p : Path, τ p p = 0 := fun ⟨a, b⟩ => by
          have hA_ge := psd_diag_nonneg A hA_psd b
          have hC_ge := psd_diag_nonneg C hC_psd b
          have hCA : (C b b).re = c * (A b b).re := by
            have h1 := congrArg Complex.re (hC_eq b b)
            simpa [C, A, Complex.mul_re, hA_ge.2] using h1
          have hRe0 : (A b b).re = 0 := by nlinarith
          have hAbb0 : A b b = 0 := Complex.ext hRe0 hA_ge.2
          fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
          · exact hAbb0
          · rw [hC_eq b b, show τ (0, b) (0, b) = 0 from hAbb0, mul_zero]
        have hτ0 : τ = 0 := by
          ext p q; exact psd_offdiag_zero_of_diag_zero τ hτ_psd p q (hDiag0 p)
        rw [hτ0]; change (0 : Matter).PosSemidef; exact Matrix.PosSemidef.zero

/-- Exact `A ↔ B` mirror of Lemma E+: any two-qubit PSD matrix admitting a nonzero Hermitian
Bob-annihilator is unconditionally PPT! -/
theorem iggi_a_lemmaE_plus_ppt_B (σ : Matter) (hσ : σ.PosSemidef)
    (N : QMat) (hNh : N.IsHermitian) (hN_ne : N ≠ 0)
    (hAnn : ∀ a₁ a₂ : Qubit, (N * siteBSlice σ a₁ a₂).trace = 0) :
    (Classification.partialTranspose σ).PosSemidef := by
  let σSw : Matter := swapPathMatrix σ
  have hσSw_psd : σSw.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.IsHermitian]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simpa [σSw, swapPathMatrix, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hσ.isHermitian.eq (b₁, a₁)) (b₂, a₂),
      fun x => ?_⟩
    let y : Path → ℂ := fun p => x (p.2, p.1)
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ).2 y
    have hEq : star x ⬝ᵥ σSw.mulVec x = star y ⬝ᵥ σ.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, σSw, swapPathMatrix,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, y,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      ring
    rwa [hEq]
  have hAnnSw : ∀ b₁ b₂ : Qubit, (N * siteASlice σSw b₁ b₂).trace = 0 := fun b₁ b₂ => by
    have hEq : siteASlice σSw b₁ b₂ = siteBSlice σ b₁ b₂ := by ext a₁ a₂; rfl
    rw [hEq]; exact hAnn b₁ b₂
  have hSwPPT := iggi_a_lemmaE_plus_ppt_A σSw hσSw_psd N hNh hN_ne hAnnSw
  have hBack : Classification.partialTranspose σ = swapPathMatrix (Classification.partialTranspose σSw)ᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  rw [hBack]
  have hT_psd := hSwPPT.transpose
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [Matrix.IsHermitian]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simpa [swapPathMatrix, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hT_psd.isHermitian.eq (b₁, a₁)) (b₂, a₂),
    fun x => ?_⟩
  let y : Path → ℂ := fun p => x (p.2, p.1)
  have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT_psd).2 y
  have hEq : star x ⬝ᵥ (swapPathMatrix (Classification.partialTranspose σSw)ᵀ).mulVec x =
      star y ⬝ᵥ (Classification.partialTranspose σSw)ᵀ.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, swapPathMatrix,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, y,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
    ring
  rwa [hEq]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Helper: `terminalMatter ctx ρ.matrix` is always PSD for any density matrix `ρ`. -/
private lemma terminalMatter_posSemidef (ctx : QuantumContext B) (ρ : Density (BusLabel B)) :
    (terminalMatter ctx ρ.matrix).PosSemidef := by
  let W : Gate B := ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ
  have hW : W.PosSemidef := (ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same ctx.T
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [Matrix.IsHermitian]; ext p q
    simp only [terminalMatter, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [W, Matrix.conjTranspose_apply] using congrFun (congrFun hW.isHermitian.eq (p, r)) (q, r),
    fun x => ?_⟩
  have hEq : star x ⬝ᵥ (terminalMatter ctx ρ.matrix).mulVec x =
      ∑ r : BusLabel B,
        let y : Whole (BusLabel B) → ℂ := fun p => if p.2 = r then x p.1 else 0
        star y ⬝ᵥ W.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, terminalMatter, partialTraceRight, W]
    trans ∑ r : BusLabel B, ∑ p : Path, star (x p) * ∑ q : Path,
        (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) (p, r) (q, r) * x q
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]; congr 1
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      · intro r' _ hr'; simp [hr']
      · intro hm; exact (hm (Finset.mem_univ r)).elim
  rw [hEq]
  exact Finset.sum_nonneg fun r _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 _

/-- **BASIS-COMMUTING `siteA` + ARBITRARY `siteB` PPT CLOSURE (ALL `r_op ≤ 3`, ZERO `hNoCross`):**
If there exists a non-scalar Hermitian `N : QMat` commuting with `ctx.ω.matrix` on Alice (e.g.
`N = ρ_A` for ANY `r_op = 1` or classical-classical `r_op = 2` state!) and every `.siteA` letter
of `wordLetters` commutes with `N ⊗ₖ 1` (with COMPLETELY ARBITRARY `.siteB` letters and
COMPLETELY ARBITRARY mediator state `ρ`!), then `terminalMatter ctx ρ.matrix` commutes with
`N ⊗ₖ 1`, hence is block-diagonal in `N`'s Alice eigenbasis, hence is UNCONDITIONALLY PPT! -/
theorem iggi_a_le3_comm_blockDiag_ppt (ctx : QuantumContext B)
    (wordLetters : List (LocalLetter B)) (hCirc : localCircuit wordLetters = ctx.T)
    (N : QMat) (hNh : N.IsHermitian) (hNS : ∀ c : ℂ, N ≠ c • (1 : QMat))
    (hω_comm : Commute (N ⊗ₖ (1 : QMat)) ctx.ω.matrix)
    (hSiteA_comm : ∀ g : SiteGate B, LocalLetter.siteA g ∈ wordLetters →
      Commute (N ⊗ₖ (1 : BusMat B)) g)
    (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hPSD := terminalMatter_posSemidef ctx ρ
  -- Step 1: Every letter in `wordLetters` commutes with `(N ⊗ 1) ⊗ 1`, hence `ctx.T` does!
  have hLetter_comm : ∀ l ∈ wordLetters,
      Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) l.toMatrix := by
    intro l hl
    cases l with
    | siteA g =>
      have hg := hSiteA_comm g hl
      change ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) * localLiftA g =
        localLiftA g * ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B))
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      have hLHS : (∑ x : Qubit, ∑ y : Qubit, ∑ k : BusLabel B,
            (N a₁ x * (if b₁ = y then (1 : ℂ) else 0)) * (if m₁ = k then (1 : ℂ) else 0) *
              ((if y = b₂ then (1 : ℂ) else 0) * g (x, k) (a₂, m₂))) =
          (if b₁ = b₂ then (1 : ℂ) else 0) * ∑ x : Qubit, N a₁ x * g (x, m₁) (a₂, m₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single m₁]
          · by_cases hb : b₁ = b₂ <;> simp [hb]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ m₁)).elim
        · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      have hRHS : (∑ x : Qubit, ∑ y : Qubit, ∑ k : BusLabel B,
            ((if b₁ = y then (1 : ℂ) else 0) * g (a₁, m₁) (x, k)) *
              ((N x a₂ * (if y = b₂ then (1 : ℂ) else 0)) * (if k = m₂ then (1 : ℂ) else 0))) =
          (if b₁ = b₂ then (1 : ℂ) else 0) * ∑ x : Qubit, g (a₁, m₁) (x, m₂) * N x a₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single m₂]
          · by_cases hb : b₁ = b₂ <;> simp [hb]
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ m₂)).elim
        · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      rw [hLHS, hRHS]; congr 1
      have hG := congrFun (congrFun hg.eq (a₁, m₁)) (a₂, m₂)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at hG
      have hGL : (∑ x : Qubit, ∑ k : BusLabel B, N a₁ x * (if m₁ = k then (1 : ℂ) else 0) * g (x, k) (a₂, m₂)) =
          ∑ x : Qubit, N a₁ x * g (x, m₁) (a₂, m₂) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ m₁)).elim
      have hGR : (∑ x : Qubit, ∑ k : BusLabel B, g (a₁, m₁) (x, k) * (N x a₂ * (if k = m₂ then (1 : ℂ) else 0))) =
          ∑ x : Qubit, g (a₁, m₁) (x, m₂) * N x a₂ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single m₂]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ m₂)).elim
      rwa [hGL, hGR] at hG
    | siteB h =>
      change ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) * localLiftB h =
        localLiftB h * ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B))
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        HeadlineShadowGQFTExclusion.localLiftB_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single m₁]
          · symm
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₂]
              · rw [Finset.sum_eq_single m₂]
                · simp [mul_comm]
                · intro k _ hk; simp [hk]
                · intro hm; exact (hm (Finset.mem_univ m₂)).elim
              · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ b₂)).elim
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
            · intro hm; exact (hm (Finset.mem_univ a₁)).elim
          · intro k _ hk; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ m₁)).elim
        · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
  have hT_comm : Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) ctx.T := by
    have hAux : ∀ ws : List (LocalLetter B),
        (∀ l ∈ ws, Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) l.toMatrix) →
        Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) (localCircuit ws) := by
      intro ws
      induction ws with
      | nil => intro _; simp [localCircuit, Commute, SemiconjBy]
      | cons l tl ih =>
        intro hL
        have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
        rw [h1]
        exact (ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))).mul_right
          (hL l List.mem_cons_self)
    rw [← hCirc]
    exact hAux wordLetters hLetter_comm
  have hTh_comm : Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) ctx.Tᴴ := by
    have hAdj := congrArg Matrix.conjTranspose hT_comm.eq
    have hNH : ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B))ᴴ = (N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hNh.eq,
        Matrix.conjTranspose_one, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hNH] at hAdj
    exact hAdj.symm
  have hOut_comm : Commute (N ⊗ₖ (1 : QMat)) (terminalMatter ctx ρ.matrix) := by
    let Mfull : CMatrix (Path × BusLabel B) (Path × BusLabel B) :=
      ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ
    have hFull_comm : Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) Mfull := by
      have hIn : Commute ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) (ctx.ω.matrix ⊗ₖ ρ.matrix) := by
        change ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B)) * (ctx.ω.matrix ⊗ₖ ρ.matrix) =
          (ctx.ω.matrix ⊗ₖ ρ.matrix) * ((N ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B))
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hω_comm.eq, Matrix.one_mul, Matrix.mul_one]
      exact (hT_comm.mul_right hIn).mul_right hTh_comm
    change (N ⊗ₖ (1 : QMat)) * partialTraceRight Mfull = partialTraceRight Mfull * (N ⊗ₖ (1 : QMat))
    ext p q
    simp only [partialTraceRight, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ r : BusLabel B, ∑ x : Path, Mfull (p, r) (x, r) * (N ⊗ₖ (1 : QMat)) x q
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hEq := congrFun (congrFun hFull_comm.eq (p, r)) (q, r)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at hEq
      have hL : (∑ x : Path, ∑ k : BusLabel B,
            (N ⊗ₖ (1 : QMat)) p x * (if r = k then (1 : ℂ) else 0) * Mfull (x, k) (q, r)) =
          ∑ x : Path, (N ⊗ₖ (1 : QMat)) p x * Mfull (x, r) (q, r) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      have hR : (∑ x : Path, ∑ k : BusLabel B,
            Mfull (p, r) (x, k) * ((N ⊗ₖ (1 : QMat)) x q * (if k = r then (1 : ℂ) else 0))) =
          ∑ x : Path, Mfull (p, r) (x, r) * (N ⊗ₖ (1 : QMat)) x q := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      have hL' : (∑ x : Path, ∑ k : BusLabel B,
            (N p.1 x.1 * (if p.2 = x.2 then (1 : ℂ) else 0)) * (if r = k then (1 : ℂ) else 0) *
              Mfull (x, k) (q, r)) =
          ∑ x : Path, (N ⊗ₖ (1 : QMat)) p x * Mfull (x, r) (q, r) := by
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at hL ⊢; exact hL
      have hR' : (∑ x : Path, ∑ k : BusLabel B,
            Mfull (p, r) (x, k) *
              ((N x.1 q.1 * (if x.2 = q.2 then (1 : ℂ) else 0)) * (if k = r then (1 : ℂ) else 0))) =
          ∑ x : Path, Mfull (p, r) (x, r) * (N ⊗ₖ (1 : QMat)) x q := by
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at hR ⊢; exact hR
      rwa [hL', hR'] at hEq
    · rw [Finset.sum_comm]
  -- Step 2: Diagonalize `N = U * diag(lam) * Uᴴ` with `lam 0 ≠ lam 1`; `τ = (Uᴴ ⊗ 1) σ (U ⊗ 1)` is block-diagonal!
  let U : QMat := (hNh.eigenvectorUnitary : QMat)
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hNh.eigenvectorUnitary.property
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hNh.eigenvectorUnitary.property
  let lam : Qubit → ℝ := hNh.eigenvalues
  have hN_eq : N = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    ext i j
    have h1 := congrFun (congrFun hNh.spectral_theorem i) j
    simpa [U, lam, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1
  have hLam_ne : (lam 0 : ℂ) ≠ (lam 1 : ℂ) := by
    intro hEq
    apply hNS (lam 0 : ℂ)
    rw [hN_eq]
    have hD : Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) = (lam 0 : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hEq]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
  let σ := terminalMatter ctx ρ.matrix
  let τ : Matter := (Uᴴ ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat))
  have hτ_psd : τ.PosSemidef := by
    have hAdj : (Uᴴ ⊗ₖ (1 : QMat))ᴴ = U ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    rw [show τ = (Uᴴ ⊗ₖ (1 : QMat)) * σ * (Uᴴ ⊗ₖ (1 : QMat))ᴴ by rw [hAdj]]
    exact hPSD.mul_mul_conjTranspose_same _
  have hτ_comm : (Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) ⊗ₖ (1 : QMat)) * τ =
      τ * (Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) ⊗ₖ (1 : QMat)) := by
    have hDiagN : Uᴴ * N * U = Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) := by
      calc Uᴴ * N * U = (Uᴴ * U) * Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) * (Uᴴ * U) := by
            rw [hN_eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    rw [← hDiagN]
    have hU1 : (U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hUr, Matrix.mul_one, Matrix.one_kronecker_one]
    calc ((Uᴴ * N * U) ⊗ₖ (1 : QMat)) * ((Uᴴ ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat)))
        = (((Uᴴ * N * U) * Uᴴ) ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat)) := by
          simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = ((Uᴴ * N) ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat)) := by
          rw [Matrix.mul_assoc (Uᴴ * N) U Uᴴ, hUr, Matrix.mul_one]
      _ = (Uᴴ ⊗ₖ (1 : QMat)) * ((N ⊗ₖ (1 : QMat)) * σ) * (U ⊗ₖ (1 : QMat)) := by
          simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (Uᴴ ⊗ₖ (1 : QMat)) * (σ * (N ⊗ₖ (1 : QMat))) * (U ⊗ₖ (1 : QMat)) := by rw [hOut_comm.eq]
      _ = (Uᴴ ⊗ₖ (1 : QMat)) * σ * ((N * U) ⊗ₖ (1 : QMat)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (Uᴴ ⊗ₖ (1 : QMat)) * σ * ((U * (Uᴴ * N * U)) ⊗ₖ (1 : QMat)) := by
          rw [← Matrix.mul_assoc U (Uᴴ * N) U, ← Matrix.mul_assoc U Uᴴ N, hUr, Matrix.one_mul]
      _ = ((Uᴴ ⊗ₖ (1 : QMat)) * σ * (U ⊗ₖ (1 : QMat))) * ((Uᴴ * N * U) ⊗ₖ (1 : QMat)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hτ_off0 : ∀ a₁ a₂ b₁ b₂ : Qubit, a₁ ≠ a₂ → τ (a₁, b₁) (a₂, b₂) = 0 := by
    intro a₁ a₂ b₁ b₂ ha
    have hE := congrFun (congrFun hτ_comm (a₁, b₁)) (a₂, b₂)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hE
    have hL : (∑ x : Qubit, ∑ y : Qubit,
          (if a₁ = x then (lam a₁ : ℂ) else 0) * (if b₁ = y then (1 : ℂ) else 0) * τ (x, y) (a₂, b₂)) =
        (lam a₁ : ℂ) * τ (a₁, b₁) (a₂, b₂) := by
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    have hR : (∑ x : Qubit, ∑ y : Qubit,
          τ (a₁, b₁) (x, y) * ((if x = a₂ then (lam x : ℂ) else 0) * (if y = b₂ then (1 : ℂ) else 0))) =
        τ (a₁, b₁) (a₂, b₂) * (lam a₂ : ℂ) := by
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [hL, hR] at hE
    have hDiff : ((lam a₁ : ℂ) - (lam a₂ : ℂ)) * τ (a₁, b₁) (a₂, b₂) = 0 := by linear_combination hE
    have hSubNe : (lam a₁ : ℂ) - (lam a₂ : ℂ) ≠ 0 := by
      fin_cases a₁ <;> fin_cases a₂
      · exact (ha rfl).elim
      · exact sub_ne_zero.mpr hLam_ne
      · exact sub_ne_zero.mpr hLam_ne.symm
      · exact (ha rfl).elim
    exact (mul_eq_zero.mp hDiff).resolve_left hSubNe
  -- Since `τ` is block-diagonal in Alice, `partialTransposeA τ = τ` is PSD, hence `partialTranspose τ = τᵀ` is PSD!
  have hτ_ppt : (Classification.partialTranspose τ).PosSemidef := by
    rw [partialTranspose_eq_transpose_partialTransposeA]
    have hEq : partialTransposeA τ = τ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂
      · subst ha; rfl
      · simp only [partialTransposeA, hτ_off0 a₂ a₁ b₁ b₂ (Ne.symm ha), hτ_off0 a₁ a₂ b₁ b₂ ha]
    rw [hEq]
    exact hτ_psd.transpose
  have hBack : Classification.partialTranspose σ =
      (U ⊗ₖ (1 : QMat)) * Classification.partialTranspose τ * (U ⊗ₖ (1 : QMat))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [partialTranspose_comm_left_unitary]
    have h1 : (U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hUr, Matrix.mul_one, Matrix.one_kronecker_one]
    calc Classification.partialTranspose σ
        = 1 * Classification.partialTranspose σ * 1 := by simp
      _ = ((U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat))) * Classification.partialTranspose σ *
            ((U ⊗ₖ (1 : QMat)) * (Uᴴ ⊗ₖ (1 : QMat))) := by rw [h1]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hBack]
  exact hτ_ppt.mul_mul_conjTranspose_same _

end LemmaEPlus

/-! ## Section 2: Unconditional All-`r_op` `hCmpFull` Laws & Subbranch B1 Exclusion -/

section AllOpRankBarriers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma trace_mul_single_le3 (M : BusMat B) (a b : BusLabel B) :
    (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · intro i _ hib
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma sum_compressedEffect_eq_one_le3 (ctx : QuantumContext B) :
    ∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r = 1 := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  ext j i
  simp only [Matrix.sum_apply, compressedEffect, Matrix.one_apply]
  have hSumM : ∀ p q : Path,
      ∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
      if q = p ∧ j = i then 1 else 0 := fun p q => by
    rw [← Matrix.sum_apply]
    have hMat : ∑ r : BusLabel B, ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T = 1 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hI : ∑ r : BusLabel B, ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) = 1 := by
        ext ⟨x₁, l₁⟩ ⟨x₂, l₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single l₁]
        · by_cases hx : x₁ = x₂ <;> by_cases hl : l₁ = l₂ <;> simp [hx, hl]
        · intro r _ hr; simp [hr]
        · intro hm; exact (hm (Finset.mem_univ l₁)).elim
      rw [hI, Matrix.mul_one, hTU.1]
    rw [hMat]; simp [Matrix.one_apply]
  have hSwap : ∑ r : BusLabel B, ∑ p : Path, ∑ q : Path,
      ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
      ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        (∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)) := by
    trans ∑ p : Path, ∑ r : BusLabel B, ∑ q : Path,
        ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]
  rw [hSwap]
  simp_rw [hSumM]
  by_cases hji : j = i
  · subst hji; simp only [and_true, ↓reduceIte]
    have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
    trans ∑ p : Path, ctx.ω.matrix p p
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    · exact hTr
  · simp [hji]

/-- **UNCONDITIONAL ALL-`r_op` `f`-SECTOR BLOCK-DIAGONALITY OF `H` (`iggi_a_H_eq_zero_of_f_ne`):**
From `hCmpFull` and `hkFull` ALONE (zero `r_op` assumption, zero `hNoCross` assumption!),
for EVERY `m₁ m₂ : BusLabel B`, `f m₁ ≠ f m₂` forces `compressedEffect ω T r m₁ m₂ = 0` for all `r`,
hence `Matrix.single m₂ m₁ 1 ∈ InQuantumShadowKernel`, hence `H m₁ m₂ = 0`!
In particular, `H (0, b) (1, b) = 0` for every `b : B`! -/
theorem iggi_a_H_eq_zero_of_f_ne (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hKth : Ktilde.IsHermitian) (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (m₁ m₂ : BusLabel B) (hfne : f m₁ ≠ f m₂) :
    H m₁ m₂ = 0 := by
  have hmne : m₁ ≠ m₂ := fun h => hfne (h ▸ rfl)
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  let Zord : BusMat B := Matrix.diagonal (fun i : BusLabel B => if i.1 = 0 then (1 : ℂ) else -1)
  have hRefl_def : reachedOrderReflection ctx = ctx.Tᴴ * ((1 : Matter) ⊗ₖ Zord) * ctx.T := by
    unfold reachedOrderReflection
    congr 1; congr 1
    ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
    simp only [Zord, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hp : p₁ = p₂ <;> by_cases hj : j₁ = j₂
    · subst hp; subst hj; rcases j₁ with ⟨o, b⟩; fin_cases o <;> simp [outputOrderSign]
    · simp [outputOrderSign, hp, hj]
    · simp [outputOrderSign, hp, hj]
    · simp [outputOrderSign, hp, hj]
  have hRefl_herm : (reachedOrderReflection ctx).IsHermitian := by
    rw [hRefl_def, Matrix.IsHermitian]
    have hZ : ((1 : Matter) ⊗ₖ Zord)ᴴ = (1 : Matter) ⊗ₖ Zord := by
      ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
      simp only [Zord, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      by_cases hp : p₂ = p₁ <;> by_cases hj : j₂ = j₁
      · subst hp; subst hj; by_cases h0 : j₂.1 = 0 <;> simp [h0]
      · simp [hp, hj, Ne.symm hj]
      · simp [hp, Ne.symm hp]
      · simp [hp, Ne.symm hp]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ, Matrix.mul_assoc]
  have hCmpL : (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * reachedOrderReflection ctx =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have hAdj := congrArg Matrix.conjTranspose hCmpFull
    have hωH : (ctx.ω.matrix ⊗ₖ (1 : BusMat B))ᴴ = ctx.ω.matrix ⊗ₖ (1 : BusMat B) := by
      rw [Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, Matrix.conjTranspose_one]
    have hKωH : (Ktilde * ctx.ω.matrix)ᴴ = Ktilde * ctx.ω.matrix := by
      rw [Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq, hKth.eq, hKtcomm.eq]
    have hfH : (Matrix.diagonal f)ᴴ = Matrix.diagonal f := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij; rcases hf j with h | h <;> simp [h]
      · simp [hij, Ne.symm hij]
    rw [Matrix.conjTranspose_mul, hωH, hRefl_herm.eq, Matrix.conjTranspose_kronecker, hKωH, hfH] at hAdj
    exact hAdj
  -- For EVERY `r : BusLabel B`, show `compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ = 0`!
  have hEff0 : ∀ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ = 0 := by
    intro r
    let sgn : ℂ := if r.1 = 0 then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    let Pr : Gate B := (1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)
    let Ar : Gate B := ctx.Tᴴ * Pr * ctx.T
    have hZPr : ((1 : Matter) ⊗ₖ Zord) * Pr = sgn • Pr := by
      ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
      simp only [Pr, Zord, sgn, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p₁]
      · rw [Finset.sum_eq_single j₁]
        · by_cases hp : p₁ = p₂
          · subst hp
            by_cases hj1 : j₁ = r <;> by_cases hj2 : j₂ = r
            · subst hj1; subst hj2; simp
            · simp [hj1, Ne.symm hj2]
            · simp [Ne.symm hj1]
            · simp [Ne.symm hj1]
          · simp [hp]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ j₁)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p₁)).elim
    have hPrZ : Pr * ((1 : Matter) ⊗ₖ Zord) = sgn • Pr := by
      ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
      simp only [Pr, Zord, sgn, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p₂]
      · rw [Finset.sum_eq_single j₂]
        · by_cases hp : p₁ = p₂
          · subst hp
            by_cases hj1 : j₁ = r <;> by_cases hj2 : j₂ = r
            · subst hj1; subst hj2; simp
            · simp [Ne.symm hj2]
            · simp [Ne.symm hj1]
            · simp [Ne.symm hj1]
          · simp [hp]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ j₂)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ p₂)).elim
    have hArR : Ar * reachedOrderReflection ctx = sgn • Ar := by
      calc Ar * reachedOrderReflection ctx
          = ctx.Tᴴ * Pr * (ctx.T * ctx.Tᴴ) * ((1 : Matter) ⊗ₖ Zord) * ctx.T := by
            rw [hRefl_def]; simp only [Ar, Matrix.mul_assoc]
        _ = ctx.Tᴴ * (Pr * ((1 : Matter) ⊗ₖ Zord)) * ctx.T := by
            rw [hTU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = sgn • Ar := by rw [hPrZ, Matrix.mul_smul, Matrix.smul_mul]
    have hRAr : reachedOrderReflection ctx * Ar = sgn • Ar := by
      calc reachedOrderReflection ctx * Ar
          = ctx.Tᴴ * ((1 : Matter) ⊗ₖ Zord) * (ctx.T * ctx.Tᴴ) * Pr * ctx.T := by
            rw [hRefl_def]; simp only [Ar, Matrix.mul_assoc]
        _ = ctx.Tᴴ * (((1 : Matter) ⊗ₖ Zord) * Pr) * ctx.T := by
            rw [hTU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = sgn • Ar := by rw [hZPr, Matrix.mul_smul, Matrix.smul_mul]
    -- Compare `(sgn • (Ar * (ω ⊗ 1)))` from `Ar * (reached * (ω ⊗ 1))` vs `((ω ⊗ 1) * reached) * Ar`!
    have hEqR : sgn • (Ar * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) =
        Ar * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
      rw [← hCmpFull, ← Matrix.mul_assoc, hArR, Matrix.smul_mul]
    have hEqL : sgn • ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * Ar) =
        ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * Ar := by
      rw [← hCmpL, Matrix.mul_assoc, hRAr, Matrix.mul_smul]
    -- Take Path trace of the `(m₁, m₂)` bus block of both `hEqR` and `hEqL`:
    let val : ℂ := ∑ q : Path, ∑ p : Path, Ar (q, m₁) (p, m₂) * (Ktilde * ctx.ω.matrix) p q
    have hTrR : sgn * compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ = val * f m₂ := by
      have h1 : ∑ q : Path, (sgn • (Ar * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))) (q, m₁) (q, m₂) =
          ∑ q : Path, (Ar * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)) (q, m₁) (q, m₂) :=
        Finset.sum_congr rfl fun q _ => congrFun (congrFun hEqR (q, m₁)) (q, m₂)
      have hL1 : (∑ q : Path, (sgn • (Ar * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))) (q, m₁) (q, m₂)) =
          sgn * compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ := by
        have hEntry (q : Path) : (Ar * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, m₁) (q, m₂) =
            ∑ p : Path, ctx.ω.matrix p q * Ar (q, m₁) (p, m₂) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single m₂]
          · simp [mul_comm]
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ m₂)).elim
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hEntry]
        congr 1; rw [Finset.sum_comm]; rfl
      have hR1 : (∑ q : Path, (Ar * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)) (q, m₁) (q, m₂)) =
          val * f m₂ := by
        simp only [val, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single m₂]
        · simp [mul_assoc]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ m₂)).elim
      rwa [hL1, hR1] at h1
    have hTrL : sgn * compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ = f m₁ * val := by
      have h1 : ∑ q : Path, (sgn • ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * Ar)) (q, m₁) (q, m₂) =
          ∑ q : Path, (((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * Ar) (q, m₁) (q, m₂) :=
        Finset.sum_congr rfl fun q _ => congrFun (congrFun hEqL (q, m₁)) (q, m₂)
      have hL1 : (∑ q : Path, (sgn • ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * Ar)) (q, m₁) (q, m₂)) =
          sgn * compressedEffect ctx.ω.matrix ctx.T r m₁ m₂ := by
        have hEntry (p : Path) : ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * Ar) (p, m₁) (p, m₂) =
            ∑ q : Path, ctx.ω.matrix p q * Ar (q, m₁) (p, m₂) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single m₁]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ m₁)).elim
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hEntry]
        rfl
      have hR1 : (∑ q : Path, (((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * Ar) (q, m₁) (q, m₂)) =
          f m₁ * val := by
        simp only [val, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single m₁]
        · simp; ring
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ m₁)).elim
      rwa [hL1, hR1] at h1
    have hVal0 : val = 0 := by
      have hDiff : (f m₁ - f m₂) * val = 0 := by linear_combination hTrR - hTrL
      exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hfne)
    rw [hVal0, zero_mul] at hTrR
    exact (mul_eq_zero.mp hTrR).resolve_left hsgn_ne
  -- Place `Matrix.single m₂ m₁ 1` into `InQuantumShadowKernel` and apply `hKern`!
  have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single m₂ m₁ (1 : ℂ)) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · rw [trace_mul_single_le3]; exact hEff0 r
    · rw [trace_orderProj_mul]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [Matrix.single_apply]
      have h1 : ¬ (m₂ = (c, s) ∧ m₁ = (c, s)) := fun ⟨ha, hb⟩ => hmne (hb.trans ha.symm)
      simp [h1]
  have hH0 : (H * Matrix.single m₂ m₁ (1 : ℂ)).trace = 0 := ((hKern _).mp hInK).2
  rwa [trace_mul_single_le3] at hH0

omit [Nonempty B] in
/-- Unitary block-diagonality on `{u, v} ⊕ Inact` (self-contained copy for all-`r_op` Subbranch B1). -/
private lemma unitary_blockDiag_uv_le3 (W : Gate B) (hWU : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (u v : BusLabel B) (huv : u ≠ v)
    (hNoInactToUV : ∀ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → W (x, r) (y, a) = 0) :
    ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → W (x, r) (y, a) = 0 := by
  let S : Finset (BusLabel B) := {u, v}
  have hRowSum : ∑ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 8 := by
    have hR : ∀ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 4 := by
      intro r hr
      have hr' : r = u ∨ r = v := by simpa [S] using hr
      have hx1 : ∀ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 1 := fun x => by
        have h1 := congrFun (congrFun hWU.2 (x, r)) (x, r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (y : Path) (a : BusLabel B),
            (W (x, r) (y, a) * star (W (x, r) (y, a))).re = Complex.normSq (W (x, r) (y, a)) :=
          fun y a => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hTot : ∑ y : Path, ∑ a : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 1 := by
          simpa [Complex.re_sum, hT] using hRe
        rw [← hTot]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro a _ ha
        have ⟨hau, hav⟩ : a ≠ u ∧ a ≠ v := by simpa [S] using ha
        simp [hNoInactToUV x y r a hr' hau hav]
      simp_rw [hx1, Finset.sum_const, Finset.card_univ]; norm_num
    rw [Finset.sum_congr rfl hR, Finset.sum_const, Finset.card_pair huv]; norm_num
  have hColSum : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 8 := by
    have hC : ∀ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 4 := by
      intro a _
      have hy1 : ∀ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 1 := fun y => by
        have h1 := congrFun (congrFun hWU.1 (y, a)) (y, a)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (x : Path) (r : BusLabel B),
            (star (W (x, r) (y, a)) * W (x, r) (y, a)).re = Complex.normSq (W (x, r) (y, a)) :=
          fun x r => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      simp_rw [hy1, Finset.sum_const, Finset.card_univ]; norm_num
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_pair huv]; norm_num
  have hSwap : ∑ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) =
      ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ S, Complex.normSq (W (x, r) (y, a)) := by
    trans ∑ r ∈ S, ∑ a ∈ S, ∑ x : Path, ∑ y : Path, Complex.normSq (W (x, r) (y, a))
    · refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ x : Path, ∑ a ∈ S, ∑ y : Path, Complex.normSq (W (x, r) (y, a))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ y : Path, ∑ r ∈ S, ∑ x : Path, Complex.normSq (W (x, r) (y, a))
      · trans ∑ r ∈ S, ∑ y : Path, ∑ x : Path, Complex.normSq (W (x, r) (y, a))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hSplit : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) =
      (∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ S, Complex.normSq (W (x, r) (y, a))) +
      (∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ Finset.univ \ S, Complex.normSq (W (x, r) (y, a))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hZero : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ Finset.univ \ S, Complex.normSq (W (x, r) (y, a)) = 0 := by
    linarith
  intro x y r a hru hrv ha
  have haS : a ∈ S := by simpa [S] using ha
  have hrS : r ∈ Finset.univ \ S := by simp [S, hru, hrv]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Finset.sum_nonneg fun y' _ =>
    Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp hZero a haS
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => Finset.sum_nonneg fun x' _ =>
    Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp h1 y (Finset.mem_univ y)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => Finset.sum_nonneg fun r' _ =>
    Complex.normSq_nonneg _).mp h2 x (Finset.mem_univ x)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => Complex.normSq_nonneg _).mp h3 r hrS
  exact Complex.normSq_eq_zero.mp h4

/-- **ALL-`r_op` SAME-ORDER SUBBRANCH B1 EXCLUSION (`iggi_a_singleEdge_sameOrder_noInact_false`):**
Zero `r_op` assumption! If `IsSingleEdge H` with `u.1 = v.1` and no letter of `wordLetters` maps
any inactive `a ∉ {u, v}` into `{u, v}`, then `eff_r` vanishes on `{u, v}` for all `r ∉ {u, v}`
and `eff_u + eff_v = 1` on `{u, v}`, placing a nonzero linear combination of `E_{uu} - E_{vv}` and
`H` into `InQuantumShadowKernel` and contradicting `hkFull`! -/
theorem iggi_a_singleEdge_sameOrder_noInact_false (ctx : QuantumContext B)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v : BusLabel B) (huv : u ≠ v) (hSameOrd : u.1 = v.1)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hNoInactToUV : ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → l.toMatrix (x, r) (y, a) = 0) : False := by
  have hLetterUV : ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → l.toMatrix (x, r) (y, a) = 0 := fun l hl =>
    unitary_blockDiag_uv_le3 l.toMatrix (ctx.hG_unit _ (hLettersMem l hl).1) u v huv (hNoInactToUV l hl)
  have hCircUV : ∀ w : List (LocalLetter B),
      (∀ l ∈ w, ∀ (x y : Path) (r a : BusLabel B),
        r ≠ u → r ≠ v → (a = u ∨ a = v) → l.toMatrix (x, r) (y, a) = 0) →
      ∀ (x y : Path) (r a : BusLabel B),
        r ≠ u → r ≠ v → (a = u ∨ a = v) → localCircuit w (x, r) (y, a) = 0 := by
    intro w; induction w with
    | nil =>
      intro _ x y r a hru hrv ha
      have hra : r ≠ a := by rcases ha with rfl | rfl <;> assumption
      simp [localCircuit, hra]
    | cons l tl ih =>
      intro hAll x y r a hru hrv ha
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = u ∨ k = v
      · rw [ih (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl')) x z r k hru hrv hk, zero_mul]
      · push_neg at hk
        rw [hAll l List.mem_cons_self z y k a hk.1 hk.2 ha, mul_zero]
  have hT_UV : ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → ctx.T (x, r) (y, a) = 0 :=
    hCirc ▸ hCircUV wordLetters hLetterUV
  -- For EVERY `r ∉ {u, v}` and `a, b ∈ {u, v}`, `compressedEffect ω T r a b = 0`:
  have hEffOut : ∀ (r a b : BusLabel B), r ≠ u → r ≠ v → (a = u ∨ a = v) → (b = u ∨ b = v) →
      compressedEffect ctx.ω.matrix ctx.T r a b = 0 := by
    intro r a b hru hrv _ hb
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, a) (p, b) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr; rw [hT_UV y p r b hru hrv hb, mul_zero]
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, a)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  -- Helper: any matrix `Y` supported on `{u, v}` satisfies `∀ r ∉ {u, v}, Tr(eff_r * Y) = 0` AND
  -- `Tr((eff_u + eff_v) * Y) = Tr(Y)`!
  let Δ : BusMat B := Matrix.single u u (1 : ℂ) - Matrix.single v v (1 : ℂ)
  have hTrOut (Y : BusMat B) (hSupp : ∀ i j, Y i j ≠ 0 → (i = u ∨ i = v) ∧ (j = u ∨ j = v)) :
      ∀ r : BusLabel B, r ≠ u → r ≠ v → (compressedEffect ctx.ω.matrix ctx.T r * Y).trace = 0 := by
    intro r hru hrv
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hY : Y j i = 0
    · simp [hY]
    · obtain ⟨hj, hi⟩ := hSupp j i hY
      rw [hEffOut r i j hru hrv hi hj, zero_mul]
  have hTrUV (Y : BusMat B) (hSupp : ∀ i j, Y i j ≠ 0 → (i = u ∨ i = v) ∧ (j = u ∨ j = v)) :
      (compressedEffect ctx.ω.matrix ctx.T u * Y).trace +
      (compressedEffect ctx.ω.matrix ctx.T v * Y).trace = Y.trace := by
    have hSum : (∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r * Y).trace = Y.trace := by
      rw [← Finset.sum_mul, sum_compressedEffect_eq_one_le3, Matrix.one_mul]
    rw [Matrix.trace_sum] at hSum
    rw [← hSum]
    symm
    trans ∑ r ∈ ({u, v} : Finset (BusLabel B)), (compressedEffect ctx.ω.matrix ctx.T r * Y).trace
    · refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact hTrOut Y hSupp r hr.1 hr.2
    · exact Finset.sum_pair huv
  have hSuppΔ : ∀ i j, Δ i j ≠ 0 → (i = u ∨ i = v) ∧ (j = u ∨ j = v) := by
    intro i j hne0
    by_contra h
    apply hne0
    simp only [Δ, Matrix.sub_apply, Matrix.single_apply]
    have h1 : ¬ (u = i ∧ u = j) := fun ⟨ha, hb⟩ => h ⟨Or.inl ha.symm, Or.inl hb.symm⟩
    have h2 : ¬ (v = i ∧ v = j) := fun ⟨ha, hb⟩ => h ⟨Or.inr ha.symm, Or.inr hb.symm⟩
    simp [h1, h2]
  have hSuppH : ∀ i j, H i j ≠ 0 → (i = u ∨ i = v) ∧ (j = u ∨ j = v) := by
    intro i j hne0
    rcases hSE i j hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hTrΔ : Δ.trace = 0 := by
    simp [Δ, Matrix.trace_sub]
  have hTrH : H.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]; exact Finset.sum_eq_zero fun i _ => hd i
  have hOrdΔ : ∀ c : Qubit, (orderProj c * Δ).trace = 0 := fun c => by
    rw [trace_orderProj_mul]
    simp only [Δ, Matrix.sub_apply, Matrix.single_apply, Finset.sum_sub_distrib]
    have hS1 (w : BusLabel B) : (∑ s : B, if w = (c, s) ∧ w = (c, s) then (1 : ℂ) else 0) =
        if w.1 = c then 1 else 0 := by
      by_cases hw : w.1 = c
      · simp only [hw, ↓reduceIte]
        rw [Finset.sum_eq_single w.2]
        · have hEq : w = (c, w.2) := Prod.ext hw rfl
          rw [← hEq]; simp
        · intro s _ hs; have hNe : w ≠ (c, s) := fun h => hs (congrArg Prod.snd h).symm; simp [hNe]
        · intro hm; exact (hm (Finset.mem_univ w.2)).elim
      · simp only [hw, ↓reduceIte]
        exact Finset.sum_eq_zero fun s _ => by
          have hNe : w ≠ (c, s) := fun h => hw (congrArg Prod.fst h); simp [hNe]
    rw [hS1 u, hS1 v, hSameOrd, sub_self]
  have hOrdH : ∀ c : Qubit, (orderProj c * H).trace = 0 := fun c => by
    rw [trace_orderProj_mul]; exact Finset.sum_eq_zero fun s _ => hd (c, s)
  -- Check `(eff_u * H).trace`:
  let α : ℂ := (compressedEffect ctx.ω.matrix ctx.T u * H).trace
  let β : ℂ := -(compressedEffect ctx.ω.matrix ctx.T u * Δ).trace
  by_cases hαβ : α = 0 ∧ β = 0
  · -- Take `X = Δ` directly: `Δ ∈ InQuantumShadowKernel` contradicts `Δ u u = 1`!
    have hΔK : InQuantumShadowKernel ctx.ω.matrix ctx.T Δ := by
      refine ⟨fun r => ?_, hOrdΔ⟩
      by_cases hru : r = u
      · subst hru; exact neg_eq_zero.mp hαβ.2
      · by_cases hrv : r = v
        · subst hrv
          have h1 := hTrUV Δ hSuppΔ
          rw [hTrΔ, neg_eq_zero.mp hαβ.2, zero_add] at h1; exact h1
        · exact hTrOut Δ hSuppΔ r hru hrv
    have hΔuu := ((hKern Δ).mp hΔK).1 u
    simp [Δ, huv.symm] at hΔuu
  · -- Take `X = α • Δ + β • H ∈ InQuantumShadowKernel`, forcing `α = 0 ∧ β = 0`!
    let X : BusMat B := α • Δ + β • H
    have hXK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨fun r => ?_, fun c => ?_⟩
      · simp only [X, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        by_cases hru : r = u
        · subst hru; dsimp only [α, β]; ring
        · by_cases hrv : r = v
          · subst hrv
            have h1 := hTrUV Δ hSuppΔ; rw [hTrΔ] at h1
            have h2 := hTrUV H hSuppH; rw [hTrH] at h2
            have hΔr : (compressedEffect ctx.ω.matrix ctx.T r * Δ).trace = β := by
              dsimp only [β]; linear_combination h1
            have hHr : (compressedEffect ctx.ω.matrix ctx.T r * H).trace = -α := by
              dsimp only [α]; linear_combination h2
            rw [hΔr, hHr]; ring
          · rw [hTrOut Δ hSuppΔ r hru hrv, hTrOut H hSuppH r hru hrv]; ring
      · simp only [X, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
          hOrdΔ c, hOrdH c, smul_zero, add_zero]
    have hX := (hKern X).mp hXK
    have hα0 : α = 0 := by
      have h1 := hX.1 u
      simp [X, Δ, hd u, huv.symm] at h1; exact h1
    have hβ0 : β = 0 := by
      have h1 := hX.2
      have hHΔ : (H * Δ).trace = 0 := by
        simp [Δ, Matrix.mul_sub, Matrix.trace_sub, trace_mul_single_le3, hd u, hd v]
      simp only [X, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        hHΔ, smul_eq_mul, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (trace_sq_ne_zero_of_herm_ne_zero H hH hne)
    exact hαβ ⟨hα0, hβ0⟩

/-- **UNCONDITIONAL ALL-`r_op` SUBBRANCH B1 EXCLUSION (`iggi_a_singleEdge_noInact_false`):**
Closes 100% of Subbranch B1 (`IsSingleEdge H`, BOTH same-order `u.1 = v.1` AND cross-order
`u.1 ≠ v.1`, no letter mixing inactive `a ∉ {u, v}` into `{u, v}`) across ALL `r_op ∈ {1, 2, 3, 4}`! -/
theorem iggi_a_singleEdge_noInact_false (ctx : QuantumContext B)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSE_ex : IsSingleEdge H)
    (hNoInactToUV : ∀ u v : BusLabel B, u ≠ v → H u v ≠ 0 →
      ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
        (r = u ∨ r = v) → a ≠ u → a ≠ v → l.toMatrix (x, r) (y, a) = 0) : False := by
  obtain ⟨u, v, huv, hSE⟩ := hSE_ex
  have hHuv : H u v ≠ 0 := by
    intro h0; apply hne; ext i j
    by_contra hij
    rcases hSE i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij h0
    · have hSym : H i j = star (H j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
      rw [hSym, h0, star_zero] at hij; exact hij rfl
  by_cases hSame : u.1 = v.1
  · exact iggi_a_singleEdge_sameOrder_noInact_false ctx wordLetters hLettersMem hCirc H hH hd hne hKern
      u v huv hSame hSE (hNoInactToUV u v huv hHuv)
  · exact iggi_a_branchB1_cross_false ctx wordLetters hLettersMem hCirc H hKern Ktilde f hCmpFull
      u v huv hHuv hSame (hNoInactToUV u v huv hHuv)

/-- **UNCONDITIONAL SCALAR-`Ktilde` `f`-NON-CONSTANCY ON `S₀` (`iggi_a_scalarK_f_nonconst_on_S0`):**
Whenever `Ktilde * ω = ω ∨ Ktilde * ω = -ω` (which holds automatically for EVERY pure product state
`r_op = 1`), `f` CANNOT be constant on `S₀` (otherwise `orderProj 0` lies in `span {D_r(T)}`,
placing `H` or a nonzero off-diagonal into the kernel or collapsing the native rank to `≤ 2|B|`!).
Specifically, `∑_{r ∈ S₀} D_r(T) = (1 ± diag(f)) / 2`, so if `f` is constant on `S₀`, then
`∑_{r ∈ S₀} D_r(T)` equals `orderProj 0` or `orderProj 1`, forcing `H ∈ K_H`? Wait: more precisely,
for every `X`, `Tr(orderProj 0 * X)` is ALREADY determined by `{Tr(D_r(T) * X)}`, contradicting
the linear independence of `orderProj 0` from `{D_r(T)}` (i.e. strict B2)! -/
theorem iggi_a_scalarK_f_nonconst_on_S0 (ctx : QuantumContext B)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hScalar : Ktilde * ctx.ω.matrix = ctx.ω.matrix ∨ Ktilde * ctx.ω.matrix = -ctx.ω.matrix)
    (hOrdIndep : ∃ X : BusMat B, (∀ r : BusLabel B, (compressedEffect ctx.ω.matrix ctx.T r * X).trace = 0) ∧
      (orderProj (B := B) 0 * X).trace ≠ 0) :
    ∃ b₀ b₁ : B, f (0, b₀) ≠ f (0, b₁) := by
  by_contra hConst; push_neg at hConst
  obtain ⟨b_ref⟩ := ‹Nonempty B›
  -- Take Path partial trace of `hCmpFull`: `∑ r, orderSign r • eff_r = Tr(Ktilde * ω) • diag(f)`!
  have hPtr : ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) • compressedEffect ctx.ω.matrix ctx.T r =
      (Ktilde * ctx.ω.matrix).trace • Matrix.diagonal f := by
    ext j i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have hRHS : ∑ q : Path, (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, j) (q, i) =
        (Ktilde * ctx.ω.matrix).trace * (if j = i then f j else 0) := by
      rw [hCmpFull]
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
    rw [← hRHS]
    have hRefl_def : reachedOrderReflection ctx =
        ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal (fun r : BusLabel B => if r.1 = 0 then (1 : ℂ) else -1)) * ctx.T := by
      unfold reachedOrderReflection; congr 1; congr 1
      ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hp : p₁ = p₂ <;> by_cases hj : j₁ = j₂
      · subst hp; subst hj; rcases j₁ with ⟨o, b⟩; fin_cases o <;> simp [outputOrderSign]
      · simp [outputOrderSign, hp, hj]
      · simp [outputOrderSign, hp, hj]
      · simp [outputOrderSign, hp, hj]
    have hZ_sum : ((1 : Matter) ⊗ₖ Matrix.diagonal (fun r : BusLabel B => if r.1 = 0 then (1 : ℂ) else -1)) =
        ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) • ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) := by
      ext ⟨x₁, l₁⟩ ⟨x₂, l₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single l₁]
      · by_cases hx : x₁ = x₂ <;> by_cases hl : l₁ = l₂ <;> simp [hx, hl]
      · intro r _ hr; simp [hr]
      · intro hm; exact (hm (Finset.mem_univ l₁)).elim
    have hT_split : reachedOrderReflection ctx =
        ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) •
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) := by
      rw [hRefl_def, hZ_sum, Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [hT_split, Finset.sum_mul]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    simp only [compressedEffect]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  -- Now `orderProj 0` is a linear combination of `∑ r, eff_r (= 1)` and `∑ r, orderSign r • eff_r`!
  let s : ℂ := (Ktilde * ctx.ω.matrix).trace * f (0, b_ref)
  have hs_pm : s = 1 ∨ s = -1 := by
    rcases hScalar with h | h <;> rcases hf (0, b_ref) with hf1 | hf1
    · left; simp [s, h, ctx.ω.trace_one, hf1]
    · right; simp [s, h, ctx.ω.trace_one, hf1]
    · right; simp [s, h, Matrix.trace_neg, ctx.ω.trace_one, hf1]
    · left; simp [s, h, Matrix.trace_neg, ctx.ω.trace_one, hf1]
  have hDiag_eq : (Ktilde * ctx.ω.matrix).trace • Matrix.diagonal f =
      s • ((2 : ℂ) • orderProj (B := B) 0 - (1 : BusMat B)) := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
      orderProj, smul_eq_mul]
    by_cases hEq : (c₁, b₁) = (c₂, b₂)
    · cases hEq
      simp only [↓reduceIte]
      fin_cases c₁ <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp only [Fin.isValue, ↓reduceIte, hConst b₁ b_ref, s]; ring
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_sub, mul_neg, mul_one, s]
        have hNeg : f (1, b₁) = -f (0, b_ref) := by
          have h1 := hOpp b₁; rw [hConst b₁ b_ref] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
        rw [hNeg]; ring
    · simp [hEq]
  obtain ⟨X, hX_eff, hX_ord⟩ := hOrdIndep
  have hTr1 : ((1 : BusMat B) * X).trace = 0 := by
    rw [← sum_compressedEffect_eq_one_le3 ctx, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun r _ => hX_eff r
  have hTrZ : ((s • ((2 : ℂ) • orderProj (B := B) 0 - (1 : BusMat B))) * X).trace = 0 := by
    rw [← hDiag_eq, ← hPtr, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun r _ => by rw [Matrix.smul_mul, Matrix.trace_smul, hX_eff r, smul_zero]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.trace_smul, hTr1, sub_zero, smul_eq_mul, smul_eq_mul] at hTrZ
  have hs_ne : s ≠ 0 := by rcases hs_pm with h | h <;> simp [h]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hOrd0 : (orderProj (B := B) 0 * X).trace = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hTrZ).resolve_left hs_ne)).resolve_left h2_ne
  exact hX_ord hOrd0

end AllOpRankBarriers

/-! ## Section 3: Order-Graded Clocked Slice Lifting & `r_op = 3` Dichotomy (ZERO `hNoCross`) -/

section ClockedSliceAndOpRank3

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Raw conditional Alice slice span `𝒮_A(ω) ⊆ M₂(ℂ)`. -/
def sliceSpanA (ω : Matter) : Submodule ℂ QMat :=
  Submodule.span ℂ { M : QMat | ∃ b₁ b₂ : Qubit, M = siteASlice ω b₁ b₂ }

/-- Order-`(c₁, c₂)` clock-lifted conditional Alice slice span `V_A^{(c₁, c₂)} ⊆ M₂(ℂ)`. -/
def clockedSliceSpanA (ctx : QuantumContext B) (c₁ c₂ : Qubit) : Submodule ℂ QMat :=
  Submodule.span ℂ
    ({ M : QMat | ∃ (s : ℕ) (b₁ b₂ : Qubit),
        M = (ctx.LA c₁ ^ s) * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂ ^ s)ᴴ } ∪
     { M : QMat | ∃ (s : ℕ) (b₁ b₂ : Qubit),
        M = ((ctx.LA c₁ ^ s)ᴴ) * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂ ^ s) })

/-- Full order-graded clocked Alice slice span (`V_A^{(c₁, c₂)} = ⊤` for all `c₁, c₂`). -/
def HasClockedFullSliceA (ctx : QuantumContext B) : Prop :=
  ∀ c₁ c₂ : Qubit, clockedSliceSpanA ctx c₁ c₂ = ⊤

/-- Full order-graded clocked Bob slice span via exact `A ↔ B` symmetry `ctx.swap`. -/
def HasClockedFullSliceB (ctx : QuantumContext B) : Prop :=
  HasClockedFullSliceA ctx.swap

private lemma pow_unitary_left_iggi (U : QMat) (hU : Uᴴ * U = 1) (s : ℕ) :
    (U ^ s)ᴴ * U ^ s = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n)ᴴ,
      ih, Matrix.one_mul, hU]

private lemma pow_unitary_right_iggi (U : QMat) (hU : U * Uᴴ = 1) (s : ℕ) :
    U ^ s * (U ^ s)ᴴ = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ n),
      ih, Matrix.one_mul, hU]

private lemma pow_mem_G_iggi (ctx : QuantumContext B) {W : Gate B} (hW : W ∈ ctx.G) (s : ℕ) :
    W ^ s ∈ ctx.G := by
  induction s with
  | zero => simpa using ctx.hG_one
  | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ hW

private lemma sharedTemporalOp_apply_iggi (ctx : QuantumContext B)
    (p₁ p₂ : Path) (m₁ m₂ : BusLabel B) :
    sharedTemporalOp (B := B) ctx.LA ctx.LB (p₁, m₁) (p₂, m₂) =
      if m₁ = m₂ then (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1) p₁ p₂ else 0 := by
  simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply]
  by_cases hm : m₁ = m₂
  · subst hm; simp only [↓reduceIte]
    rw [Finset.sum_eq_single m₁.1]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hm0; exact (hm0 (Finset.mem_univ m₁.1)).elim
  · simp only [hm, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma sharedTemporalOp_pow_apply_iggi (ctx : QuantumContext B) (s : ℕ)
    (p₁ p₂ : Path) (m₁ m₂ : BusLabel B) :
    ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s) (p₁, m₁) (p₂, m₂) =
      if m₁ = m₂ then ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ p₂ else 0 := by
  induction s generalizing p₁ p₂ m₁ m₂ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq, Matrix.one_kronecker_one]
    by_cases hm : m₁ = m₂
    · subst hm; simp
    · simp [hm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B), ih, sharedTemporalOp_apply_iggi]
    by_cases hm : m₁ = m₂
    · subst hm; simp only [↓reduceIte]
      have hInner (q : Path) :
          (∑ k : BusLabel B,
            (if m₁ = k then ((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) p₁ q else 0) *
            (if k = m₁ then (ctx.LA k.1 ⊗ₖ ctx.LB k.1) q p₂ else 0)) =
          ((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) p₁ q * (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1) q p₂ := by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm0; exact (hm0 (Finset.mem_univ m₁)).elim
      simp_rw [hInner]
      change (((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) * (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1)) p₁ p₂ = _
      rw [← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : m₁ = k
      · subst h1; simp [hm]
      · simp [h1]

private lemma sharedTemporalOp_pow_conj_orderPure_iggi (ctx : QuantumContext B) (s : ℕ)
    (c₁ c₂ : Qubit) (X : BusMat B)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C₁ : Matter := (ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)
    let C₂ : Matter := (ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s)
    (D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (D ^ s)ᴴ = (C₁ * ctx.ω.matrix * C₂ᴴ) ⊗ₖ X := by
  intro D C₁ C₂
  ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
  have h1 : (D ^ s * (ctx.ω.matrix ⊗ₖ X) * (D ^ s)ᴴ) (p₁, m₁) (p₂, m₂) =
      ∑ q₂ : Path, ∑ k₂ : BusLabel B,
        (∑ q₁ : Path, ∑ k₁ : BusLabel B,
          (D ^ s) (p₁, m₁) (q₁, k₁) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) *
        star ((D ^ s) (p₂, m₂) (q₂, k₂)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [h1]
  have hInner (q₂ : Path) (k₂ : BusLabel B) :
      (∑ q₁ : Path, ∑ k₁ : BusLabel B,
        (D ^ s) (p₁, m₁) (q₁, k₁) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) =
      (∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) * X m₁ k₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single m₁]
    · simp [D, sharedTemporalOp_pow_apply_iggi, mul_assoc]
    · intro k₁ _ hk; simp [D, sharedTemporalOp_pow_apply_iggi, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ m₁)).elim
  simp_rw [hInner]
  have hOuter :
      (∑ q₂ : Path, ∑ k₂ : BusLabel B,
        ((∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) * X m₁ k₂) *
          star ((D ^ s) (p₂, m₂) (q₂, k₂))) =
      (∑ q₂ : Path,
        (∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) *
          star (((ctx.LA m₂.1 ^ s) ⊗ₖ (ctx.LB m₂.1 ^ s)) p₂ q₂)) * X m₁ m₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single m₂]
    · simp [D, sharedTemporalOp_pow_apply_iggi, mul_assoc, mul_comm, mul_left_comm]
    · intro k₂ _ hk; simp [D, sharedTemporalOp_pow_apply_iggi, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ m₂)).elim
  rw [hOuter]
  by_cases hX0 : X m₁ m₂ = 0
  · simp [hX0]
  · obtain ⟨hc₁, hc₂⟩ := hPure m₁ m₂ hX0
    subst hc₁; subst hc₂
    simp only [C₁, C₂, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma sharedTemporalOp_adj_pow_conj_orderPure_iggi (ctx : QuantumContext B) (s : ℕ)
    (c₁ c₂ : Qubit) (X : BusMat B)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C₁ : Matter := (ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)
    let C₂ : Matter := (ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s)
    (Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (Dᴴ ^ s)ᴴ = (C₁ᴴ * ctx.ω.matrix * C₂) ⊗ₖ X := by
  intro D C₁ C₂
  have hAdj : Dᴴ ^ s = (D ^ s)ᴴ := (Matrix.conjTranspose_pow D s).symm
  rw [hAdj, Matrix.conjTranspose_conjTranspose]
  ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
  have h1 : ((D ^ s)ᴴ * (ctx.ω.matrix ⊗ₖ X) * D ^ s) (p₁, m₁) (p₂, m₂) =
      ∑ q₂ : Path, ∑ k₂ : BusLabel B,
        (∑ q₁ : Path, ∑ k₁ : BusLabel B,
          star ((D ^ s) (q₁, k₁) (p₁, m₁)) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) *
        (D ^ s) (q₂, k₂) (p₂, m₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [h1]
  have hInner (q₂ : Path) (k₂ : BusLabel B) :
      (∑ q₁ : Path, ∑ k₁ : BusLabel B,
        star ((D ^ s) (q₁, k₁) (p₁, m₁)) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) =
      (∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) * X m₁ k₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single m₁]
    · simp [D, sharedTemporalOp_pow_apply_iggi, mul_assoc]
    · intro k₁ _ hk; simp [D, sharedTemporalOp_pow_apply_iggi, hk]
    · intro hm; exact (hm (Finset.mem_univ m₁)).elim
  simp_rw [hInner]
  have hOuter :
      (∑ q₂ : Path, ∑ k₂ : BusLabel B,
        ((∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) * X m₁ k₂) *
          (D ^ s) (q₂, k₂) (p₂, m₂)) =
      (∑ q₂ : Path,
        (∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) *
          ((ctx.LA m₂.1 ^ s) ⊗ₖ (ctx.LB m₂.1 ^ s)) q₂ p₂) * X m₁ m₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single m₂]
    · simp [D, sharedTemporalOp_pow_apply_iggi, mul_assoc, mul_comm, mul_left_comm]
    · intro k₂ _ hk; simp [D, sharedTemporalOp_pow_apply_iggi, hk]
    · intro hm; exact (hm (Finset.mem_univ m₂)).elim
  rw [hOuter]
  by_cases hX0 : X m₁ m₂ = 0
  · simp [hX0]
  · obtain ⟨hc₁, hc₂⟩ := hPure m₁ m₂ hX0
    subst hc₁; subst hc₂
    simp only [C₁, C₂, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **ORDER-GRADED CLOCKED SLICE LIFTING (`clockedSliceSpanA_siteA_orderPure_ann`, ZERO `hNoCross`):**
For ANY `localLiftA g ∈ ctx.G`, ANY order-`(c₁, c₂)`-pure kernel probe `X ∈ InQuantumShadowKernel`,
and ANY `S ∈ clockedSliceSpanA ctx c₁ c₂`, the bus-traced Alice matrix vanishes identically. -/
theorem clockedSliceSpanA_siteA_orderPure_ann (ctx : QuantumContext B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c₁ c₂ : Qubit) (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂)
    (S : QMat) (hS : S ∈ clockedSliceSpanA ctx c₁ c₂) (a₁ a₂ : Qubit) :
    ∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
      g (a₁, r) (q₁, i) * S q₁ q₂ * X i j * star (g (a₂, r) (q₂, j)) = 0 := by
  let L : QMat →ₗ[ℂ] ℂ :=
    { toFun := fun M =>
        ∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          g (a₁, r) (q₁, i) * M q₁ q₂ * X i j * star (g (a₂, r) (q₂, j))
      map_add' := fun M₁ M₂ => by
        simp only [Matrix.add_apply]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
  suffices hLe : clockedSliceSpanA ctx c₁ c₂ ≤ LinearMap.ker L from hLe hS
  rw [clockedSliceSpanA, Submodule.span_le]
  have hFromConj : ∀ (V₁ V₂ U₁ U₂ : QMat),
      U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      partialTraceRight (localLiftA g *
        (((V₁ ⊗ₖ U₁) * ctx.ω.matrix * (V₂ ⊗ₖ U₂)ᴴ) ⊗ₖ X) * (localLiftA g)ᴴ) = 0 →
      ∀ b₁ b₂ : Qubit, L (V₁ * siteASlice ctx.ω.matrix b₁ b₂ * V₂ᴴ) = 0 := by
    intro V₁ V₂ U₁ U₂ hU₁ hU₂ hAnn0 b₁ b₂
    let Ω : Matter := (V₁ ⊗ₖ U₁) * ctx.ω.matrix * (V₂ ⊗ₖ U₂)ᴴ
    have hBlock (q₁ y₁' q₂ y₂' : Qubit) :
        Ω (q₁, y₁') (q₂, y₂') =
        ∑ d₁ : Qubit, ∑ d₂ : Qubit, U₁ y₁' d₁ * star (U₂ y₂' d₂) *
          (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ) q₁ q₂ := by
      dsimp only [Ω]
      have hL1 : ((V₁ ⊗ₖ U₁) * ctx.ω.matrix * (V₂ ⊗ₖ U₂)ᴴ) (q₁, y₁') (q₂, y₂') =
          ∑ x₂ : Qubit, ∑ d₂ : Qubit, ∑ x₁ : Qubit, ∑ d₁ : Qubit,
            (V₁ q₁ x₁ * U₁ y₁' d₁) * ctx.ω.matrix (x₁, d₁) (x₂, d₂) *
              (star (V₂ q₂ x₂) * star (U₂ y₂' d₂)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), star_mul']
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => by rw [Finset.sum_mul]
      have hR1 :
          (∑ d₁ : Qubit, ∑ d₂ : Qubit, U₁ y₁' d₁ * star (U₂ y₂' d₂) *
            (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ) q₁ q₂) =
          ∑ d₁ : Qubit, ∑ d₂ : Qubit, ∑ x₂ : Qubit, ∑ x₁ : Qubit,
            (V₁ q₁ x₁ * U₁ y₁' d₁) * ctx.ω.matrix (x₁, d₁) (x₂, d₂) *
              (star (V₂ q₂ x₂) * star (U₂ y₂' d₂)) := by
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteASlice, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by ring
      rw [hL1, hR1]; simp only [Fin.sum_univ_two]; ring
    have hEntry (y₁ y₂ : Qubit) :
        ∑ d₁ : Qubit, ∑ d₂ : Qubit,
          U₁ y₁ d₁ * star (U₂ y₂ d₂) * L (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ) = 0 := by
      have h0 := congrFun (congrFun hAnn0 (a₁, y₁)) (a₂, y₂)
      simp only [partialTraceRight, Matrix.zero_apply] at h0
      rw [← h0]
      change _ = ∑ r : BusLabel B, (localLiftA g * (Ω ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, y₁), r) ((a₂, y₂), r)
      have hRHS_entry (r : BusLabel B) :
          (localLiftA g * (Ω ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, y₁), r) ((a₂, y₂), r) =
          ∑ d₁ : Qubit, ∑ d₂ : Qubit, U₁ y₁ d₁ * star (U₂ y₂ d₂) *
            (∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
              g (a₁, r) (q₁, i) * (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ) q₁ q₂ *
                X i j * star (g (a₂, r) (q₂, j))) := by
        have hExp :
            (localLiftA g * (Ω ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, y₁), r) ((a₂, y₂), r) =
            ∑ q₂ : Qubit, ∑ j : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B,
              g (a₁, r) (q₁, i) * Ω (q₁, y₁) (q₂, y₂) * X i j * star (g (a₂, r) (q₂, j)) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
            HeadlineShadowGQFTExclusion.localLiftA_apply]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_eq_single y₂]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [↓reduceIte, one_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single y₁]
            · refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
            · intro y₁' _ hy; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hy]
            · intro hm; exact (hm (Finset.mem_univ y₁)).elim
          · intro y₂' _ hy; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hy]
          · intro hm; exact (hm (Finset.mem_univ y₂)).elim
        rw [hExp]
        simp_rw [hBlock, Finset.mul_sum, Finset.sum_mul]
        simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
        have hSwapIJ (f : BusLabel B → BusLabel B → ℂ) :
            (∑ j : BusLabel B, ∑ i : BusLabel B, f i j) = ∑ i : BusLabel B, ∑ j : BusLabel B, f i j :=
          Finset.sum_comm
        simp_rw [← Finset.sum_add_distrib]
        rw [hSwapIJ]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hRHS_entry]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Finset.mul_sum]; rfl
    have hSum : ∑ y₁ : Qubit, ∑ y₂ : Qubit, star (U₁ y₁ b₁) * U₂ y₂ b₂ *
        (∑ d₁ : Qubit, ∑ d₂ : Qubit,
          U₁ y₁ d₁ * star (U₂ y₂ d₂) * L (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ)) = 0 :=
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by rw [hEntry y₁ y₂, mul_zero]
    have hSimp : ∑ y₁ : Qubit, ∑ y₂ : Qubit, star (U₁ y₁ b₁) * U₂ y₂ b₂ *
        (∑ d₁ : Qubit, ∑ d₂ : Qubit,
          U₁ y₁ d₁ * star (U₂ y₂ d₂) * L (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ)) =
        L (V₁ * siteASlice ctx.ω.matrix b₁ b₂ * V₂ᴴ) := by
      have hRearr :
          (∑ y₁ : Qubit, ∑ y₂ : Qubit, star (U₁ y₁ b₁) * U₂ y₂ b₂ *
            (∑ d₁ : Qubit, ∑ d₂ : Qubit,
              U₁ y₁ d₁ * star (U₂ y₂ d₂) * L (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ))) =
          ∑ d₁ : Qubit, ∑ d₂ : Qubit,
            (∑ y₁ : Qubit, star (U₁ y₁ b₁) * U₁ y₁ d₁) *
            (∑ y₂ : Qubit, star (U₂ y₂ d₂) * U₂ y₂ b₂) *
            L (V₁ * siteASlice ctx.ω.matrix d₁ d₂ * V₂ᴴ) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hRearr]
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single b₂]
        · have h1 : ∑ y₁ : Qubit, star (U₁ y₁ b₁) * U₁ y₁ b₁ = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₁ b₁) b₁
          have h2 : ∑ y₂ : Qubit, star (U₂ y₂ b₂) * U₂ y₂ b₂ = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₂ b₂) b₂
          rw [h1, h2, one_mul, one_mul]
        · intro d₂ _ hd₂
          have h2 : ∑ y₂ : Qubit, star (U₂ y₂ d₂) * U₂ y₂ b₂ = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hd₂] using congrFun (congrFun hU₂ d₂) b₂
          rw [h2, mul_zero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · intro d₁ _ hd₁
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        have h1 : ∑ y₁ : Qubit, star (U₁ y₁ b₁) * U₁ y₁ d₁ = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hd₁] using congrFun (congrFun hU₁ b₁) d₁
        rw [h1, zero_mul, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    exact hSimp.symm.trans hSum
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  rintro M (⟨s, b₁, b₂, rfl⟩ | ⟨s, b₁, b₂, rfl⟩)
  · show L (ctx.LA c₁ ^ s * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂ ^ s)ᴴ) = 0
    have hDs : D ^ s ∈ ctx.G := pow_mem_G_iggi ctx ctx.hD_mem s
    have hW : localLiftA g * D ^ s ∈ ctx.G := ctx.hG_mul _ hg _ hDs
    have hAnn := (ctx.hAnn _ hW X hX).1
    have hConj : (localLiftA g * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g * D ^ s)ᴴ =
        localLiftA g * ((((ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)) * ctx.ω.matrix *
          ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))ᴴ) ⊗ₖ X) * (localLiftA g)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      calc _ = localLiftA g * ((D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (D ^ s)ᴴ) * (localLiftA g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [sharedTemporalOp_pow_conj_orderPure_iggi ctx s c₁ c₂ X hPure]
    rw [hConj] at hAnn
    exact hFromConj (ctx.LA c₁ ^ s) (ctx.LA c₂ ^ s) (ctx.LB c₁ ^ s) (ctx.LB c₂ ^ s)
      (pow_unitary_left_iggi _ (ctx.hLB_unit c₁).1 s)
      (pow_unitary_left_iggi _ (ctx.hLB_unit c₂).1 s) hAnn b₁ b₂
  · show L ((ctx.LA c₁ ^ s)ᴴ * siteASlice ctx.ω.matrix b₁ b₂ * ctx.LA c₂ ^ s) = 0
    have hDhs : Dᴴ ^ s ∈ ctx.G := pow_mem_G_iggi ctx (ctx.hG_adj D ctx.hD_mem) s
    have hW : localLiftA g * Dᴴ ^ s ∈ ctx.G := ctx.hG_mul _ hg _ hDhs
    have hAnn := (ctx.hAnn _ hW X hX).1
    have hConj : (localLiftA g * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g * Dᴴ ^ s)ᴴ =
        localLiftA g * ((((ctx.LA c₁ ^ s)ᴴ ⊗ₖ (ctx.LB c₁ ^ s)ᴴ) * ctx.ω.matrix *
          ((ctx.LA c₂ ^ s)ᴴ ⊗ₖ (ctx.LB c₂ ^ s)ᴴ)ᴴ) ⊗ₖ X) * (localLiftA g)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      calc _ = localLiftA g * ((Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (Dᴴ ^ s)ᴴ) * (localLiftA g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = localLiftA g * ((((ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s))ᴴ * ctx.ω.matrix *
              ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))) ⊗ₖ X) * (localLiftA g)ᴴ := by
            rw [sharedTemporalOp_adj_pow_conj_orderPure_iggi ctx s c₁ c₂ X hPure]
        _ = _ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [hConj] at hAnn
    have hEq := hFromConj (ctx.LA c₁ ^ s)ᴴ (ctx.LA c₂ ^ s)ᴴ (ctx.LB c₁ ^ s)ᴴ (ctx.LB c₂ ^ s)ᴴ
      (by rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right_iggi _ (ctx.hLB_unit c₁).2 s)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact pow_unitary_right_iggi _ (ctx.hLB_unit c₂).2 s)
      hAnn b₁ b₂
    simpa only [Matrix.conjTranspose_conjTranspose] using hEq

/-- **FULL RANK-4 NON-EDGE `colVec` ORTHOGONALITY UNDER `clockedSliceSpanA ctx a.1 b.1 = ⊤` (ZERO `hNoCross`):** -/
theorem clockedFullSlice_nonedge_colVec_orth_A (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (a b : BusLabel B) (hab : a ≠ b) (hHba : H b a = 0)
    (hFull : clockedSliceSpanA ctx a.1 b.1 = ⊤)
    (p q x y : Qubit) :
    ∑ r : BusLabel B, g (p, r) (x, a) * star (g (q, r) (y, b)) = 0 := by
  let X : BusMat B := Matrix.single a b (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [X, Matrix.single_apply]
      split_ifs with h
      · exact (hab (h.1.trans h.2.symm)).elim
      · rfl
    · simpa [X, trace_mul_single_le3] using hHba
  have hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = a.1 ∧ j.1 = b.1 := by
    intro i j hij
    simp only [X, Matrix.single_apply] at hij
    split_ifs at hij with h
    · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exact (hij rfl).elim
  let E : QMat := Matrix.single x y (1 : ℂ)
  have hEMem : E ∈ clockedSliceSpanA ctx a.1 b.1 := by rw [hFull]; trivial
  have hAnn := clockedSliceSpanA_siteA_orderPure_ann ctx g hg a.1 b.1 X hX hPure E hEMem p q
  rw [← hAnn]
  refine Finset.sum_congr rfl fun r _ => ?_
  symm
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single b]
        · simp [E, X]
        · intro j _ hj; simp [X, Ne.symm hj]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro q₂ _ hq₂; refine Finset.sum_eq_zero fun j _ => by simp [E, Ne.symm hq₂]
      · intro hm; exact (hm (Finset.mem_univ y)).elim
    · intro i _ hi; refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun j _ => by simp [X, Ne.symm hi]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · intro q₁ _ hq₁; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q₂ _ =>
      Finset.sum_eq_zero fun j _ => by simp [E, Ne.symm hq₁]
  · intro hm; exact (hm (Finset.mem_univ x)).elim

/-- Exact `A ↔ B` mirror of `clockedFullSlice_nonedge_colVec_orth_A`. -/
theorem clockedFullSlice_nonedge_colVec_orth_B (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
    (a b : BusLabel B) (hab : a ≠ b) (hHba : H b a = 0)
    (hFull : clockedSliceSpanA ctx.swap a.1 b.1 = ⊤)
    (p q x y : Qubit) :
    ∑ r : BusLabel B, h (p, r) (x, a) * star (h (q, r) (y, b)) = 0 :=
  clockedFullSlice_nonedge_colVec_orth_A ctx.swap H (ctx_swap_kern ctx H hKern)
    h (ctx_swap_liftA_mem ctx h hh) a b hab hHba hFull p q x y

/-- **EVERY `r_op = 3` ANNIHILATOR IS STRICTLY INDEFINITE (`det N ≠ 0`):**
If `dim(sliceSpanA ω) = 3` (`∀ M, M ∈ sliceSpanA ω ↔ Tr(N * M) = 0`) for a nonzero Hermitian `N`,
then `N.det ≠ 0` (otherwise `N` is rank-1 semidefinite, forcing `ω` to be a pure-Alice product state
of operator-Schmidt rank `1`, contradicting `dim(sliceSpanA ω) = 3`!). -/
theorem oprank3_annihilator_det_ne_zero (ω : Density Path)
    (N : QMat) (hNh : N.IsHermitian) (hN_ne : N ≠ 0)
    (hAnn_iff : ∀ M : QMat, M ∈ sliceSpanA ω.matrix ↔ (N * M).trace = 0) :
    N.det ≠ 0 := by
  intro hDet0
  -- Diagonalize Hermitian `N = U * diag(lam) * Uᴴ`; since `det N = 0` and `N ≠ 0`, one eigenvalue is `0`!
  let U : QMat := (hNh.eigenvectorUnitary : QMat)
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hNh.eigenvectorUnitary.property
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hNh.eigenvectorUnitary.property
  let lam : Qubit → ℝ := hNh.eigenvalues
  have hN_eq : N = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    ext i j
    have h1 := congrFun (congrFun hNh.spectral_theorem i) j
    simpa [U, lam, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1
  have hDetU : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hUr, Matrix.det_one]
  have hDetD : (lam 0 : ℂ) * (lam 1 : ℂ) = 0 := by
    have h1 : N.det = (U.det * Uᴴ.det) * (Matrix.diagonal (fun i => (lam i : ℂ))).det := by
      rw [hN_eq, Matrix.det_mul, Matrix.det_mul]; ring
    rw [hDet0, hDetU, one_mul] at h1
    simpa [Matrix.det_diagonal, Fin.prod_univ_two] using h1.symm
  have hLam_ne : lam 0 ≠ 0 ∨ lam 1 ≠ 0 := by
    by_contra h0; push_neg at h0
    apply hN_ne; rw [hN_eq]
    have hD0 : Matrix.diagonal (fun i : Qubit => (lam i : ℂ)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  let τ : Matter := (Uᴴ ⊗ₖ (1 : QMat)) * ω.matrix * (U ⊗ₖ (1 : QMat))
  have hτ_psd : τ.PosSemidef := by
    have hAdj : (Uᴴ ⊗ₖ (1 : QMat))ᴴ = U ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    rw [show τ = (Uᴴ ⊗ₖ (1 : QMat)) * ω.matrix * (Uᴴ ⊗ₖ (1 : QMat))ᴴ by rw [hAdj]]
    exact ω.positive.mul_mul_conjTranspose_same _
  have hSlice_τ (b₁ b₂ : Qubit) : siteASlice τ b₁ b₂ = Uᴴ * siteASlice ω.matrix b₁ b₂ * U := by
    ext a₁ a₂
    simp only [siteASlice, τ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one]; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    · intro d _ hd; simp [hd]
    · intro hm; exact (hm (Finset.mem_univ b₂)).elim
  have hAnn_τ (b₁ b₂ : Qubit) : (lam 0 : ℂ) * τ (0, b₁) (0, b₂) + (lam 1 : ℂ) * τ (1, b₁) (1, b₂) = 0 := by
    have hIn : siteASlice ω.matrix b₁ b₂ ∈ sliceSpanA ω.matrix :=
      Submodule.subset_span ⟨b₁, b₂, rfl⟩
    have h0 := (hAnn_iff _).mp hIn
    have hTr0 : (Matrix.diagonal (fun i => (lam i : ℂ)) * siteASlice τ b₁ b₂).trace = 0 := by
      rw [hSlice_τ]
      calc (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice ω.matrix b₁ b₂ * U)).trace
          = ((Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice ω.matrix b₁ b₂)) * U).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * siteASlice ω.matrix b₁ b₂))).trace :=
            Matrix.trace_mul_comm _ U
        _ = ((U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * siteASlice ω.matrix b₁ b₂).trace := by
            simp only [Matrix.mul_assoc]
        _ = (N * siteASlice ω.matrix b₁ b₂).trace := by rw [← hN_eq]
        _ = 0 := h0
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, siteASlice, Fin.sum_univ_two] using hTr0
  -- One of `lam 0 = 0, lam 1 ≠ 0` or `lam 1 = 0, lam 0 ≠ 0` holds ⇒ `τ` has 0 on one Alice sector,
  -- hence `U * E_{0,1} * Uᴴ` is ALSO annihilated by all `siteASlice`, contradicting `hAnn_iff`!
  rcases mul_eq_zero.mp hDetD with h0 | h1
  · have hL0 : lam 0 = 0 := Complex.ofReal_eq_zero.mp h0
    have hL1 : lam 1 ≠ 0 := hLam_ne.resolve_left (not_not.mpr hL0)
    have hτ1 : ∀ b₁ b₂, τ (1, b₁) (1, b₂) = 0 := fun b₁ b₂ => by
      have h := hAnn_τ b₁ b₂; rw [hL0, Complex.ofReal_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL1)
    have hE01_ann : ∀ b₁ b₂ : Qubit, (siteASlice τ b₁ b₂) 0 1 = 0 := fun b₁ b₂ => by
      have h2 := congrFun (congrFun hτ_psd.isHermitian.eq (0, b₁)) (1, b₂)
      simp only [Matrix.conjTranspose_apply] at h2
      have h3 := psd_offdiag_zero_of_diag_zero τ hτ_psd (1, b₂) (0, b₁) (hτ1 b₂ b₂)
      change τ (0, b₁) (1, b₂) = 0; rw [← h2, h3, star_zero]
    -- `M₀ := U * Matrix.single 0 1 1 * Uᴴ` satisfies `(N * M₀).trace = 0`, so `M₀ ∈ sliceSpanA ω`,
    -- yet every `S ∈ sliceSpanA ω` has `(Uᴴ * S * U) 0 1 = 0`, whereas `(Uᴴ * M₀ * U) 0 1 = 1`!
    let M₀ : QMat := U * Matrix.single 0 1 (1 : ℂ) * Uᴴ
    have hM₀_in : M₀ ∈ sliceSpanA ω.matrix := by
      rw [hAnn_iff]
      calc (N * M₀).trace
          = ((U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * (U * Matrix.single 0 1 (1 : ℂ) * Uᴴ)).trace := by
            rw [← hN_eq]
        _ = (U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) * Matrix.single 0 1 (1 : ℂ) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single 0 1 (1 : ℂ)).trace := by
            rw [hUl, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
              hUl, Matrix.one_mul]
        _ = 0 := by simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two]
    let φ : QMat →ₗ[ℂ] ℂ :=
      { toFun := fun S => (Uᴴ * S * U) 0 1
        map_add' := fun S₁ S₂ => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c S => by simp }
    have hLe : sliceSpanA ω.matrix ≤ LinearMap.ker φ := by
      rw [sliceSpanA, Submodule.span_le]
      rintro _ ⟨b₁, b₂, rfl⟩
      show (Uᴴ * siteASlice ω.matrix b₁ b₂ * U) 0 1 = 0
      rw [← hSlice_τ]; exact hE01_ann b₁ b₂
    have h01 : (Uᴴ * M₀ * U) 0 1 = 0 := hLe hM₀_in
    have hSimp : Uᴴ * M₀ * U = Matrix.single 0 1 (1 : ℂ) := by
      calc Uᴴ * M₀ * U = (Uᴴ * U) * Matrix.single 0 1 (1 : ℂ) * (Uᴴ * U) := by
            simp only [M₀, Matrix.mul_assoc]
        _ = _ := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    rw [hSimp] at h01; simp at h01
  · have hL1 : lam 1 = 0 := Complex.ofReal_eq_zero.mp h1
    have hL0 : lam 0 ≠ 0 := hLam_ne.resolve_right (not_not.mpr hL1)
    have hτ0 : ∀ b₁ b₂, τ (0, b₁) (0, b₂) = 0 := fun b₁ b₂ => by
      have h := hAnn_τ b₁ b₂; rw [hL1, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL0)
    have hE01_ann : ∀ b₁ b₂ : Qubit, (siteASlice τ b₁ b₂) 0 1 = 0 := fun b₁ b₂ =>
      psd_offdiag_zero_of_diag_zero τ hτ_psd (0, b₁) (1, b₂) (hτ0 b₁ b₁)
    let M₀ : QMat := U * Matrix.single 0 1 (1 : ℂ) * Uᴴ
    have hM₀_in : M₀ ∈ sliceSpanA ω.matrix := by
      rw [hAnn_iff]
      calc (N * M₀).trace
          = ((U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * (U * Matrix.single 0 1 (1 : ℂ) * Uᴴ)).trace := by
            rw [← hN_eq]
        _ = (U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) * Matrix.single 0 1 (1 : ℂ) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single 0 1 (1 : ℂ)).trace := by
            rw [hUl, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
              hUl, Matrix.one_mul]
        _ = 0 := by simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two]
    let φ : QMat →ₗ[ℂ] ℂ :=
      { toFun := fun S => (Uᴴ * S * U) 0 1
        map_add' := fun S₁ S₂ => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c S => by simp }
    have hLe : sliceSpanA ω.matrix ≤ LinearMap.ker φ := by
      rw [sliceSpanA, Submodule.span_le]
      rintro _ ⟨b₁, b₂, rfl⟩
      show (Uᴴ * siteASlice ω.matrix b₁ b₂ * U) 0 1 = 0
      rw [← hSlice_τ]; exact hE01_ann b₁ b₂
    have h01 : (Uᴴ * M₀ * U) 0 1 = 0 := hLe hM₀_in
    have hSimp : Uᴴ * M₀ * U = Matrix.single 0 1 (1 : ℂ) := by
      calc Uᴴ * M₀ * U = (Uᴴ * U) * Matrix.single 0 1 (1 : ℂ) * (Uᴴ * U) := by
            simp only [M₀, Matrix.mul_assoc]
        _ = _ := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    rw [hSimp] at h01; simp at h01

private lemma annihilator_eigen_of_clockedSpan_ne_top_iggi (ctx : QuantumContext B)
    (c₁ c₂ : Qubit) (N : QMat) (hN_ne : N ≠ 0)
    (hAnn_iff : ∀ M : QMat, M ∈ sliceSpanA ctx.ω.matrix ↔ (N * M).trace = 0)
    (hNeTop : clockedSliceSpanA ctx c₁ c₂ ≠ ⊤) :
    ∃ μ : ℂ, (ctx.LA c₂)ᴴ * N * ctx.LA c₁ = μ • N := by
  have hSub : sliceSpanA ctx.ω.matrix ≤ clockedSliceSpanA ctx c₁ c₂ := by
    rw [sliceSpanA, Submodule.span_le]
    rintro _ ⟨b₁, b₂, rfl⟩
    apply Submodule.subset_span; left; refine ⟨0, b₁, b₂, ?_⟩; simp
  have hEq : clockedSliceSpanA ctx c₁ c₂ = sliceSpanA ctx.ω.matrix := by
    by_contra hne
    have hStrict : sliceSpanA ctx.ω.matrix < clockedSliceSpanA ctx c₁ c₂ := lt_of_le_of_ne hSub (Ne.symm hne)
    obtain ⟨M₀, hM₀C, hM₀N⟩ := SetLike.exists_of_lt hStrict
    have hTrNe : (N * M₀).trace ≠ 0 := fun h0 => hM₀N ((hAnn_iff M₀).mpr h0)
    apply hNeTop; rw [eq_top_iff]; intro M _
    let α : ℂ := (N * M).trace / (N * M₀).trace
    have hDiff : M - α • M₀ ∈ sliceSpanA ctx.ω.matrix := by
      rw [hAnn_iff, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      dsimp only [α]; field_simp [hTrNe]; ring
    have hDecomp : M = (M - α • M₀) + α • M₀ := by abel
    rw [hDecomp]; exact Submodule.add_mem _ (hSub hDiff) (Submodule.smul_mem _ α hM₀C)
  have hKerSub : ∀ M : QMat, (N * M).trace = 0 → (((ctx.LA c₂)ᴴ * N * ctx.LA c₁) * M).trace = 0 := by
    intro M hM
    have hMin : M ∈ sliceSpanA ctx.ω.matrix := (hAnn_iff M).mpr hM
    let Φ : QMat →ₗ[ℂ] QMat :=
      { toFun := fun X => ctx.LA c₁ * X * (ctx.LA c₂)ᴴ
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    have hPhiLe : sliceSpanA ctx.ω.matrix ≤ (clockedSliceSpanA ctx c₁ c₂).comap Φ := by
      rw [sliceSpanA, Submodule.span_le]
      rintro _ ⟨b₁, b₂, rfl⟩
      show ctx.LA c₁ * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂)ᴴ ∈ clockedSliceSpanA ctx c₁ c₂
      apply Submodule.subset_span; left; refine ⟨1, b₁, b₂, ?_⟩; simp
    have hInS : ctx.LA c₁ * M * (ctx.LA c₂)ᴴ ∈ sliceSpanA ctx.ω.matrix := by rw [← hEq]; exact hPhiLe hMin
    have hTr0 := (hAnn_iff _).mp hInS
    calc (((ctx.LA c₂)ᴴ * N * ctx.LA c₁) * M).trace
        = ((ctx.LA c₂)ᴴ * (N * ctx.LA c₁ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((N * ctx.LA c₁ * M) * (ctx.LA c₂)ᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (N * (ctx.LA c₁ * M * (ctx.LA c₂)ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hTr0
  have hN_pair : (N * Nᴴ).trace ≠ 0 := fun h0 => hN_ne (eq_zero_of_trace_mul_conjTranspose_eq_zero N h0)
  let N' : QMat := (ctx.LA c₂)ᴴ * N * ctx.LA c₁
  let μ : ℂ := (N' * Nᴴ).trace / (N * Nᴴ).trace
  refine ⟨μ, ?_⟩
  have hAllZero (M : QMat) : ((N' - μ • N) * M).trace = 0 := by
    let β : ℂ := (N * M).trace / (N * Nᴴ).trace
    have hM0 : (N * (M - β • Nᴴ)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      dsimp only [β]; field_simp [hN_pair]; ring
    have hN'0 : (N' * (M - β • Nᴴ)).trace = 0 := hKerSub _ hM0
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hN'0
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h1 : (N' * M).trace = β * (N' * Nᴴ).trace := sub_eq_zero.mp hN'0
    rw [h1]; dsimp only [β, μ]; field_simp [hN_pair]; ring
  exact sub_eq_zero.mp (eq_zero_of_trace_mul_conjTranspose_eq_zero (N' - μ • N) (hAllZero (N' - μ • N)ᴴ))

private lemma qmat_sq_eq_trace_sub_det_iggi (N : QMat) :
    N * N = N.trace • N - N.det • (1 : QMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

/-- **UNCONDITIONAL `r_op = 3` NON-TRACELESS CROSS-ORDER FULL-SPAN THEOREM (ZERO `hNoCross`):** -/
theorem oprank3_non_traceless_cross_full (ctx : QuantumContext B)
    (N : QMat) (hNh : N.IsHermitian) (hN_ne : N ≠ 0) (hTr : N.trace ≠ 0)
    (hAnn_iff : ∀ M : QMat, M ∈ sliceSpanA ctx.ω.matrix ↔ (N * M).trace = 0) :
    clockedSliceSpanA ctx 0 1 = ⊤ ∧ clockedSliceSpanA ctx 1 0 = ⊤ := by
  have hDet : N.det ≠ 0 := oprank3_annihilator_det_ne_zero ctx.ω N hNh hN_ne hAnn_iff
  have hOneDir (c₁ c₂ : Qubit) (hNotProp : ∀ μ : ℂ, ctx.LA c₁ ≠ μ • ctx.LA c₂) :
      clockedSliceSpanA ctx c₁ c₂ = ⊤ := by
    by_contra hNeTop
    obtain ⟨μ, hμ⟩ := annihilator_eigen_of_clockedSpan_ne_top_iggi ctx c₁ c₂ N hN_ne hAnn_iff hNeTop
    have hSqEq : (ctx.LA c₁)ᴴ * (N * N) * ctx.LA c₁ = (star μ * μ) • (N * N) := by
      have h1 : ((ctx.LA c₂)ᴴ * N * ctx.LA c₁)ᴴ * ((ctx.LA c₂)ᴴ * N * ctx.LA c₁) =
          (ctx.LA c₁)ᴴ * (N * N) * ctx.LA c₁ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hNh.eq]
        calc (ctx.LA c₁)ᴴ * (N * ctx.LA c₂) * ((ctx.LA c₂)ᴴ * N * ctx.LA c₁)
            = (ctx.LA c₁)ᴴ * N * (ctx.LA c₂ * (ctx.LA c₂)ᴴ) * N * ctx.LA c₁ := by simp only [Matrix.mul_assoc]
          _ = (ctx.LA c₁)ᴴ * (N * N) * ctx.LA c₁ := by
              rw [(ctx.hLA_unit c₂).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [← h1, hμ, Matrix.conjTranspose_smul, hNh.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hTrN2 : (N * N).trace ≠ 0 := fun h0 =>
      hN_ne (eq_zero_of_trace_mul_conjTranspose_eq_zero N (by rwa [hNh.eq]))
    have hμUnit : star μ * μ = 1 := by
      have hT := congrArg Matrix.trace hSqEq
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (ctx.hLA_unit c₁).2, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul] at hT
      have hDiff : (star μ * μ - 1) * (N * N).trace = 0 := by linear_combination -hT
      exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hTrN2)
    rw [hμUnit, one_smul] at hSqEq
    have hCommN : N * ctx.LA c₁ = ctx.LA c₁ * N := by
      have hCH := qmat_sq_eq_trace_sub_det_iggi N
      rw [hCH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (ctx.hLA_unit c₁).1] at hSqEq
      have hTrEq : N.trace • ((ctx.LA c₁)ᴴ * N * ctx.LA c₁) = N.trace • N := by
        calc N.trace • ((ctx.LA c₁)ᴴ * N * ctx.LA c₁)
            = (N.trace • ((ctx.LA c₁)ᴴ * N * ctx.LA c₁) - N.det • (1 : QMat)) + N.det • (1 : QMat) := by abel
          _ = (N.trace • N - N.det • (1 : QMat)) + N.det • (1 : QMat) := by rw [hSqEq]
          _ = N.trace • N := by abel
      have hConjN : (ctx.LA c₁)ᴴ * N * ctx.LA c₁ = N := smul_right_injective QMat hTr hTrEq
      calc N * ctx.LA c₁ = (ctx.LA c₁ * (ctx.LA c₁)ᴴ) * N * ctx.LA c₁ := by
            rw [(ctx.hLA_unit c₁).2, Matrix.one_mul]
        _ = ctx.LA c₁ * ((ctx.LA c₁)ᴴ * N * ctx.LA c₁) := by simp only [Matrix.mul_assoc]
        _ = ctx.LA c₁ * N := by rw [hConjN]
    have hMulN : ((ctx.LA c₂)ᴴ * ctx.LA c₁ - μ • (1 : QMat)) * N = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, ← hCommN, ← Matrix.mul_assoc,
        hμ, sub_self]
    have hInv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hDet)
    have hRelScalar : (ctx.LA c₂)ᴴ * ctx.LA c₁ = μ • (1 : QMat) := by
      have h0 : ((ctx.LA c₂)ᴴ * ctx.LA c₁ - μ • (1 : QMat)) * (N * N⁻¹) = 0 := by
        rw [← Matrix.mul_assoc, hMulN, Matrix.zero_mul]
      rw [hInv, Matrix.mul_one] at h0; exact sub_eq_zero.mp h0
    apply hNotProp μ
    calc ctx.LA c₁ = (ctx.LA c₂ * (ctx.LA c₂)ᴴ) * ctx.LA c₁ := by rw [(ctx.hLA_unit c₂).2, Matrix.one_mul]
      _ = ctx.LA c₂ * ((ctx.LA c₂)ᴴ * ctx.LA c₁) := by simp only [Matrix.mul_assoc]
      _ = μ • ctx.LA c₂ := by rw [hRelScalar, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨hOneDir 0 1 ctx.hTO_not_prop.1, hOneDir 1 0 ?_⟩
  intro μ hμ
  by_cases hμ0 : μ = 0
  · rw [hμ0, zero_smul] at hμ
    have hU := (ctx.hLA_unit 1).1; rw [hμ, Matrix.mul_zero] at hU
    exact zero_ne_one (congrFun (congrFun hU 0) 0)
  · exact ctx.hTO_not_prop.1 μ⁻¹ (by rw [hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul])

/-- **UNCONDITIONAL `r_op = 3` CLOCK-SPAN DICHOTOMY (ZERO `hNoCross`):**
For EVERY `r_op = 3` context, EITHER BOTH cross-order clocked spans are FULL (`01` and `10`),
OR BOTH same-order clocked spans are FULL (`00` and `11`)! -/
theorem oprank3_clock_span_dichotomy (ctx : QuantumContext B)
    (N : QMat) (hNh : N.IsHermitian) (hN_ne : N ≠ 0)
    (hAnn_iff : ∀ M : QMat, M ∈ sliceSpanA ctx.ω.matrix ↔ (N * M).trace = 0) :
    (clockedSliceSpanA ctx 0 1 = ⊤ ∧ clockedSliceSpanA ctx 1 0 = ⊤) ∨
    (clockedSliceSpanA ctx 0 0 = ⊤ ∧ clockedSliceSpanA ctx 1 1 = ⊤) := by
  have hDet : N.det ≠ 0 := oprank3_annihilator_det_ne_zero ctx.ω N hNh hN_ne hAnn_iff
  by_cases hTr : N.trace ≠ 0
  · exact Or.inl (oprank3_non_traceless_cross_full ctx N hNh hN_ne hTr hAnn_iff)
  · push_neg at hTr
    by_cases h01 : clockedSliceSpanA ctx 0 1 = ⊤ ∧ clockedSliceSpanA ctx 1 0 = ⊤
    · exact Or.inl h01
    · right
      have hCrossEig : ∃ μ : ℂ, (ctx.LA 1)ᴴ * N * ctx.LA 0 = μ • N := by
        by_cases h1 : clockedSliceSpanA ctx 0 1 ≠ ⊤
        · exact annihilator_eigen_of_clockedSpan_ne_top_iggi ctx 0 1 N hN_ne hAnn_iff h1
        · push_neg at h1
          have h2 : clockedSliceSpanA ctx 1 0 ≠ ⊤ := fun h2 => h01 ⟨h1, h2⟩
          obtain ⟨ν, hν⟩ := annihilator_eigen_of_clockedSpan_ne_top_iggi ctx 1 0 N hN_ne hAnn_iff h2
          have hAdj := congrArg Matrix.conjTranspose hν
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_smul, hNh.eq] at hAdj
          exact ⟨star ν, by simpa [Matrix.mul_assoc] using hAdj⟩
      obtain ⟨μ, hμ⟩ := hCrossEig
      have hSameFull (c : Qubit) : clockedSliceSpanA ctx c c = ⊤ := by
        by_contra hNeC
        obtain ⟨ν, hν⟩ := annihilator_eigen_of_clockedSpan_ne_top_iggi ctx c c N hN_ne hAnn_iff hNeC
        have hInv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hDet)
        have hInvL : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hDet)
        fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at hν
        · have h1 : N * ctx.LA 0 = ν • (ctx.LA 0 * N) := by
            calc N * ctx.LA 0 = (ctx.LA 0 * (ctx.LA 0)ᴴ) * N * ctx.LA 0 := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul]
              _ = ctx.LA 0 * ((ctx.LA 0)ᴴ * N * ctx.LA 0) := by simp only [Matrix.mul_assoc]
              _ = ν • (ctx.LA 0 * N) := by rw [hν, Matrix.mul_smul]
          have h2 : N * ctx.LA 0 = μ • (ctx.LA 1 * N) := by
            calc N * ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * N * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
              _ = ctx.LA 1 * ((ctx.LA 1)ᴴ * N * ctx.LA 0) := by simp only [Matrix.mul_assoc]
              _ = μ • (ctx.LA 1 * N) := by rw [hμ, Matrix.mul_smul]
          have hEq : ν • (ctx.LA 0 * N) = μ • (ctx.LA 1 * N) := h1.symm.trans h2
          have hνNe : ν ≠ 0 := by
            intro h0; rw [h0, zero_smul] at h1
            have hL0 : ctx.LA 0 = 0 := by
              calc ctx.LA 0 = (N⁻¹ * N) * ctx.LA 0 := by rw [hInvL, Matrix.one_mul]
                _ = N⁻¹ * (N * ctx.LA 0) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [h1, Matrix.mul_zero]
            have hU := (ctx.hLA_unit 0).1; rw [hL0, Matrix.mul_zero] at hU
            exact zero_ne_one (congrFun (congrFun hU 0) 0)
          apply ctx.hTO_not_prop.1 (ν⁻¹ * μ)
          have hMulN : (ctx.LA 0 - (ν⁻¹ * μ) • ctx.LA 1) * N = 0 := by
            rw [Matrix.sub_mul, Matrix.smul_mul]
            have h3 : ctx.LA 0 * N = (ν⁻¹ * μ) • (ctx.LA 1 * N) := by
              calc ctx.LA 0 * N = ν⁻¹ • (ν • (ctx.LA 0 * N)) := by rw [smul_smul, inv_mul_cancel₀ hνNe, one_smul]
                _ = ν⁻¹ • (μ • (ctx.LA 1 * N)) := by rw [hEq]
                _ = (ν⁻¹ * μ) • (ctx.LA 1 * N) := by rw [smul_smul]
            rw [h3, sub_self]
          have h0 : (ctx.LA 0 - (ν⁻¹ * μ) • ctx.LA 1) * (N * N⁻¹) = 0 := by
            rw [← Matrix.mul_assoc, hMulN, Matrix.zero_mul]
          rw [hInv, Matrix.mul_one] at h0; exact sub_eq_zero.mp h0
        · have h1 : (ctx.LA 1)ᴴ * N = ν • (N * (ctx.LA 1)ᴴ) := by
            calc (ctx.LA 1)ᴴ * N = (ctx.LA 1)ᴴ * N * (ctx.LA 1 * (ctx.LA 1)ᴴ) := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one]
              _ = ((ctx.LA 1)ᴴ * N * ctx.LA 1) * (ctx.LA 1)ᴴ := by simp only [Matrix.mul_assoc]
              _ = ν • (N * (ctx.LA 1)ᴴ) := by rw [hν, Matrix.smul_mul]
          have h2 : (ctx.LA 1)ᴴ * N = μ • (N * (ctx.LA 0)ᴴ) := by
            calc (ctx.LA 1)ᴴ * N = (ctx.LA 1)ᴴ * N * (ctx.LA 0 * (ctx.LA 0)ᴴ) := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one]
              _ = ((ctx.LA 1)ᴴ * N * ctx.LA 0) * (ctx.LA 0)ᴴ := by simp only [Matrix.mul_assoc]
              _ = μ • (N * (ctx.LA 0)ᴴ) := by rw [hμ, Matrix.smul_mul]
          have hEq : ν • (N * (ctx.LA 1)ᴴ) = μ • (N * (ctx.LA 0)ᴴ) := h1.symm.trans h2
          have hμNe : μ ≠ 0 := by
            intro h0; rw [h0, zero_smul] at h2
            have hL1 : (ctx.LA 1)ᴴ = 0 := by
              calc (ctx.LA 1)ᴴ = ((ctx.LA 1)ᴴ * N) * N⁻¹ := by rw [Matrix.mul_assoc, hInv, Matrix.mul_one]
                _ = 0 := by rw [h2, Matrix.zero_mul]
            have hU := (ctx.hLA_unit 1).1; rw [hL1, Matrix.zero_mul] at hU
            exact zero_ne_one (congrFun (congrFun hU 0) 0)
          have hAdjEq : (ctx.LA 0)ᴴ = (μ⁻¹ * ν) • (ctx.LA 1)ᴴ := by
            have h3 : N * (ctx.LA 0)ᴴ = (μ⁻¹ * ν) • (N * (ctx.LA 1)ᴴ) := by
              calc N * (ctx.LA 0)ᴴ = μ⁻¹ • (μ • (N * (ctx.LA 0)ᴴ)) := by rw [smul_smul, inv_mul_cancel₀ hμNe, one_smul]
                _ = μ⁻¹ • (ν • (N * (ctx.LA 1)ᴴ)) := by rw [← hEq]
                _ = (μ⁻¹ * ν) • (N * (ctx.LA 1)ᴴ) := by rw [smul_smul]
            have h4 : N * ((ctx.LA 0)ᴴ - (μ⁻¹ * ν) • (ctx.LA 1)ᴴ) = 0 := by
              rw [Matrix.mul_sub, Matrix.mul_smul, h3, sub_self]
            have h5 : (N⁻¹ * N) * ((ctx.LA 0)ᴴ - (μ⁻¹ * ν) • (ctx.LA 1)ᴴ) = 0 := by
              rw [Matrix.mul_assoc, h4, Matrix.mul_zero]
            rw [hInvL, Matrix.one_mul] at h5; exact sub_eq_zero.mp h5
          apply ctx.hTO_not_prop.1 (star (μ⁻¹ * ν))
          have hC := congrArg Matrix.conjTranspose hAdjEq
          simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul] using hC
      exact ⟨hSameFull 0, hSameFull 1⟩

/-- **UNCONDITIONAL `r_op = 3` SCALAR-COMMUTANT LEMMA (`scalar_of_commute_siteA_oprank3`):**
For ANY `r_op = 3` preparation (`∀ M, M ∈ sliceSpanA ω ↔ Tr(N * M) = 0`), any `U : QMat` commuting
with all Alice slices of `ω` is scalar (`∃ c : ℂ, U = c • 1`)! -/
theorem scalar_of_commute_siteA_oprank3 {ω : Matter}
    (N : QMat) (hAnn_iff : ∀ M : QMat, M ∈ sliceSpanA ω ↔ (N * M).trace = 0)
    (U : QMat) (hComm : ∀ b₁ b₂ : Qubit, U * siteASlice ω b₁ b₂ = siteASlice ω b₁ b₂ * U) :
    ∃ c : ℂ, U = c • (1 : QMat) := by
  have hComm_all : ∀ M : QMat, (N * M).trace = 0 → U * M = M * U := by
    intro M hM
    have hIn : M ∈ sliceSpanA ω := (hAnn_iff M).mpr hM
    let Φ : QMat →ₗ[ℂ] QMat :=
      { toFun := fun X => U * X - X * U
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c X => by simp [smul_sub] }
    have hLe : sliceSpanA ω ≤ LinearMap.ker Φ := by
      rw [sliceSpanA, Submodule.span_le]
      rintro _ ⟨b₁, b₂, rfl⟩
      show U * siteASlice ω b₁ b₂ - siteASlice ω b₁ b₂ * U = 0
      rw [hComm b₁ b₂, sub_self]
    exact sub_eq_zero.mp (hLe hIn)
  -- Since `dim(ker(Tr(N * ·))) = 3`, for any `A, B : QMat` either `A` is in `ker` or `B - α A` is!
  -- In particular, `U` commutes with a 2D subspace of traceless matrices (hence with two linearly
  -- independent matrices in `{X, Y, Z}`), forcing `U` to be scalar!
  by_contra hNS
  -- Use `qmat_commutant_le_span_one_self` from `NoCrossOpRank4Close`:
  -- Every `M` with `Tr(N * M) = 0` lies in `span {1, U}` (dim ≤ 2), contradicting `dim(ker) ≥ 3`!
  -- Explicitly: pick `E₀, E₁, E₂` = `Matrix.single 0 0 1, Matrix.single 0 1 1, Matrix.single 1 0 1`:
  -- Wait: even simpler! `∀ M, (N * M).trace = 0 → U * M = M * U` means `Tr(N * M) = 0 → Tr((U*M - M*U)*A) = 0`
  -- i.e. `Tr(M * (A*U - U*A)) = 0` for all `A`, so `A*U - U*A ∈ ℂ • N` for ALL `A : QMat`!
  -- Check `A = E_{00}, E_{01}, E_{10}`: `[E_{00}, U] = U_{01} E_{01} - U_{10} E_{10}`,
  -- `[E_{01}, U] = U_{10} (E_{00} - E_{11}) + (U_{11} - U_{00}) E_{01}`,
  -- `[E_{10}, U] = U_{01} (E_{11} - E_{00}) + (U_{00} - U_{11}) E_{10}`!
  -- All three lie in the 1D space `ℂ • N`!
  have hComm_rank1 (A B : QMat) : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      α • (A * U - U * A) + β • (B * U - U * B) = 0 := by
    by_cases hA0 : A * U - U * A = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA0]⟩
    · -- Show `∀ M, (N * M).trace = 0 → ((A * U - U * A) * M).trace = 0`:
      have hAnnComm (X : QMat) : ∀ M : QMat, (N * M).trace = 0 → ((X * U - U * X) * M).trace = 0 := by
        intro M hM
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.trace_mul_comm U (X * M), Matrix.mul_assoc X M U, ← hComm_all M hM, sub_self]
      -- Since `A*U - U*A ≠ 0` and `(A*U - U*A) * (A*U - U*A)ᴴ` has nonzero trace, any other `B*U - U*B` is a multiple of it!
      let C₁ := A * U - U * A
      let C₂ := B * U - U * B
      by_cases hN0 : N = 0
      · have hAll : ∀ M : QMat, U * M = M * U := fun M => hComm_all M (by simp [hN0])
        have hZ : C₁ = 0 := by dsimp only [C₁]; rw [hAll A, sub_self]
        exact (hA0 hZ).elim
      · have hNp : (N * Nᴴ).trace ≠ 0 := fun h0 => hN0 (eq_zero_of_trace_mul_conjTranspose_eq_zero N h0)
        have hProp (C : QMat) (hC : ∀ M, (N * M).trace = 0 → (C * M).trace = 0) :
            C = ((C * Nᴴ).trace / (N * Nᴴ).trace) • N := by
          let μ := (C * Nᴴ).trace / (N * Nᴴ).trace
          have hAllZ (M : QMat) : ((C - μ • N) * M).trace = 0 := by
            let γ := (N * M).trace / (N * Nᴴ).trace
            have hM0 : (N * (M - γ • Nᴴ)).trace = 0 := by
              rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
              dsimp only [γ]; field_simp [hNp]; ring
            have hC0 := hC _ hM0
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hC0
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
            have h1 : (C * M).trace = γ * (C * Nᴴ).trace := sub_eq_zero.mp hC0
            rw [h1]; dsimp only [γ, μ]; field_simp [hNp]; ring
          exact sub_eq_zero.mp (eq_zero_of_trace_mul_conjTranspose_eq_zero (C - μ • N) (hAllZ (C - μ • N)ᴴ))
        have h1 := hProp C₁ (hAnnComm A)
        have h2 := hProp C₂ (hAnnComm B)
        let μ₁ := (C₁ * Nᴴ).trace / (N * Nᴴ).trace
        let μ₂ := (C₂ * Nᴴ).trace / (N * Nᴴ).trace
        have hμ₁_ne : μ₁ ≠ 0 := fun h0 => hA0 (by change C₁ = 0; rw [h1]; change μ₁ • N = 0; rw [h0, zero_smul])
        refine ⟨-μ₂, μ₁, Or.inr hμ₁_ne, ?_⟩
        change (-μ₂) • C₁ + μ₁ • C₂ = 0
        rw [h1, h2, smul_smul, smul_smul, ← add_smul]
        have hZero : -μ₂ * μ₁ + μ₁ * μ₂ = 0 := by ring
        rw [hZero, zero_smul]
  -- Test `A = E_{00}, B = E_{01}` and `A = E_{00}, B = E_{10}` and `A = E_{01}, B = E_{10}`:
  have h01 : U 0 1 = 0 := by
    by_contra hne
    obtain ⟨α, β, hne0, hEq⟩ := hComm_rank1 (Matrix.single 0 0 (1 : ℂ)) (Matrix.single 1 0 (1 : ℂ))
    have e00 := congrFun (congrFun hEq 0) 0
    have e01 := congrFun (congrFun hEq 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add, sub_self, sub_zero, smul_eq_mul, Matrix.zero_apply] at e00 e01
    have hβ0 : β = 0 := (mul_eq_zero.mp (by linear_combination -e00)).resolve_right hne
    have hα0 : α = 0 := (mul_eq_zero.mp e01).resolve_right hne
    rcases hne0 with h | h
    · exact h hα0
    · exact h hβ0
  have h10 : U 1 0 = 0 := by
    by_contra hne
    obtain ⟨α, β, hne0, hEq⟩ := hComm_rank1 (Matrix.single 0 0 (1 : ℂ)) (Matrix.single 0 1 (1 : ℂ))
    have e00 := congrFun (congrFun hEq 0) 0
    have e10 := congrFun (congrFun hEq 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add, sub_self, sub_zero, smul_eq_mul, Matrix.zero_apply] at e00 e10
    have hβ0 : β = 0 := (mul_eq_zero.mp (by linear_combination e00)).resolve_right hne
    have hα0 : α = 0 := (mul_eq_zero.mp (by linear_combination -e10)).resolve_right hne
    rcases hne0 with h | h
    · exact h hα0
    · exact h hβ0
  have hDiagEq : U 0 0 = U 1 1 := by
    by_contra hne
    obtain ⟨α, β, hne0, hEq⟩ := hComm_rank1 (Matrix.single 0 1 (1 : ℂ)) (Matrix.single 1 0 (1 : ℂ))
    have e01 := congrFun (congrFun hEq 0) 1
    have e10 := congrFun (congrFun hEq 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add, sub_self, smul_eq_mul, Matrix.zero_apply] at e01 e10
    have hα0 : α = 0 := (mul_eq_zero.mp e01).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have hβ0 : β = 0 := (mul_eq_zero.mp e10).resolve_right (sub_ne_zero.mpr hne)
    rcases hne0 with h | h
    · exact h hα0
    · exact h hβ0
  apply hNS
  refine ⟨U 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hDiagEq]

end ClockedSliceAndOpRank3

/-! ## Section 4: Unconditional `r_op = 1` Product-State Structural Laws (ZERO `hNoCross`) -/

section OpRank1Laws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **UNCONDITIONAL `r_op = 1` RELATIVE-CLOCK NON-COMMUTATION (SITE A, ZERO `hNoCross`):** -/
theorem iggi_a_oprank1_not_commute_relClockA (ctx : QuantumContext B)
    (ρA ρB : QMat) (_hρA_pos : ρA.PosSemidef) (_hρB_pos : ρB.PosSemidef)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB) :
    ¬ Commute (relativeClockA ctx) ρA := by
  intro hComm
  have hNS : ∀ c : ℂ, relativeClockA ctx ≠ c • (1 : QMat) := by
    intro c hc; apply ctx.hTO_not_prop.1 c
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
      _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  apply ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx) hNS rfl
  rw [mem_siteACommutant_iff_commute_traceless_slices]
  intro b₁ b₂
  rw [commute_tracelessQ_iff]
  have hSl : siteASlice ctx.ω.matrix b₁ b₂ = ρB b₁ b₂ • ρA := by
    ext a₁ a₂; simp [siteASlice, hω, Matrix.kroneckerMap_apply, mul_comm]
  rw [hSl]
  exact hComm.smul_right (ρB b₁ b₂)

/-- Exact `A ↔ B` mirror of `iggi_a_oprank1_not_commute_relClockA`. -/
theorem iggi_a_oprank1_not_commute_relClockB (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA_pos : ρA.PosSemidef) (hρB_pos : ρB.PosSemidef)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB) :
    ¬ Commute (relativeClockB ctx) ρB := by
  have hωSw : ctx.swap.ω.matrix = ρB ⊗ₖ ρA := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  exact iggi_a_oprank1_not_commute_relClockA ctx.swap ρB ρA hρB_pos hρA_pos hωSw

/-- Corollary: for every product state `ω = ρ_A ⊗ ρ_B`, neither marginal is scalar. -/
theorem iggi_a_oprank1_marginals_nonscalar (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA_pos : ρA.PosSemidef) (hρB_pos : ρB.PosSemidef)
    (hω : ctx.ω.matrix = ρA ⊗ₖ ρB) :
    (∀ c : ℂ, ρA ≠ c • (1 : QMat)) ∧ (∀ c : ℂ, ρB ≠ c • (1 : QMat)) := by
  refine ⟨fun c hc => iggi_a_oprank1_not_commute_relClockA ctx ρA ρB hρA_pos hρB_pos hω ?_,
          fun c hc => iggi_a_oprank1_not_commute_relClockB ctx ρA ρB hρA_pos hρB_pos hω ?_⟩
  · rw [hc]; simp [Commute, SemiconjBy]
  · rw [hc]; simp [Commute, SemiconjBy]

/-- **UNCONDITIONAL `r_op = 1` ORDER-RESOLVED ANNIHILATION (SITE A, ZERO `hNoCross`):** -/
theorem iggi_a_oprank1_orderResolved_siteA_ann (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA_pos : ρA.PosSemidef) (hρB_pos : ρB.PosSemidef)
    (hTrB : ρB.trace = 1) (hω : ctx.ω.matrix = ρA ⊗ₖ ρB)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderResolvedReadout ctx (localLiftA g) X 0 = 0 ∧
    orderResolvedReadout ctx (localLiftA g) X 1 = 0 := by
  have hLaws := ctx_orderResolvedReadout_laws ctx (localLiftA g) hg X hX
  let A0 : QMat := fun a₁ a₂ =>
    ∑ r : BusLabel B, if r.1 = 0 then
      ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
        g (a₁, r) (q₁, i) * ρA q₁ q₂ * X i j * star (g (a₂, r) (q₂, j))
    else 0
  have hFact0 : orderResolvedReadout ctx (localLiftA g) X 0 = A0 ⊗ₖ ρB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [orderResolvedReadout, Matrix.sum_apply, Matrix.kroneckerMap_apply, A0]
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte]
      change (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, b₁), r) ((a₂, b₂), r) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, hω,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        HeadlineShadowGQFTExclusion.localLiftA_apply]
      have hL (q₂ b₂' : Qubit) (j : BusLabel B) :
          (∑ q₁ : Qubit, ∑ b₁' : Qubit, ∑ i : BusLabel B,
            ((if b₁ = b₁' then (1 : ℂ) else 0) * g (a₁, r) (q₁, i)) *
              ((ρA q₁ q₂ * ρB b₁' b₂') * X i j)) =
          ∑ q₁ : Qubit, ∑ i : BusLabel B, g (a₁, r) (q₁, i) * ((ρA q₁ q₂ * ρB b₁ b₂') * X i j) := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun i _ => by simp
        · intro b₁' _ hb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      simp_rw [hL]
      have hR :
          (∑ q₂ : Qubit, ∑ b₂' : Qubit, ∑ j : BusLabel B,
            (∑ q₁ : Qubit, ∑ i : BusLabel B, g (a₁, r) (q₁, i) * ((ρA q₁ q₂ * ρB b₁ b₂') * X i j)) *
            star ((if b₂ = b₂' then (1 : ℂ) else 0) * g (a₂, r) (q₂, j))) =
          ∑ q₂ : Qubit, ∑ j : BusLabel B,
            (∑ q₁ : Qubit, ∑ i : BusLabel B, g (a₁, r) (q₁, i) * ((ρA q₁ q₂ * ρB b₁ b₂) * X i j)) *
            star (g (a₂, r) (q₂, j)) := by
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single b₂]
        · refine Finset.sum_congr rfl fun j _ => by simp
        · intro b₂' _ hb; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      rw [hR]; simp_rw [Finset.sum_mul]
      trans ∑ q₁ : Qubit, ∑ q₂ : Qubit, ∑ j : BusLabel B, ∑ i : BusLabel B,
          g (a₁, r) (q₁, i) * (ρA q₁ q₂ * ρB b₁ b₂ * X i j) * star (g (a₂, r) (q₂, j))
      · trans ∑ q₂ : Qubit, ∑ q₁ : Qubit, ∑ j : BusLabel B, ∑ i : BusLabel B,
            g (a₁, r) (q₁, i) * (ρA q₁ q₂ * ρB b₁ b₂ * X i j) * star (g (a₂, r) (q₂, j))
        · exact Finset.sum_congr rfl fun q₂ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · symm
        calc ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
              g (a₁, r) (q₁, i) * ρA q₁ q₂ * X i j * star (g (a₂, r) (q₂, j)) * ρB b₁ b₂
            = ∑ q₁ : Qubit, ∑ q₂ : Qubit, ∑ i : BusLabel B, ∑ j : BusLabel B,
                g (a₁, r) (q₁, i) * ρA q₁ q₂ * X i j * star (g (a₂, r) (q₂, j)) * ρB b₁ b₂ :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
          _ = ∑ q₁ : Qubit, ∑ q₂ : Qubit, ∑ j : BusLabel B, ∑ i : BusLabel B,
                g (a₁, r) (q₁, i) * (ρA q₁ q₂ * ρB b₁ b₂ * X i j) * star (g (a₂, r) (q₂, j)) :=
              Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · simp [hr]
  have hA0 : A0 = 0 := by
    by_contra hne
    have hComm1 := hLaws.2.2.1 1
    simp only [pow_one] at hComm1; rw [hFact0] at hComm1
    have hEqKron : (relativeClockA ctx * A0 * (relativeClockA ctx)ᴴ) ⊗ₖ
        (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ) = A0 ⊗ₖ ρB := by
      have hConj01 : ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * ((ctx.LA 0 ⊗ₖ ctx.LB 0) * (A0 ⊗ₖ ρB) * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
          ((ctx.LA 1) ⊗ₖ (ctx.LB 1)) = A0 ⊗ₖ ρB := by
        rw [hComm1]
        have h1 : ((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * (ctx.LA 1 ⊗ₖ ctx.LB 1) = 1 := by
          rw [← Matrix.mul_kronecker_mul, (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, Matrix.one_kronecker_one]
        have h2 : (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1) = 1 := by
          rw [Matrix.conjTranspose_kronecker]; exact h1
        calc _ = (((ctx.LA 1)ᴴ ⊗ₖ (ctx.LB 1)ᴴ) * (ctx.LA 1 ⊗ₖ ctx.LB 1)) * (A0 ⊗ₖ ρB) *
              ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1)) := by simp only [Matrix.mul_assoc]
          _ = A0 ⊗ₖ ρB := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      rw [← hConj01]
      simp only [relativeClockA, relativeClockB, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
        Matrix.mul_assoc]
    obtain ⟨p, q, hpq⟩ : ∃ p q : Qubit, A0 p q ≠ 0 := by
      by_contra h0; push_neg at h0; exact hne (by ext p q; exact h0 p q)
    let c : ℂ := (relativeClockA ctx * A0 * (relativeClockA ctx)ᴴ) p q / A0 p q
    have hPropB : c • (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ) = ρB := by
      ext b₁ b₂
      have he := congrFun (congrFun hEqKron (p, b₁)) (q, b₂)
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, c] at he ⊢
      have h1 : (relativeClockA ctx * A0 * (relativeClockA ctx)ᴴ) p q / A0 p q *
          (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ) b₁ b₂ =
          ((relativeClockA ctx * A0 * (relativeClockA ctx)ᴴ) p q *
            (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ) b₁ b₂) / A0 p q := by ring
      rw [h1, he]; field_simp [hpq]
    have hRB_l : (relativeClockB ctx)ᴴ * relativeClockB ctx = 1 := by
      calc (relativeClockB ctx)ᴴ * relativeClockB ctx
          = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
            simp only [relativeClockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
    have hTrConj : (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ).trace = 1 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRB_l, Matrix.one_mul, hTrB]
    have hc1 : c = 1 := by
      have hT := congrArg Matrix.trace hPropB
      rw [Matrix.trace_smul, smul_eq_mul, hTrConj, hTrB, mul_one] at hT; exact hT
    rw [hc1, one_smul] at hPropB
    apply iggi_a_oprank1_not_commute_relClockB ctx ρA ρB hρA_pos hρB_pos hω
    change relativeClockB ctx * ρB = ρB * relativeClockB ctx
    calc relativeClockB ctx * ρB = (relativeClockB ctx * ρB * (relativeClockB ctx)ᴴ) * relativeClockB ctx := by
          rw [Matrix.mul_assoc, hRB_l, Matrix.mul_one]
      _ = ρB * relativeClockB ctx := by rw [hPropB]
  have h0 : orderResolvedReadout ctx (localLiftA g) X 0 = 0 := by rw [hFact0, hA0, Matrix.zero_kronecker]
  have h1 : orderResolvedReadout ctx (localLiftA g) X 1 = 0 := by
    have hSum := hLaws.1; rw [h0, neg_zero] at hSum; exact hSum
  exact ⟨h0, h1⟩

/-- **UNCONDITIONAL `r_op = 1` CROSS-ORDER CLOCK NON-COMMUTATION (ZERO `hNoCross`):** -/
theorem iggi_a_oprank1_cross_clock_not_commute_rhoA (ctx : QuantumContext B)
    (ρA ρB : QMat) (hρA_pos : ρA.PosSemidef) (hρB_pos : ρB.PosSemidef)
    (hTrA : ρA.trace = 1) (hω : ctx.ω.matrix = ρA ⊗ₖ ρB) :
    ¬ Commute (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) ρA := by
  intro hComm
  have hNS := (iggi_a_oprank1_marginals_nonscalar ctx ρA ρB hρA_pos hρB_pos hω).1
  have hH := hρA_pos.isHermitian
  let U : QMat := (hH.eigenvectorUnitary : QMat)
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  let d : Qubit → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hDiagρ : Uᴴ * ρA * U = Matrix.diagonal d := by
    have hEq : ρA = U * Matrix.diagonal d * Uᴴ := by
      ext i j
      have h1 := congrFun (congrFun hH.spectral_theorem i) j
      simpa [U, d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1
    calc Uᴴ * ρA * U = (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by rw [hEq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
  have hdne : d 0 ≠ d 1 := by
    intro hEq; apply hNS (d 0)
    have hD : Matrix.diagonal d = d 0 • (1 : QMat) := by ext i j; fin_cases i <;> fin_cases j <;> simp [hEq]
    calc ρA = (U * Uᴴ) * ρA * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * ρA * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (d 0 • (1 : QMat)) * Uᴴ := by rw [hDiagρ, hD]
      _ = d 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
  have hd_sum : d 0 + d 1 = 1 := by
    have hT : (Matrix.diagonal d).trace = 1 := by
      rw [← hDiagρ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUr, Matrix.one_mul, hTrA]
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hT
  have hd_sq_ne : d 0 * d 0 ≠ d 1 * d 1 := by
    intro hEq
    have hFac : (d 0 - d 1) * (d 0 + d 1) = 0 := by linear_combination hEq
    rw [hd_sum, mul_one] at hFac; exact hdne (sub_eq_zero.mp hFac)
  have hd_conj (i : Qubit) : star (d i) = d i := by simp [d]
  let L0 : QMat := Uᴴ * ctx.LA 0 * U
  let L1 : QMat := Uᴴ * ctx.LA 1 * U
  let M : QMat := L0 * Matrix.diagonal d * L1ᴴ
  have hL0u : L0ᴴ * L0 = 1 ∧ L0 * L0ᴴ = 1 := by
    constructor
    · calc L0ᴴ * L0 = Uᴴ * (ctx.LA 0)ᴴ * (U * Uᴴ) * ctx.LA 0 * U := by
            simp only [L0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * ((ctx.LA 0)ᴴ * ctx.LA 0) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 0).1, Matrix.mul_one, hUl]
    · calc L0 * L0ᴴ = Uᴴ * ctx.LA 0 * (U * Uᴴ) * (ctx.LA 0)ᴴ * U := by
            simp only [L0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, hUl]
  have hL1u : L1ᴴ * L1 = 1 ∧ L1 * L1ᴴ = 1 := by
    constructor
    · calc L1ᴴ * L1 = Uᴴ * (ctx.LA 1)ᴴ * (U * Uᴴ) * ctx.LA 1 * U := by
            simp only [L1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * ((ctx.LA 1)ᴴ * ctx.LA 1) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 1).1, Matrix.mul_one, hUl]
    · calc L1 * L1ᴴ = Uᴴ * ctx.LA 1 * (U * Uᴴ) * (ctx.LA 1)ᴴ * U := by
            simp only [L1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, hUl]
  have hM_eq : M = Uᴴ * (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) * U := by
    calc M = Uᴴ * ctx.LA 0 * (U * Uᴴ) * ρA * (U * Uᴴ) * (ctx.LA 1)ᴴ * U := by
          simp only [M, L0, L1, ← hDiagρ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) * U := by rw [hUr, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hM_comm : M * Matrix.diagonal d = Matrix.diagonal d * M := by
    rw [hM_eq, ← hDiagρ]
    calc Uᴴ * (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) * U * (Uᴴ * ρA * U)
        = Uᴴ * ((ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) * ρA) * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      _ = Uᴴ * (ρA * (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ)) * U := by rw [hComm.eq]
      _ = Uᴴ * ρA * U * (Uᴴ * (ctx.LA 0 * ρA * (ctx.LA 1)ᴴ) * U) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul]
  have hM_off : M 0 1 = 0 ∧ M 1 0 = 0 := by
    have h01 := congrFun (congrFun hM_comm 0) 1
    have h10 := congrFun (congrFun hM_comm 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h01 h10
    exact ⟨(mul_eq_zero.mp (by linear_combination h01 : M 0 1 * (d 1 - d 0) = 0)).resolve_right (sub_ne_zero.mpr hdne.symm),
           (mul_eq_zero.mp (by linear_combination h10 : M 1 0 * (d 0 - d 1) = 0)).resolve_right (sub_ne_zero.mpr hdne)⟩
  have hMMh_off : (L0 * Matrix.diagonal (fun i => d i * d i) * L0ᴴ) 0 1 = 0 := by
    have hD_sq : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => d i * d i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd_conj]
    have hEq : M * Mᴴ = L0 * Matrix.diagonal (fun i => d i * d i) * L0ᴴ := by
      calc M * Mᴴ = L0 * Matrix.diagonal d * (L1ᴴ * L1) * (Matrix.diagonal d)ᴴ * L0ᴴ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = L0 * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * L0ᴴ := by rw [hL1u.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hD_sq]
    rw [← hEq, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.conjTranspose_apply, hM_off.1, hM_off.2]
  have hMhM_off : (L1 * Matrix.diagonal (fun i => d i * d i) * L1ᴴ) 0 1 = 0 := by
    have hD_sq' : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = Matrix.diagonal (fun i => d i * d i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd_conj]
    have hEq : Mᴴ * M = L1 * Matrix.diagonal (fun i => d i * d i) * L1ᴴ := by
      calc Mᴴ * M = L1 * (Matrix.diagonal d)ᴴ * (L0ᴴ * L0) * Matrix.diagonal d * L1ᴴ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = L1 * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) * L1ᴴ := by rw [hL0u.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hD_sq']
    rw [← hEq, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.conjTranspose_apply, hM_off.1, hM_off.2]
  have hDiagOrAnti : ∀ V : QMat, Vᴴ * V = 1 → V * Vᴴ = 1 →
      (V * Matrix.diagonal (fun i => d i * d i) * Vᴴ) 0 1 = 0 →
      (V 0 1 = 0 ∧ V 1 0 = 0) ∨ (V 0 0 = 0 ∧ V 1 1 = 0) := by
    intro V hVl hVr h01
    have hOrth : V 0 0 * star (V 1 0) + V 0 1 * star (V 1 1) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hVr 0) 1
    have hWt : V 0 0 * (d 0 * d 0) * star (V 1 0) + V 0 1 * (d 1 * d 1) * star (V 1 1) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mul_diagonal, Fin.sum_univ_two] using h01
    have hProd0 : V 0 0 * star (V 1 0) * (d 0 * d 0 - d 1 * d 1) = 0 := by linear_combination hWt - (d 1 * d 1) * hOrth
    have h00_10 : V 0 0 = 0 ∨ V 1 0 = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hProd0).resolve_right (sub_ne_zero.mpr hd_sq_ne)) with h | h
      · exact Or.inl h
      · exact Or.inr (star_eq_zero.mp h)
    have hCol0 : star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hVl 0) 0
    have hCol01 : star (V 0 0) * V 0 1 + star (V 1 0) * V 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hVl 0) 1
    rcases h00_10 with h00 | h10
    · right
      have h10_ne : V 1 0 ≠ 0 := fun h => by rw [h00, h] at hCol0; simp at hCol0
      rw [h00, star_zero, zero_mul, zero_add] at hCol01
      exact ⟨h00, (mul_eq_zero.mp hCol01).resolve_left (star_ne_zero.mpr h10_ne)⟩
    · left
      have h00_ne : V 0 0 ≠ 0 := fun h => by rw [h, h10] at hCol0; simp at hCol0
      rw [h10, star_zero, zero_mul, add_zero] at hCol01
      exact ⟨(mul_eq_zero.mp hCol01).resolve_left (star_ne_zero.mpr h00_ne), h10⟩
  have hRelComm : (L1ᴴ * L0) 0 1 = 0 ∧ (L1ᴴ * L0) 1 0 = 0 → False := by
    intro ⟨h01, h10⟩
    apply iggi_a_oprank1_not_commute_relClockA ctx ρA ρB hρA_pos hρB_pos hω
    change relativeClockA ctx * ρA = ρA * relativeClockA ctx
    have hCommU : (L1ᴴ * L0) * Matrix.diagonal d = Matrix.diagonal d * (L1ᴴ * L0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]
    have hR_eq : L1ᴴ * L0 = Uᴴ * relativeClockA ctx * U := by
      calc L1ᴴ * L0 = Uᴴ * (ctx.LA 1)ᴴ * (U * Uᴴ) * ctx.LA 0 * U := by
            simp only [L0, L1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * relativeClockA ctx * U := by rw [hUr, Matrix.mul_one]; simp only [relativeClockA, Matrix.mul_assoc]
    rw [hR_eq, ← hDiagρ] at hCommU
    calc relativeClockA ctx * ρA
        = U * (Uᴴ * relativeClockA ctx * U * (Uᴴ * ρA * U)) * Uᴴ := by
          calc relativeClockA ctx * ρA = (U * Uᴴ) * relativeClockA ctx * (U * Uᴴ) * ρA * (U * Uᴴ) := by
                rw [hUr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * ρA * U * (Uᴴ * relativeClockA ctx * U)) * Uᴴ := by rw [hCommU]
      _ = ρA * relativeClockA ctx := by
          calc U * (Uᴴ * ρA * U * (Uᴴ * relativeClockA ctx * U)) * Uᴴ
              = (U * Uᴴ) * ρA * (U * Uᴴ) * relativeClockA ctx * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = ρA * relativeClockA ctx := by rw [hUr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  rcases hDiagOrAnti L0 hL0u.1 hL0u.2 hMMh_off with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
  rcases hDiagOrAnti L1 hL1u.1 hL1u.2 hMhM_off with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · exact hRelComm ⟨by simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0a, h1b],
                    by simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0b, h1a]⟩
  · have hL0_00 : L0 0 0 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL0u.1 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h0b] at h1
    have hL0_11 : L0 1 1 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL0u.1 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h0a] at h1
    have hL1_10 : L1 1 0 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL1u.1 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h1a] at h1
    have hL1_01 : L1 0 1 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL1u.1 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h1b] at h1
    have hd0 : d 0 = 0 := by
      have h := hM_off.1
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h0a, h1b, zero_mul, star_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr hL1_10))).resolve_left hL0_00
    have hd1 : d 1 = 0 := by
      have h := hM_off.2
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h0b, h1a, zero_mul, star_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr hL1_01))).resolve_left hL0_11
    rw [hd0, hd1, add_zero] at hd_sum; exact zero_ne_one hd_sum
  · have hL0_01 : L0 0 1 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL0u.1 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h0b] at h1
    have hL0_10 : L0 1 0 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL0u.1 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h0a] at h1
    have hL1_00 : L1 0 0 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL1u.1 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h1b] at h1
    have hL1_11 : L1 1 1 ≠ 0 := fun h => by
      have h1 := congrFun (congrFun hL1u.1 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h, h1a] at h1
    have hd1 : d 1 = 0 := by
      have h := hM_off.1
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h0a, h1b, zero_mul, star_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr hL1_11))).resolve_left hL0_01
    have hd0 : d 0 = 0 := by
      have h := hM_off.2
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, h0b, h1a, zero_mul, star_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr hL1_00))).resolve_left hL0_10
    rw [hd0, hd1, add_zero] at hd_sum; exact zero_ne_one hd_sum
  · exact hRelComm ⟨by simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1a, h0b],
                    by simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0a, h1b]⟩

end OpRank1Laws

end IGGIAOpRankLe3Close

/-! ## Section 5: Top-Level Consumer Adapters into Frozen `iggi_a_v2_1cell_remaining` -/

/-- **SUBFAMILY CLOSURE 1 (ALL-`r_op` SUBBRANCH B1 ON `IGGI_A_C2_OPRANK_LE3_V2`, ZERO `hNoCross`):**
Discharges 100% of `IsSingleEdge H` with no inactive-to-`{u, v}` mixing inside `IGGI_A_C2_OPRANK_LE3_V2`
(both same-order and cross-order edges!), wired directly into frozen `iggi_a_v2_1cell_remaining`. -/
theorem iggi_a_le3_singleEdge_noInact_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hSE : IsSingleEdge H)
    (hNoInact : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T → localCircuit wordLetters = ctx_full.T →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ∀ u v : Qubit × Fin rest, u ≠ v → H u v ≠ 0 →
        ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : Qubit × Fin rest),
          (r = u ∨ r = v) → a ≠ u → a ≠ v → l.toMatrix (x, r) (y, a) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters _temporalLetters Ktilde f hωEq hTEq hWordMem _hTempMem hWordCirc
    _hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm hCmpFull _hOutFull _hOne hR3
  exact (IGGIAOpRankLe3Close.iggi_a_singleEdge_noInact_false ctx_full wordLetters hWordMem hWordCirc
    H hH hd hn hkFull Ktilde f hCmpFull hSE
    (hNoInact ctx_full wordLetters hωEq hTEq hWordCirc hR3)).elim

/-- **SUBFAMILY CLOSURE 2 (BASIS-COMMUTING `siteA` + ARBITRARY `siteB` ON `IGGI_A_C2_OPRANK_LE3_V2`):**
Discharges every `IGGI_A_C2_OPRANK_LE3_V2` chart admitting a non-scalar Hermitian `N : QMat`
commuting with `ctx_full.ω` on Alice and with every `.siteA` letter of `wordLetters` (arbitrary
`.siteB` letters, arbitrary cross-order `H`!), wired directly into frozen `iggi_a_v2_1cell_remaining`. -/
theorem iggi_a_le3_comm_blockDiag_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hCommN : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T → localCircuit wordLetters = ctx_full.T →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ∃ N : CMatrix Qubit Qubit, N.IsHermitian ∧ (∀ c : ℂ, N ≠ c • (1 : CMatrix Qubit Qubit)) ∧
        Commute (N ⊗ₖ (1 : CMatrix Qubit Qubit)) ctx_full.ω.matrix ∧
        ∀ g : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest),
          LocalLetter.siteA g ∈ wordLetters →
          Commute (N ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters _temporalLetters _Ktilde _f hωEq hTEq _hWordMem _hTempMem hWordCirc
    _hTempCirc _hkFull _hf _hOpp _hKth _hKtsq _hKtcomm _hCmpFull hOutFull _hOne hR3
  obtain ⟨N, hNh, hNS, hωc, hAc⟩ := hCommN ctx_full wordLetters hωEq hTEq hWordCirc hR3
  apply not_gie_of_ppt m
  rw [← hOutFull]
  exact IGGIAOpRankLe3Close.iggi_a_le3_comm_blockDiag_ppt ctx_full wordLetters hWordCirc
    N hNh hNS hωc hAc (m.point.mediator.reindex e)

/-- **SUBFAMILY CLOSURE 3 (ARBITRARY-LENGTH 2-ROUND SINGLE-EDGE `IGGI_A_C2_OPRANK_LE3_V2`, ZERO `hNoCross`):**
Discharges every 2-round (`allSiteA ++ allSiteB` or `allSiteB ++ allSiteA`, arbitrary length!)
single-edge chart on `IGGI_A_C2_OPRANK_LE3_V2` (arbitrary cross-order `H`, all `r_op ≤ 3`!),
wired directly into frozen `iggi_a_v2_1cell_remaining`. -/
theorem iggi_a_le3_twoRound_singleEdge_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hSE : IsSingleEdge H)
    (hTwoRound : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T → localCircuit wordLetters = ctx_full.T →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ∃ w₁ w₂ : List (LocalLetter (Fin rest)), wordLetters = w₁ ++ w₂ ∧
        (((∀ l ∈ w₁, ∃ U, l = .siteA U) ∧ (∀ l ∈ w₂, ∃ V, l = .siteB V)) ∨
         ((∀ l ∈ w₁, ∃ V, l = .siteB V) ∧ (∀ l ∈ w₂, ∃ U, l = .siteA U)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters _temporalLetters _Ktilde _f hωEq hTEq hWordMem _hTempMem hWordCirc
    _hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm _hCmpFull hOutFull _hOne hR3
  obtain ⟨u, v, huv, hSE'⟩ := hSE
  have hGR : IsGaugeReal H := isGaugeReal_of_singleEdge H hH u v huv hSE'
  obtain ⟨w₁, w₂, rfl, hSplit⟩ := hTwoRound ctx_full wordLetters hωEq hTEq hWordCirc hR3
  apply not_gie_of_ppt m
  rw [← hOutFull]
  exact ctx_twoRound_word_gaugeReal_ppt ctx_full H hkFull hGR w₁ w₂
    (fun l hl => (hWordMem l (List.mem_append_left w₂ hl)).1)
    (fun l hl => (hWordMem l (List.mem_append_right w₁ hl)).1)
    hWordCirc hSplit (m.point.mediator.reindex e)

end SixBirdsQGGR.Verdict
