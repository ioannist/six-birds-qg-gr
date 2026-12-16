import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

/-!
The diagonal one-site branch of Strict B2 at any native slice rank.
The input-side clock acts on each physical order rectangle before the
mixed word. The one-site factorization and diagonal edge argument adapt
`HeadlineShadowGQuantumB2R4.lean`, §§2–3, SHA-256
`e66ad2d238f21e378b1556b751985a926b921e5e0653197be1f630d36c242653`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice siteB_slice_temporal_action trace_kronecker_pairing trace_partialTrace_pairing
  coupled_heisenberg_entry clockHeisenbergSlice_matUnit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private temporal_power_mem temporal_right_supported_readout two_qubit_kronecker_pow
  activeUnitary_of_admitted_lift
  local_power_adjoint_mul
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private compressed_effect_swap swap_local_siteA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

private theorem unitary_of_starAlgHom_qubit
    (φ : CMatrix Qubit Qubit → CMatrix Qubit Qubit)
    (h1 : φ 1 = 1)
    (hadd : ∀ X Y, φ (X + Y) = φ X + φ Y)
    (hsmul : ∀ (c : ℂ) X, φ (c • X) = c • φ X)
    (hmul : ∀ X Y, φ (X * Y) = φ X * φ Y)
    (hadj : ∀ X, φ Xᴴ = (φ X)ᴴ) :
    ∃ A : CMatrix Qubit Qubit, Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧ ∀ O, φ O = Aᴴ * O * A := by
  let E : Qubit → Qubit → CMatrix Qubit Qubit := fun a b => Matrix.single a b (1 : ℂ)
  have hE_mul : ∀ a b c d : Qubit, E a b * E c d = if b = c then E a d else 0 := by
    intro a b c d
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.single_apply]
    by_cases hbc : b = c
    · subst hbc
      rw [Finset.sum_eq_single b]
      · by_cases hai : a = i <;> by_cases hdj : d = j <;> simp [hai, hdj]
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · simp only [if_neg hbc, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hbk : b = k
      · subst hbk; simp [Ne.symm hbc]
      · simp [hbk]
  have hE_adj : ∀ a b : Qubit, (E a b)ᴴ = E b a := by
    intro a b; ext i j
    simp only [E, Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : a = j ∧ b = i
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h1 : ¬ (b = i ∧ a = j) := fun ⟨hbi, haj⟩ => h ⟨haj, hbi⟩
      simp [h, h1]
  have hE_sum : E 0 0 + E 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have h00_ne : φ (E 0 0) ≠ 0 := by
    intro h0
    have h11 : φ (E 1 1) = 0 := by
      have hEq : E 1 1 = E 1 0 * E 0 0 * E 0 1 := by simp [hE_mul]
      rw [hEq, hmul, hmul, h0, Matrix.mul_zero, Matrix.zero_mul]
    have hSum : φ 1 = 0 := by rw [← hE_sum, hadd, h0, h11, add_zero]
    rw [h1] at hSum
    have h01 := congrFun (congrFun hSum 0) 0
    simp at h01
  have h00_herm : (φ (E 0 0))ᴴ = φ (E 0 0) := by rw [← hadj, hE_adj]
  have h00_idem : φ (E 0 0) * φ (E 0 0) = φ (E 0 0) := by rw [← hmul, hE_mul]; simp
  -- Pick a nonzero column `k` of `φ (E 0 0)` and normalize it to unit vector `u0`:
  have hExCol : ∃ k : Qubit, (fun i => φ (E 0 0) i k) ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply h00_ne
    ext i k
    exact congrFun (hAll k) i
  obtain ⟨k0, hk0⟩ := hExCol
  let v0 : Qubit → ℂ := fun i => φ (E 0 0) i k0
  have hv0_norm_pos : 0 < (star v0 ⬝ᵥ v0).re := by
    have h1 : (star v0 ⬝ᵥ v0).re = ‖v0 0‖ ^ 2 + ‖v0 1‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_re]
      have hSq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hSq, hSq]
    rw [h1]
    by_contra hLe
    push_neg at hLe
    have h0 : ‖v0 0‖ = 0 := by nlinarith [norm_nonneg (v0 0), norm_nonneg (v0 1)]
    have h1' : ‖v0 1‖ = 0 := by nlinarith [norm_nonneg (v0 0), norm_nonneg (v0 1)]
    apply hk0; ext i; fin_cases i
    · exact norm_eq_zero.mp h0
    · exact norm_eq_zero.mp h1'
  let r : ℝ := Real.sqrt (star v0 ⬝ᵥ v0).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv0_norm_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  let u0 : Qubit → ℂ := (r : ℂ)⁻¹ • v0
  have hu0_norm : star u0 ⬝ᵥ u0 = 1 := by
    have hRe : star v0 ⬝ᵥ v0 = ((star v0 ⬝ᵥ v0).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_im, Complex.ofReal_im]
        have hIm : ∀ z : ℂ, (star z * z).im = 0 := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
        rw [hIm, hIm, add_zero]
    have h1 : star u0 ⬝ᵥ u0 = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * (star v0 ⬝ᵥ v0) := by
      simp only [u0, Pi.star_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two,
        star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [h1, hRe]
    have hSq : (r : ℂ) * (r : ℂ) = ((star v0 ⬝ᵥ v0).re : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (le_of_lt hv0_norm_pos)
    rw [← hSq]; field_simp [hr_ne]
  have hu0_fix : (φ (E 0 0)).mulVec u0 = u0 := by
    ext i
    have hCol : (φ (E 0 0)).mulVec v0 = v0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v0] using congrFun (congrFun h00_idem j) k0
    simp only [u0, Matrix.mulVec_smul, hCol]
  let u1 : Qubit → ℂ := (φ (E 1 0)).mulVec u0
  have hAdjDot : ∀ (M : CMatrix Qubit Qubit) (x y : Qubit → ℂ),
      star (M.mulVec x) ⬝ᵥ y = star x ⬝ᵥ Mᴴ.mulVec y := by
    intro M x y
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hu1_norm : star u1 ⬝ᵥ u1 = 1 := by
    calc star u1 ⬝ᵥ u1
        = star u0 ⬝ᵥ ((φ (E 1 0))ᴴ * φ (E 1 0)).mulVec u0 := by
          simp only [u1, hAdjDot, Matrix.mulVec_mulVec]
      _ = star u0 ⬝ᵥ (φ (E 0 0)).mulVec u0 := by
          rw [← hadj, hE_adj, ← hmul, hE_mul]; simp
      _ = 1 := by rw [hu0_fix, hu0_norm]
  have hu01_orth : star u0 ⬝ᵥ u1 = 0 := by
    calc star u0 ⬝ᵥ u1
        = star ((φ (E 0 0)).mulVec u0) ⬝ᵥ (φ (E 1 0)).mulVec u0 := by rw [hu0_fix]
      _ = star u0 ⬝ᵥ ((φ (E 0 0))ᴴ * φ (E 1 0)).mulVec u0 := by
          rw [hAdjDot, Matrix.mulVec_mulVec]
      _ = star u0 ⬝ᵥ (φ (E 0 0) * φ (E 1 0)).mulVec u0 := by rw [h00_herm]
      _ = 0 := by
          have hZ : φ (0 : CMatrix Qubit Qubit) = 0 := by
            have := hsmul 0 (1 : CMatrix Qubit Qubit); simpa using this
          rw [← hmul, hE_mul]; simp [hZ]
  -- Build unitary `U` with columns `u0, u1`, and set `A := Uᴴ`!
  let U : CMatrix Qubit Qubit := fun i j => if j = 0 then u0 i else u1 i
  have hUU : Uᴴ * U = 1 := by
    ext j1 j2
    have h10 : star u1 ⬝ᵥ u0 = 0 := by
      have h := congrArg star hu01_orth
      simpa [dotProduct, star_sum, star_mul', mul_comm] using h
    fin_cases j1 <;> fin_cases j2
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu0_norm
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu01_orth
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using h10
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu1_norm
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hPhiE : ∀ a b : Qubit, φ (E a b) = U * E a b * Uᴴ := by
    have hMulCol : ∀ a b j : Qubit, (φ (E a b)).mulVec (fun i => U i j) =
        (if b = j then (fun i => U i a) else 0) := by
      intro a b j
      have hZero : φ (0 : CMatrix Qubit Qubit) = 0 := by
        have := hsmul 0 (1 : CMatrix Qubit Qubit); simpa using this
      fin_cases j
      · have hU0 : (fun i => U i 0) = u0 := by ext i; simp [U]
        change (φ (E a b)).mulVec (fun i => U i 0) = if b = 0 then (fun i => U i a) else 0
        rw [hU0, ← hu0_fix, Matrix.mulVec_mulVec, ← hmul, hE_mul]
        fin_cases b
        · fin_cases a
          · ext i; simpa [U] using congrFun hu0_fix i
          · ext i; simp [U, u1]
        · simp [hZero]
      · have hU1 : (fun i => U i 1) = u1 := by ext i; simp [U]
        change (φ (E a b)).mulVec (fun i => U i 1) = if b = 1 then (fun i => U i a) else 0
        rw [hU1]; simp only [u1, Matrix.mulVec_mulVec, ← hmul, hE_mul]
        fin_cases b
        · simp [hZero]
        · fin_cases a
          · ext i; simpa [U] using congrFun hu0_fix i
          · ext i; simp [U, u1]
    intro a b
    have hEqU : φ (E a b) * U = U * E a b := by
      ext i j
      have hc := congrFun (hMulCol a b j) i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, E, Matrix.single_apply] at hc ⊢
      rw [hc]
      rw [Finset.sum_eq_single a]
      · by_cases hbj : b = j <;> simp [hbj]
      · intro k _ hka; simp [Ne.symm hka]
      · intro h; exact (h (Finset.mem_univ a)).elim
    calc φ (E a b) = φ (E a b) * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (φ (E a b) * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = U * E a b * Uᴴ := by rw [hEqU]
  refine ⟨Uᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hUU',
    by rw [Matrix.conjTranspose_conjTranspose]; exact hUU, fun O => ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  have hDecomp : O = O 0 0 • E 0 0 + O 0 1 • E 0 1 + O 1 0 • E 1 0 + O 1 1 • E 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  conv_lhs => rw [hDecomp]
  rw [hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, hPhiE, hPhiE, hPhiE, hPhiE]
  conv_rhs => rw [hDecomp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Diagonal-controlled local unitary `∑_i A_i ⊗ E_{ii}` on `Qubit × M`. -/
def diagControlledA {M : Type*} [DecidableEq M] (A : M → CMatrix Qubit Qubit) :
    CMatrix (Qubit × M) (Qubit × M) :=
  fun x y => if x.2 = y.2 then A x.2 x.1 y.1 else 0

/-- **Case I (Diagonal-Orbit) Factorization:**
If a unitary `g` on `Qubit × M` has purely diagonal mediator blocks in `α_g(O) = gᴴ (O ⊗ 1) g`
for all `O : CMatrix Qubit Qubit`, then `g = (1 ⊗ V) * diagControlledA A` for unitary `V` and `A i`! -/
private theorem diagonal_orbit_factorization {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hg_unit : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hDiag : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (i j : M), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, j) = 0) :
    ∃ (V : CMatrix M M) (A : M → CMatrix Qubit Qubit),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
      g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A := by
  have hBlock : ∀ i : M, ∃ Ai : CMatrix Qubit Qubit,
      Aiᴴ * Ai = 1 ∧ Ai * Aiᴴ = 1 ∧
      ∀ O : CMatrix Qubit Qubit,
        (fun a1 a2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, i)) = Aiᴴ * O * Ai := by
    intro i
    apply unitary_of_starAlgHom_qubit
      (fun O a1 a2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, i))
    · ext a1 a2
      have h1 : (1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M) = 1 := by
        ext ⟨x1, y1⟩ ⟨x2, y2⟩
        by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2 <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx, hy]
      rw [h1, Matrix.mul_one, hg_unit.1]
      simp [Matrix.one_apply]
    · intro X Y; ext a1 a2
      have hKr : (X + Y) ⊗ₖ (1 : CMatrix M M) = X ⊗ₖ 1 + Y ⊗ₖ 1 := by
        ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
      rw [hKr, Matrix.mul_add, Matrix.add_mul]; rfl
    · intro c X; ext a1 a2
      have hKr : (c • X) ⊗ₖ (1 : CMatrix M M) = c • (X ⊗ₖ (1 : CMatrix M M)) := by
        ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]
      rw [hKr, Matrix.mul_smul, Matrix.smul_mul]; rfl
    · intro X Y; ext a1 a2
      have hMul : (gᴴ * (X ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (Y ⊗ₖ (1 : CMatrix M M)) * g) =
          gᴴ * ((X * Y) ⊗ₖ (1 : CMatrix M M)) * g := by
        have hKr : (X ⊗ₖ (1 : CMatrix M M)) * (Y ⊗ₖ (1 : CMatrix M M)) = (X * Y) ⊗ₖ 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        calc (gᴴ * (X ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (Y ⊗ₖ (1 : CMatrix M M)) * g)
            = gᴴ * ((X ⊗ₖ 1) * (g * gᴴ) * (Y ⊗ₖ 1)) * g := by simp only [Matrix.mul_assoc]
          _ = gᴴ * ((X ⊗ₖ 1) * (Y ⊗ₖ 1)) * g := by rw [hg_unit.2, Matrix.mul_one]
          _ = gᴴ * ((X * Y) ⊗ₖ 1) * g := by rw [hKr]
      rw [← hMul, Matrix.mul_apply, Fintype.sum_prod_type]
      conv_rhs => rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a3 _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [hDiag X a1 a3 i j (Ne.symm hji), zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro X; ext a1 a2
      have hKr : Xᴴ ⊗ₖ (1 : CMatrix M M) = (X ⊗ₖ (1 : CMatrix M M))ᴴ := by
        ext ⟨x1, y1⟩ ⟨x2, y2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          star_mul', apply_ite star, star_one, star_zero, eq_comm]
      have hAdj : gᴴ * (Xᴴ ⊗ₖ (1 : CMatrix M M)) * g = (gᴴ * (X ⊗ₖ (1 : CMatrix M M)) * g)ᴴ := by
        rw [hKr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hAdj]; rfl
  choose A hA_u1 hA_u2 hA_eq using hBlock
  let C : CMatrix (Qubit × M) (Qubit × M) := diagControlledA A
  have hC_u1 : Cᴴ * C = 1 := by
    ext ⟨a1, i1⟩ ⟨a2, i2⟩
    simp only [C, diagControlledA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hi : i1 = i2
    · subst hi
      have hSum : ∑ a3 : Qubit, ∑ j : M,
          star (if j = i1 then A j a3 a1 else 0) * (if j = i1 then A j a3 a2 else 0) =
          ((A i1)ᴴ * A i1) a1 a2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.sum_eq_single i1]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact (h (Finset.mem_univ i1)).elim
      rw [hSum, hA_u1 i1]
      by_cases ha : a1 = a2 <;> simp [ha, Matrix.one_apply]
    · simp only [Prod.mk.injEq, hi, and_false, ite_false]
      refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : j = i1
      · subst h1; simp [hi]
      · simp [h1]
  have hC_u2 : C * Cᴴ = 1 := mul_eq_one_comm.mp hC_u1
  let W : CMatrix (Qubit × M) (Qubit × M) := g * Cᴴ
  have hW_u1 : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ, hg_unit.1, Matrix.one_mul, hC_u2]
  have hW_u2 : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_u1
  -- Show `W` commutes with `O ⊗ 1` for EVERY `O`:
  have hW_comm : ∀ O : CMatrix Qubit Qubit,
      W * (O ⊗ₖ (1 : CMatrix M M)) = (O ⊗ₖ (1 : CMatrix M M)) * W := by
    intro O
    have hConj : Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W = O ⊗ₖ (1 : CMatrix M M) := by
      -- First check `gᴴ * (O ⊗ 1) * g = Cᴴ * (O ⊗ 1) * C`:
      have hgC : gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g = Cᴴ * (O ⊗ₖ (1 : CMatrix M M)) * C := by
        ext ⟨a1, i1⟩ ⟨a2, i2⟩
        by_cases hi : i1 = i2
        · subst hi
          have hL := congrFun (congrFun (hA_eq i1 O) a1) a2
          rw [hL]
          simp only [C, diagControlledA, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type]
          symm
          refine Finset.sum_congr rfl fun a4 _ => ?_
          rw [Finset.sum_eq_single i1]
          · simp only [ite_true]
            rw [Fintype.sum_prod_type]
            refine congrArg (· * A i1 a4 a2) ?_
            refine Finset.sum_congr rfl fun a3 _ => ?_
            rw [Finset.sum_eq_single i1]
            · simp
            · intro j _ hji; simp [hji]
            · intro h; exact (h (Finset.mem_univ i1)).elim
          · intro j _ hji; simp [hji]
          · intro h; exact (h (Finset.mem_univ i1)).elim
        · rw [hDiag O a1 a2 i1 i2 hi]
          symm
          simp only [C, diagControlledA, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a4 _ => Finset.sum_eq_zero fun j2 _ => ?_
          by_cases hj2 : j2 = i2
          · rw [if_pos hj2]
            rw [Fintype.sum_prod_type]
            have h0 : ∑ a3 : Qubit, ∑ j1 : M,
                star (if j1 = i1 then A j1 a3 a1 else 0) * (O a3 a4 * if j1 = j2 then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun j1 _ => ?_
              by_cases h1 : j1 = i1
              · have hne : j1 ≠ j2 := by rw [h1, hj2]; exact hi
                simp [hne]
              · simp [h1]
            rw [h0, zero_mul]
          · simp [hj2]
      calc Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W
          = C * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) * Cᴴ := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = C * (Cᴴ * (O ⊗ₖ (1 : CMatrix M M)) * C) * Cᴴ := by rw [hgC]
        _ = (C * Cᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
        _ = O ⊗ₖ (1 : CMatrix M M) := by rw [hC_u2, Matrix.one_mul, Matrix.mul_one]
    calc W * (O ⊗ₖ (1 : CMatrix M M))
        = W * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) := by rw [hConj]
      _ = (W * Wᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * W := by simp only [Matrix.mul_assoc]
      _ = (O ⊗ₖ (1 : CMatrix M M)) * W := by rw [hW_u2, Matrix.one_mul]
  -- Extract `V i j := W (0, i) (0, j)` from `W * (E_{ab} ⊗ 1) = (E_{ab} ⊗ 1) * W`:
  let V : CMatrix M M := fun i j => W (0, i) (0, j)
  have hW_eq : W = (1 : CMatrix Qubit Qubit) ⊗ₖ V := by
    have hSingle : ∀ (a b c d : Qubit) (i j : M),
        (if d = b then W (c, i) (a, j) else 0) = (if c = a then W (b, i) (d, j) else 0) := by
      intro a b c d i j
      have h1 := congrFun (congrFun (hW_comm (Matrix.single a b (1 : ℂ))) (c, i)) (d, j)
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply] at h1
      rw [Fintype.sum_prod_type] at h1
      have hLHS : ∑ a' : Qubit, ∑ m' : M,
          W (c, i) (a', m') * ((if a = a' ∧ b = d then (1 : ℂ) else 0) * if m' = j then 1 else 0) =
          if d = b then W (c, i) (a, j) else 0 := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single j]
          · by_cases hdb : d = b
            · subst hdb; simp
            · simp [hdb, Ne.symm hdb]
          · intro m' _ hm'; simp [hm']
          · intro h; exact (h (Finset.mem_univ j)).elim
        · intro a' _ ha'; refine Finset.sum_eq_zero fun m' _ => ?_; simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hRHS : ∑ x : Qubit × M,
          ((if a = c ∧ b = x.1 then (1 : ℂ) else 0) * if i = x.2 then 1 else 0) * W x (d, j) =
          if c = a then W (b, i) (d, j) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single i]
          · by_cases hca : c = a
            · subst hca; simp
            · simp [hca, Ne.symm hca]
          · intro m' _ hm'; simp [Ne.symm hm']
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro a' _ ha'; refine Finset.sum_eq_zero fun m' _ => ?_; simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ b)).elim
      rw [hLHS, hRHS] at h1; exact h1
    ext ⟨a1, i⟩ ⟨a2, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, V]
    fin_cases a1 <;> fin_cases a2
    · simp
    · have h := hSingle 0 0 0 1 i j; simpa using h.symm
    · have h := hSingle 0 0 1 0 i j; simpa using h
    · have h := hSingle 0 1 0 1 i j; simpa using h.symm
  have hV_u1 : Vᴴ * V = 1 := by
    ext i j
    have h1 := congrFun (congrFun hW_u1 (0, i)) (0, j)
    rw [hW_eq] at h1
    have hKr : ((1 : CMatrix Qubit Qubit) ⊗ₖ V)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ V) =
        (1 : CMatrix Qubit Qubit) ⊗ₖ (Vᴴ * V) := by
      have hAdj : ((1 : CMatrix Qubit Qubit) ⊗ₖ V)ᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          star_mul', apply_ite star, star_one, star_zero, eq_comm]
      rw [hAdj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hKr] at h1
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h1
  refine ⟨V, A, ⟨hV_u1, mul_eq_one_comm.mp hV_u1⟩, fun i => ⟨hA_u1 i, hA_u2 i⟩, ?_⟩
  calc g = g * (Cᴴ * C) := by rw [hC_u1, Matrix.mul_one]
    _ = W * C := by simp only [W, Matrix.mul_assoc]
    _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A := by rw [hW_eq]


private theorem matterMarginalA_trace_one (ω : Density Path) :
    (matterMarginalA ω.matrix).trace = 1 := by
  simpa [matterMarginalA,Matrix.trace,Fintype.sum_prod_type] using ω.trace_one

private lemma localLiftA_entry {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (a1 b1 a2 b2 : Qubit) (m1 m2 : M) :
    localLiftA g ((a1, b1), m1) ((a2, b2), m2) = if b1 = b2 then g (a1, m1) (a2, m2) else 0 := by
  simp only [localLiftA, Matrix.submatrix_apply, agLayout, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hb : b1 = b2 <;> simp [hb]

private lemma localLiftA_conjTranspose {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftA g)ᴴ = localLiftA gᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.conjTranspose_apply, localLiftA_entry]
  by_cases hb : b1 = b2
  · subst hb; simp
  · simp [hb, Ne.symm hb]

private lemma swapWholeMatrix_localLiftA {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) :
    swapWholeMatrix (localLiftA h) = localLiftB h := swap_local_siteA h

private lemma inQuantumShadowKernel_swap_iff {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (X : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  change InQuantumShadowKernel (swapPathMatrix ctx.ω.matrix) (swapWholeMatrix ctx.T) X ↔ _
  simp only [InQuantumShadowKernel, compressed_effect_swap]

private lemma localLiftA_unitary_of_mem {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 :=
  let h := activeUnitary_of_admitted_lift ctx g (Or.inl hg)
  ⟨h,mul_eq_one_comm.mp h⟩

private lemma localLiftB_unitary_of_mem {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 :=
  let h := activeUnitary_of_admitted_lift ctx g (Or.inr hg)
  ⟨h,mul_eq_one_comm.mp h⟩

private lemma diagControlledA_conjTranspose {M : Type*} [Fintype M] [DecidableEq M]
    (A : M → CMatrix Qubit Qubit) :
    (diagControlledA A)ᴴ = diagControlledA (fun m => (A m)ᴴ) := by
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  simp only [Matrix.conjTranspose_apply, diagControlledA]
  by_cases h12 : m1 = m2
  · subst h12; simp
  · simp [h12, Ne.symm h12]

/-- Helper: `diagControlledA Aᴴ * (O ⊗ₖ 1) * diagControlledA A = diagControlledA (fun m => (A m)ᴴ * O * A m)`. -/
private lemma diagControlledA_conj_kron_one {M : Type*} [Fintype M] [DecidableEq M]
    (A : M → CMatrix Qubit Qubit) (O : CMatrix Qubit Qubit) :
    diagControlledA (fun m => (A m)ᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * diagControlledA A =
      diagControlledA (fun m => (A m)ᴴ * O * A m) := by
  ext ⟨x1, m1⟩ ⟨x2, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h12 : m1 = m2
  · subst h12; simp only [diagControlledA, ↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_eq_single m1]
    · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m1]
      · simp [Matrix.kroneckerMap_apply, diagControlledA, Matrix.mul_apply]
      · intro m _ hm; exact Finset.sum_eq_zero fun c _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm]
      · intro h0; exact (h0 (Finset.mem_univ m1)).elim
    · intro m _ hm; exact Finset.sum_eq_zero fun b _ => by simp [hm]
    · intro h0; exact (h0 (Finset.mem_univ m1)).elim
  · simp only [diagControlledA, h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hm2 : m = m2
    · rw [hm2, Matrix.mul_apply, Fintype.sum_prod_type]
      have hZ : ∑ x : Qubit, ∑ y : M, diagControlledA (fun m => (A m)ᴴ) (x1, m1) (x, y) *
          (O ⊗ₖ (1 : CMatrix M M)) (x, y) (b, m2) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
          by_cases hy : y = m1
          · rw [hy]; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h12]
          · simp [diagControlledA, Ne.symm hy]
      rw [hZ, zero_mul]
    · simp [hm2]


/-- Diagonal one-site Heisenberg blocks characterize a mediator unitary
following controlled qubit unitaries. -/
theorem activeHeisenbergBlock_diagonal_iff_factorized {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1 ∧ g * gᴴ = 1) :
    (∀ O u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0) ↔
      ∃ (V : CMatrix M M) (A : M → CMatrix Qubit Qubit),
        (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
        (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
        g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A := by
  constructor
  · exact diagonal_orbit_factorization g hg
  · rintro ⟨V,A,hV,_,rfl⟩ O u v i j hij
    have hmid :
        ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * (1 ⊗ₖ V) =
          O ⊗ₖ 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_one, hV.1]
    have hf : ((((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A)ᴴ *
          (O ⊗ₖ (1 : CMatrix M M)) * ((1 ⊗ₖ V) * diagControlledA A)) =
        diagControlledA (fun i => (A i)ᴴ * O * A i) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        diagControlledA_conjTranspose]
      calc _ = diagControlledA (fun i => (A i)ᴴ) *
          ((1 ⊗ₖ Vᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * (1 ⊗ₖ V)) *
          diagControlledA A := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hmid,diagControlledA_conj_kron_one]
    simp only [activeHeisenbergBlock,hf,diagControlledA,hij,if_false]

private lemma diagFactor_apply {M : Type*} [Fintype M] [DecidableEq M]
    (V : CMatrix M M) (A : M → CMatrix Qubit Qubit) (a1 a2 : Qubit) (i j : M) :
    (((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A) (a1, i) (a2, j) =
      V i j * A j a1 a2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.kroneckerMap_apply, diagControlledA]
    · intro m _ hm; simp [diagControlledA, hm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hr]
  · intro h; exact (h (Finset.mem_univ a1)).elim

/-- **Exact Column Projector Formula (`Theorem 1B` Key Identity):**
For ANY diagonal-orbit `A`-gate `g = (1 ⊗ Vg) * diagControlledA Ag` (`Ag i` unitary), the
compressed literal population of `gᴴ` at outcome `k` equals the rank-1 column projector
`|col_k(Vg)⟩⟨col_k(Vg)|` with zero phase ambiguity! -/
private lemma compressedEffect_diagFactor_adj {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit)
    (hAg_right : ∀ i, Ag i * (Ag i)ᴴ = 1)
    (hg_eq : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag)
    (k i j : Qubit × B) :
    compressedEffect ctx.ω.matrix (localLiftA gᴴ) k i j = Vg i k * star (Vg j k) := by
  rw [compressedEffect_localLiftA_eq]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hInner (a b : Qubit) :
      (∑ r : Qubit,
        ketBra (fun m => star (gBlk gᴴ r b k m)) (fun m => star (gBlk gᴴ r a k m)) i j) =
      (Vg i k * star (Vg j k)) * (Ag k * (Ag k)ᴴ) b a := by
    simp only [ketBra,Matrix.vecMulVec_apply,Pi.star_apply,gBlk,
      Matrix.conjTranspose_apply,star_star,hg_eq,diagFactor_apply,star_mul']
    rw [Matrix.mul_apply,Finset.mul_sum]
    simp only [Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hInner,hAg_right k,Matrix.one_apply]
  have hSum (a : Qubit) :
      (∑ b : Qubit, matterMarginalA ctx.ω.matrix a b *
          ((Vg i k * star (Vg j k)) * (if b = a then 1 else 0))) =
        matterMarginalA ctx.ω.matrix a a * (Vg i k * star (Vg j k)) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [hSum]
  rw [← Finset.sum_mul, show (∑ a : Qubit, matterMarginalA ctx.ω.matrix a a) = 1
    from matterMarginalA_trace_one ctx.ω, one_mul]

private lemma nonmonomial_Vg_forces_single_edge {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg_mem : localLiftA g ∈ ctx.G)
    (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit)
    (hVg_right : Vg * Vgᴴ = 1) (hAg_right : ∀ i, Ag i * (Ag i)ᴴ = 1)
    (hg_eq : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag)
    (k1 u v : Qubit × B) (huv : u ≠ v) (hu1 : Vg u k1 ≠ 0) (hv1 : Vg v k1 ≠ 0) :
    (∀ i j : Qubit × B, i ≠ j → (H i j ≠ 0 ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u))) ∧
    (∀ (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g0 ∈ ctx.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (A0 : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, A0 i * (A0 i)ᴴ = 1) →
      g0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA A0 →
      ∀ k i j : Qubit × B, i ≠ j → V0 i k ≠ 0 → V0 j k ≠ 0 →
        (i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  have hgAdj_mem : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg_mem
  have hColMem : ∀ k : Qubit × B, ∃ c : ℝ, ∀ i j : Qubit × B, i ≠ j →
      Vg i k * star (Vg j k) = (c : ℂ) * H i j := by
    intro k
    obtain ⟨Dk, ck, hEq⟩ := compressedEffect_in_L_real ctx H hH_herm hH_diag hH_ne hKer
      (localLiftA gᴴ) hgAdj_mem k
    refine ⟨ck, fun i j hij => ?_⟩
    rw [← compressedEffect_diagFactor_adj ctx g Vg Ag hAg_right hg_eq k i j, hEq]
    simp [hij]
  choose c hc using hColMem
  have hHuv_and_c1 : H u v ≠ 0 ∧ c k1 ≠ 0 := by
    have h1 := hc k1 u v huv
    have hne : Vg u k1 * star (Vg v k1) ≠ 0 := mul_ne_zero hu1 (star_ne_zero.mpr hv1)
    rw [h1] at hne
    exact ⟨right_ne_zero_of_mul hne, fun h0 => left_ne_zero_of_mul hne (by simp [h0])⟩
  have hSumC : ∑ k : Qubit × B, c k = 0 := by
    have hSum0 : (∑ k : Qubit × B, Vg u k * star (Vg v k)) = 0 := by
      have h1 := congrFun (congrFun hVg_right u) v
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, huv] using h1
    have hSum1 : (∑ k : Qubit × B, ((c k : ℂ) * H u v)) = 0 := by
      rw [← hSum0]
      exact Finset.sum_congr rfl fun k _ => (hc k u v huv).symm
    rw [← Finset.sum_mul] at hSum1
    have hC0 : (∑ k : Qubit × B, (c k : ℂ)) = 0 := (mul_eq_zero.mp hSum1).resolve_right hHuv_and_c1.1
    have hRe := congrArg Complex.re hC0
    simpa using hRe
  have hExOpp : ∃ k2 : Qubit × B, c k1 * c k2 < 0 := by
    by_contra hAll; push_neg at hAll
    have hSumPos : 0 < ∑ k : Qubit × B, c k1 * c k := by
      calc 0 < c k1 * c k1 := mul_self_pos.mpr hHuv_and_c1.2
        _ ≤ ∑ k : Qubit × B, c k1 * c k :=
            Finset.single_le_sum (fun k _ => hAll k) (Finset.mem_univ k1)
    rw [← Finset.mul_sum, hSumC, mul_zero] at hSumPos
    exact lt_irrefl 0 hSumPos
  obtain ⟨k2, hk2_opp⟩ := hExOpp
  have hc2_ne : c k2 ≠ 0 := fun h0 => by simp [h0] at hk2_opp
  have hOnlyEdge : ∀ i j : Qubit × B, i ≠ j → (H i j ≠ 0 ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
    intro i j hij
    constructor
    · intro hHij
      by_contra hNotUV
      have hExThird : ∃ w : Qubit × B, w ≠ u ∧ w ≠ v ∧ Vg w k1 ≠ 0 ∧ Vg w k2 ≠ 0 := by
        have hnz : ∀ k, c k ≠ 0 → Vg i k ≠ 0 ∧ Vg j k ≠ 0 := by
          intro k hck
          have h1 := hc k i j hij
          have hprod : Vg i k * star (Vg j k) ≠ 0 := by
            rw [h1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hck) hHij
          exact ⟨left_ne_zero_of_mul hprod, star_ne_zero.mp (right_ne_zero_of_mul hprod)⟩
        by_cases hi : i ≠ u ∧ i ≠ v
        · exact ⟨i, hi.1, hi.2, (hnz k1 hHuv_and_c1.2).1, (hnz k2 hc2_ne).1⟩
        · have hj : j ≠ u ∧ j ≠ v := by
            push_neg at hi hNotUV
            by_cases hiu : i = u
            · subst hiu; exact ⟨Ne.symm hij, hNotUV.1 rfl⟩
            · have hiv : i = v := hi hiu; subst hiv; exact ⟨hNotUV.2 rfl, Ne.symm hij⟩
          exact ⟨j, hj.1, hj.2, (hnz k1 hHuv_and_c1.2).2, (hnz k2 hc2_ne).2⟩
      obtain ⟨w, hwu, hwv, hw1, hw2⟩ := hExThird
      have hu2 : Vg u k2 ≠ 0 := by
        have h1 := hc k2 u v huv
        have hprod : Vg u k2 * star (Vg v k2) ≠ 0 := by
          rw [h1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc2_ne) hHuv_and_c1.1
        exact left_ne_zero_of_mul hprod
      have hv2 : Vg v k2 ≠ 0 := by
        have h1 := hc k2 u v huv
        have hprod : Vg u k2 * star (Vg v k2) ≠ 0 := by
          rw [h1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc2_ne) hHuv_and_c1.1
        exact star_ne_zero.mp (right_ne_zero_of_mul hprod)
      have hHuw : H u w ≠ 0 := by
        have h1 := hc k1 u w (Ne.symm hwu)
        have hprod : Vg u k1 * star (Vg w k1) ≠ 0 := mul_ne_zero hu1 (star_ne_zero.mpr hw1)
        rw [h1] at hprod; exact right_ne_zero_of_mul hprod
      have hTri : ∀ k : Qubit × B, c k ≠ 0 →
          (c k : ℂ) * (H u v * H v w) = ((‖Vg v k‖ ^ 2 : ℝ) : ℂ) * H u w := by
        intro k hck
        have h12 := hc k u v huv
        have h23 := hc k v w (Ne.symm hwv)
        have h13 := hc k u w (Ne.symm hwu)
        have hId : (Vg u k * star (Vg v k)) * (Vg v k * star (Vg w k)) =
            ((‖Vg v k‖ ^ 2 : ℝ) : ℂ) * (Vg u k * star (Vg w k)) := by
          have hN : star (Vg v k) * Vg v k = ((‖Vg v k‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (Vg u k * star (Vg v k)) * (Vg v k * star (Vg w k))
              = (star (Vg v k) * Vg v k) * (Vg u k * star (Vg w k)) := by ring
            _ = ((‖Vg v k‖ ^ 2 : ℝ) : ℂ) * (Vg u k * star (Vg w k)) := by rw [hN]
        rw [h12, h23, h13] at hId
        have hMul : (c k : ℂ) * ((c k : ℂ) * (H u v * H v w)) =
            (c k : ℂ) * (((‖Vg v k‖ ^ 2 : ℝ) : ℂ) * H u w) := by linear_combination hId
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hck) hMul
      have hEq1 := hTri k1 hHuv_and_c1.2
      have hEq2 := hTri k2 hc2_ne
      have hCross : ((c k1 * ‖Vg v k2‖ ^ 2 : ℝ) : ℂ) * H u w =
          ((c k2 * ‖Vg v k1‖ ^ 2 : ℝ) : ℂ) * H u w := by
        calc ((c k1 * ‖Vg v k2‖ ^ 2 : ℝ) : ℂ) * H u w
            = (c k1 : ℂ) * (((‖Vg v k2‖ ^ 2 : ℝ) : ℂ) * H u w) := by push_cast; ring
          _ = (c k1 : ℂ) * ((c k2 : ℂ) * (H u v * H v w)) := by rw [← hEq2]
          _ = (c k2 : ℂ) * ((c k1 : ℂ) * (H u v * H v w)) := by ring
          _ = (c k2 : ℂ) * (((‖Vg v k1‖ ^ 2 : ℝ) : ℂ) * H u w) := by rw [hEq1]
          _ = ((c k2 * ‖Vg v k1‖ ^ 2 : ℝ) : ℂ) * H u w := by push_cast; ring
      have hScal := mul_right_cancel₀ hHuw hCross
      have hReal : c k1 * ‖Vg v k2‖ ^ 2 = c k2 * ‖Vg v k1‖ ^ 2 := Complex.ofReal_injective hScal
      have hProd : (c k1 * c k2) * ‖Vg v k1‖ ^ 2 = c k1 ^ 2 * ‖Vg v k2‖ ^ 2 := by
        linear_combination -c k1 * hReal
      have hPos1 : 0 < ‖Vg v k1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
      have hPos2 : 0 < ‖Vg v k2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv2)
      have hPosC1 : 0 < c k1 ^ 2 := sq_pos_of_ne_zero hHuv_and_c1.2
      nlinarith
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hi, hj]; exact hHuv_and_c1.1
      · rw [hi, hj]
        have hHji : H v u = star (H u v) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH_herm.eq v) u).symm
        rw [hHji]; exact star_ne_zero.mpr hHuv_and_c1.1
  refine ⟨hOnlyEdge, ?_⟩
  intro g0 hg0 V0 A0 hA0_right hg0_eq k i j hij hVi hVj
  have hg0Adj : localLiftA g0ᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg0
  obtain ⟨Dk, ck, hEq⟩ := compressedEffect_in_L_real ctx H hH_herm hH_diag hH_ne hKer
    (localLiftA g0ᴴ) hg0Adj k
  have hEntry : V0 i k * star (V0 j k) = (ck : ℂ) * H i j := by
    rw [← compressedEffect_diagFactor_adj ctx g0 V0 A0 hA0_right hg0_eq k i j, hEq]
    simp [hij]
  have hHne : H i j ≠ 0 := by
    have hprod : V0 i k * star (V0 j k) ≠ 0 := mul_ne_zero hVi (star_ne_zero.mpr hVj)
    rw [hEntry] at hprod; exact right_ne_zero_of_mul hprod
  exact (hOnlyEdge i j hij).mp hHne

/-- Comparing `g = (1 ⊗ Vg) * diagControlledA Ag` with the diagonal factorization of `gᴴ`
shows `‖Vg' i j‖ = ‖Vg j i‖` and locks `Ag' j ∝ (Ag i)ᴴ` whenever `Vg j i ≠ 0`! -/
private lemma diagFactor_conj_entries {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (Vg Vg' : CMatrix M M) (Ag Ag' : M → CMatrix Qubit Qubit)
    (hAg_unit : ∀ i, (Ag i)ᴴ * Ag i = 1 ∧ Ag i * (Ag i)ᴴ = 1)
    (hAg'_unit : ∀ i, (Ag' i)ᴴ * Ag' i = 1 ∧ Ag' i * (Ag' i)ᴴ = 1)
    (hg_eq : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag)
    (hg'_eq : gᴴ = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg') * diagControlledA Ag')
    (i j : M) :
    (∀ a1 a2 : Qubit, Vg' i j * Ag' j a1 a2 = star (Vg j i) * (Ag i)ᴴ a1 a2) ∧
    (Vg' i j = 0 ↔ Vg j i = 0) := by
  have hPt : ∀ a1 a2 : Qubit, Vg' i j * Ag' j a1 a2 = star (Vg j i) * (Ag i)ᴴ a1 a2 := by
    intro a1 a2
    have h1 := congrFun (congrFun hg'_eq (a1, i)) (a2, j)
    rw [diagFactor_apply] at h1
    simp only [Matrix.conjTranspose_apply, hg_eq, diagFactor_apply, star_mul'] at h1
    simpa [Matrix.conjTranspose_apply] using h1.symm
  refine ⟨hPt, ?_⟩
  have hNorm : 2 * ‖Vg' i j‖ ^ 2 = 2 * ‖Vg j i‖ ^ 2 := by
    have hFrob : ∀ (c : ℂ) (U : CMatrix Qubit Qubit), Uᴴ * U = 1 →
        (∑ a1 : Qubit, ∑ a2 : Qubit, ‖c * U a1 a2‖ ^ 2) = 2 * ‖c‖ ^ 2 := by
      intro c U hU
      have hSumU : ∑ a1 : Qubit, ∑ a2 : Qubit, ‖U a1 a2‖ ^ 2 = 2 := by
        have hTr : (Matrix.trace (Uᴴ * U)).re = ∑ a1 : Qubit, ∑ a2 : Qubit, ‖U a1 a2‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [← hTr, hU]; norm_num [Matrix.trace, Fin.sum_univ_two]
      calc ∑ a1 : Qubit, ∑ a2 : Qubit, ‖c * U a1 a2‖ ^ 2
          = ∑ a1 : Qubit, ∑ a2 : Qubit, ‖c‖ ^ 2 * ‖U a1 a2‖ ^ 2 := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
                rw [norm_mul, mul_pow]
        _ = ‖c‖ ^ 2 * ∑ a1 : Qubit, ∑ a2 : Qubit, ‖U a1 a2‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => (Finset.mul_sum _ _ _).symm
        _ = 2 * ‖c‖ ^ 2 := by rw [hSumU]; ring
    have hEqSum : (∑ a1 : Qubit, ∑ a2 : Qubit, ‖Vg' i j * Ag' j a1 a2‖ ^ 2) =
        (∑ a1 : Qubit, ∑ a2 : Qubit, ‖star (Vg j i) * (Ag i)ᴴ a1 a2‖ ^ 2) :=
      Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by rw [hPt a1 a2]
    rw [hFrob _ _ (hAg'_unit j).1, hFrob _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact (hAg_unit i).2),
      norm_star] at hEqSum
    exact hEqSum
  constructor
  · intro h0; rw [h0, norm_zero] at hNorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro h0; rw [h0, norm_zero] at hNorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))


/-- Adjoint diagonality allows the two factorizations to use adjoint
mediator factors. A shared nonzero output row forces the controlled
unitaries of the two input columns to be proportional. -/
private theorem coherent_adjoint_factorization {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hg : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hd : ∀ O u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0)
    (hd' : ∀ O u v i j, i ≠ j → activeHeisenbergBlock gᴴ O u v i j = 0) :
    ∃ (V : CMatrix M M) (A A' : M → CMatrix Qubit Qubit),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
      (∀ i, (A' i)ᴴ * A' i = 1 ∧ A' i * (A' i)ᴴ = 1) ∧
      g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A ∧
      gᴴ = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * diagControlledA A' := by
  obtain ⟨V,U,hV,hU,hgV⟩ := (activeHeisenbergBlock_diagonal_iff_factorized g hg).mp hd
  have hgu : (gᴴ)ᴴ * gᴴ = 1 ∧ gᴴ * (gᴴ)ᴴ = 1 := by simpa using ⟨hg.2,hg.1⟩
  obtain ⟨W,T,_,hT,hgW⟩ := (activeHeisenbergBlock_diagonal_iff_factorized gᴴ hgu).mp hd'
  let P (i : M) (A : CMatrix Qubit Qubit) : Prop :=
    (Aᴴ * A = 1 ∧ A * Aᴴ = 1) ∧ ∃ z : ℂ, z ≠ 0 ∧ U i = z • A
  have hExists (i : M) : ∃ A, P i A := ⟨U i,hU i,1,one_ne_zero,by simp⟩
  let A (i : M) : CMatrix Qubit Qubit := Classical.epsilon (P i)
  have hA0 (i : M) : P i (A i) := Classical.epsilon_spec (hExists i)
  choose z hz hUeq using fun i => (hA0 i).2
  have hA (i : M) := (hA0 i).1
  have hMatch (i k : M) (hn : V k i ≠ 0) :
      ∃ c : ℂ, c ≠ 0 ∧ U i = c • (T k)ᴴ := by
    obtain ⟨hEntries,hSupport⟩ := diagFactor_conj_entries g V W U T hU hT hgV hgW i k
    have hw : W i k ≠ 0 := fun he => hn (hSupport.mp he)
    have he : W i k • T k = star (V k i) • (U i)ᴴ := Matrix.ext hEntries
    have hstar := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose,star_star] at hstar
    refine ⟨(V k i)⁻¹ * star (W i k),mul_ne_zero (inv_ne_zero hn) (star_ne_zero.mpr hw),?_⟩
    have hh := congrArg (fun Y : CMatrix Qubit Qubit => (V k i)⁻¹ • Y) hstar
    simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using hh.symm
  have hPick (i k : M) (hn : V k i ≠ 0) :
      A i = Classical.epsilon (fun Q : CMatrix Qubit Qubit =>
        (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ ∃ t : ℂ, t ≠ 0 ∧ (T k)ᴴ = t • Q) := by
    obtain ⟨c,hc,he⟩ := hMatch i k hn
    apply congrArg Classical.epsilon
    funext Q
    apply propext
    constructor
    · rintro ⟨hQ,t,ht,htQ⟩
      refine ⟨hQ,c⁻¹ * t,mul_ne_zero (inv_ne_zero hc) ht,?_⟩
      have h := congrArg (fun Y : CMatrix Qubit Qubit => c⁻¹ • Y) (he.symm.trans htQ)
      simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h
    · rintro ⟨hQ,t,ht,htQ⟩
      exact ⟨hQ,c*t,mul_ne_zero hc ht,by rw [he,htQ,smul_smul]⟩
  have hNorm (i : M) : star (z i) * z i = 1 := by
    have he := (hU i).1
    rw [hUeq i,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,(hA i).1,
      smul_smul] at he
    simpa using congrFun (congrFun he 0) 0
  let V' := V * Matrix.diagonal z
  have hV' : (V')ᴴ * V' = 1 := by
    have hD : (Matrix.diagonal z)ᴴ * Matrix.diagonal z = 1 := by
      ext i j
      by_cases e : i = j
      · subst j
        simpa [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] using hNorm i
      · simp [Matrix.diagonal_conjTranspose,e]
    calc _ = (Matrix.diagonal z)ᴴ * (Vᴴ * V) * Matrix.diagonal z := by
            simp only [V',Matrix.conjTranspose_mul,Matrix.mul_assoc]
         _ = 1 := by rw [hV.1,Matrix.mul_one,hD]
  let A' (k : M) : CMatrix Qubit Qubit :=
    (Classical.epsilon (fun Q : CMatrix Qubit Qubit =>
      (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ ∃ t : ℂ, t ≠ 0 ∧ (T k)ᴴ = t • Q))ᴴ
  have hA' (k : M) : (A' k)ᴴ * A' k = 1 ∧ A' k * (A' k)ᴴ = 1 := by
    have hTk : ((T k)ᴴ)ᴴ * (T k)ᴴ = 1 ∧ (T k)ᴴ * ((T k)ᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact ⟨(hT k).2,(hT k).1⟩
    have h := (Classical.epsilon_spec (show ∃ Q : CMatrix Qubit Qubit,
        (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ ∃ t : ℂ, t ≠ 0 ∧ (T k)ᴴ = t • Q from
      ⟨(T k)ᴴ,hTk,1,one_ne_zero,by simp⟩)).1
    rw [show A' k = _ from rfl,Matrix.conjTranspose_conjTranspose]
    exact ⟨h.2,h.1⟩
  have hg' : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V') * diagControlledA A := by
    ext ⟨a,k⟩ ⟨b,i⟩
    rw [congrFun (congrFun hgV (a,k)) (b,i),diagFactor_apply,diagFactor_apply,hUeq i]
    simp only [V',Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨V',A,A',⟨hV',mul_eq_one_comm.mp hV'⟩,hA,hA',hg',?_⟩
  ext ⟨a,i⟩ ⟨b,k⟩
  rw [Matrix.conjTranspose_apply,congrFun (congrFun hg' (b,k)) (a,i),diagFactor_apply,
    diagFactor_apply, Matrix.conjTranspose_apply,star_mul']
  by_cases h : V k i = 0
  · simp [V',Matrix.mul_diagonal,h]
  · rw [show A' k = (A i)ᴴ from (congrArg Matrix.conjTranspose (hPick i k h)).symm]
    rfl

/-- The factorization can be chosen with both input and output mediator
population projectors in the Strict-B2 shadow space. -/
theorem ctx_diagonal_siteA_factorization_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hd : ∀ O u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0)
    (hd' : ∀ O u v i j, i ≠ j → activeHeisenbergBlock gᴴ O u v i j = 0) :
    ∃ (V : CMatrix (Qubit × B) (Qubit × B)) (A : (Qubit × B) → CMatrix Qubit Qubit),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
      g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A ∧
      ∀ m, InStrictB2L H (Vᴴ * Matrix.single m m 1 * V) ∧
        InStrictB2L H (V * Matrix.single m m 1 * Vᴴ) := by
  obtain ⟨V,A,A',hV,hA,hA',hgV,hgV'⟩ :=
    coherent_adjoint_factorization g (localLiftA_unitary_of_mem ctx g hg) hd hd'
  refine ⟨V,A,hV,hA,hgV,fun m => ?_⟩
  have hCol (f : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hf : localLiftA f ∈ ctx.G)
      (U : CMatrix (Qubit × B) (Qubit × B)) (C : (Qubit × B) → CMatrix Qubit Qubit)
      (hC : ∀ i, (C i)ᴴ * C i = 1 ∧ C i * (C i)ᴴ = 1)
      (he : f = ((1 : CMatrix Qubit Qubit) ⊗ₖ U) * diagControlledA C) :
      InStrictB2L H (U * Matrix.single m m 1 * Uᴴ) := by
    have hf' : localLiftA fᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]
      exact ctx.hG_adj _ hf
    have hp : U * Matrix.single m m 1 * Uᴴ = compressedEffect ctx.ω.matrix (localLiftA fᴴ) m := by
      ext i j
      rw [compressedEffect_diagFactor_adj ctx f U C (fun k => (hC k).2) he]
      rw [Matrix.mul_apply,Finset.sum_eq_single m]
      · simp [Matrix.mul_single_apply_same,Matrix.conjTranspose_apply]
      · intro k _ hk
        have hk0 : (U * Matrix.single m m (1 : ℂ)) i k = 0 :=
          Matrix.mul_single_apply_of_ne (1 : ℂ) m m i k hk U
        rw [hk0,zero_mul]
      · simp
    rw [hp]
    obtain ⟨D,c,h⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKer _ hf' m
    exact ⟨fun i => (D i : ℂ),(c : ℂ),h⟩
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  exact ⟨by simpa only [Matrix.conjTranspose_conjTranspose] using hCol gᴴ hg' Vᴴ A' hA' hgV',
    hCol g hg V A hA hgV⟩

/-- Site B has the same population law on the original mediator labels. -/
theorem ctx_diagonal_siteB_factorization_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (hd : ∀ O u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0)
    (hd' : ∀ O u v i j, i ≠ j → activeHeisenbergBlock gᴴ O u v i j = 0) :
    ∃ (V : CMatrix (Qubit × B) (Qubit × B)) (A : (Qubit × B) → CMatrix Qubit Qubit),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
      g = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * diagControlledA A ∧
      ∀ m, InStrictB2L H (Vᴴ * Matrix.single m m 1 * V) ∧
        InStrictB2L H (V * Matrix.single m m 1 * Vᴴ) := by
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact ctx_diagonal_siteA_factorization_in_L ctx.swap H hH hDiag hNe
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)) g hg' hd hd'

/-- The existence of a mixing entry forces a unique phase edge. All
admitted letters on that site act by a product on the edge. -/
private lemma nonmonomial_preserves_unique_edge_A {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a1, i) (a2, j) = 0)
    (u v : Qubit × B) (huv : u ≠ v)
    (hColBound : ∀ g0, localLiftA g0 ∈ ctx.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (A0 : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, A0 i * (A0 i)ᴴ = 1) →
      g0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA A0 →
      ∀ k i j : Qubit × B, i ≠ j → V0 i k ≠ 0 → V0 j k ≠ 0 →
        (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg1_mem : localLiftA g1 ∈ ctx.G)
    (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
    (hV1_unit : V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1)
    (hA1_unit : ∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1)
    (hg1_eq : g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1)
    (k1 : Qubit × B) (hu1 : V1 u k1 ≠ 0) (hv1 : V1 v k1 ≠ 0) :
    (V1 u u ≠ 0 ∧ V1 u v ≠ 0 ∧ V1 v u ≠ 0 ∧ V1 v v ≠ 0 ∧
     (∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V1 i j = 0) ∧
     (∃ μ1 : ℂ, star μ1 * μ1 = 1 ∧ A1 v = μ1 • A1 u)) ∧
    (∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
      ∃ (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit),
        (Vgᴴ * Vg = 1 ∧ Vg * Vgᴴ = 1) ∧
        (∀ i, (Ag i)ᴴ * Ag i = 1 ∧ Ag i * (Ag i)ᴴ = 1) ∧
        g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag ∧
        (∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → Vg i j = 0) ∧
        (∃ μ : ℂ, star μ * μ = 1 ∧ Ag v = μ • Ag u) ∧
        (∀ k : Qubit × B, k ≠ u → k ≠ v → ∃! r : Qubit × B, Vg r k ≠ 0)) := by
  -- Helper: any `g0 ∈ G_A` has both columns AND rows with `≥ 2` nonzeros supported in `{u, v}`!
  have hRowBound : ∀ g0, localLiftA g0 ∈ ctx.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (A0 : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, (A0 i)ᴴ * A0 i = 1 ∧ A0 i * (A0 i)ᴴ = 1) →
      g0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA A0 →
      ∀ r i j : Qubit × B, i ≠ j → V0 r i ≠ 0 → V0 r j ≠ 0 →
        (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro g0 hg0 V0 A0 hA0 hg0_eq r i j hij hri hrj
    have hg0'_mem : localLiftA g0ᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg0
    have hg0'_unit := localLiftA_unitary_of_mem ctx g0ᴴ hg0'_mem
    obtain ⟨V0', A0', _, hA0'_unit, hg0'_eq⟩ :=
      diagonal_orbit_factorization g0ᴴ hg0'_unit (hDiagA g0ᴴ hg0'_mem)
    have hNZi : V0' i r ≠ 0 := by
      intro h0; exact hri ((diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq i r).2.mp h0)
    have hNZj : V0' j r ≠ 0 := by
      intro h0; exact hrj ((diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq j r).2.mp h0)
    exact hColBound g0ᴴ hg0'_mem V0' A0' (fun x => (hA0'_unit x).2) hg0'_eq r i j hij hNZi hNZj
  -- Helper: any `g0 ∈ G_A` with a non-monomial column on `{u, v}` maps `{u, v}` onto `{u, v}`
  -- with all 4 entries nonzero and has `A0 v = μ • A0 u`!
  have hNonMonoLock : ∀ g0, localLiftA g0 ∈ ctx.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (A0 : (Qubit × B) → CMatrix Qubit Qubit),
      (V0ᴴ * V0 = 1 ∧ V0 * V0ᴴ = 1) →
      (∀ i, (A0 i)ᴴ * A0 i = 1 ∧ A0 i * (A0 i)ᴴ = 1) →
      g0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA A0 →
      ∀ k : Qubit × B, V0 u k ≠ 0 → V0 v k ≠ 0 →
      V0 u u ≠ 0 ∧ V0 u v ≠ 0 ∧ V0 v u ≠ 0 ∧ V0 v v ≠ 0 ∧
      (∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V0 i j = 0) ∧
      (∃ μ : ℂ, star μ * μ = 1 ∧ A0 v = μ • A0 u) := by
    intro g0 hg0 V0 A0 hV0 hA0 hg0_eq k huk hvk
    -- Step A: Column `k` is supported in `{u, v}` (so `‖V0 u k‖^2 + ‖V0 v k‖^2 = 1`).
    have hColk_supp : ∀ w : Qubit × B, w ≠ u → w ≠ v → V0 w k = 0 := by
      intro w hwu hwv; by_contra hne
      rcases hColBound g0 hg0 V0 A0 (fun x => (hA0 x).2) hg0_eq k u w (Ne.symm hwu) huk hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact hwv h
      · exact huv h
    have hColk_norm : ‖V0 u k‖ ^ 2 + ‖V0 v k‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hV0.1 k) k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at h1
      have hSum2 : ∑ w : Qubit × B, (star (V0 w k) * V0 w k).re =
          (star (V0 u k) * V0 u k).re + (star (V0 v k) * V0 v k).re := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Qubit × B)))]
        · rw [Finset.sum_pair huv]
        · intro w _ hw
          have hwu : w ≠ u := fun h => hw (by simp [h])
          have hwv : w ≠ v := fun h => hw (by simp [h])
          rw [hColk_supp w hwu hwv]; simp
      rw [hSum2] at h1
      have hSq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hSq, hSq] at h1; exact h1
    -- Step B: Since row norms of `u` and `v` sum to `2 > 1`, there exists `k' ≠ k` meeting `{u, v}`!
    have hExOtherCol : ∃ k' : Qubit × B, k' ≠ k ∧ (V0 u k' ≠ 0 ∨ V0 v k' ≠ 0) := by
      by_contra hNone; push_neg at hNone
      have hRowNorm : ∀ r : Qubit × B, ∑ j : Qubit × B, ‖V0 r j‖ ^ 2 = 1 := by
        intro r
        have h1 := congrArg Complex.re (congrFun (congrFun hV0.2 r) r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
          Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hRu : ‖V0 u k‖ ^ 2 = 1 := by
        rw [← hRowNorm u, Finset.sum_eq_single k]
        · intro j _ hjk; rw [(hNone j hjk).1, norm_zero, zero_pow two_ne_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hRv : ‖V0 v k‖ ^ 2 = 1 := by
        rw [← hRowNorm v, Finset.sum_eq_single k]
        · intro j _ hjk; rw [(hNone j hjk).2, norm_zero, zero_pow two_ne_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
      linarith
    obtain ⟨k', hk'k, hk'nz⟩ := hExOtherCol
    -- Orthogonality of columns `k` and `k'` forces BOTH `V0 u k' ≠ 0` and `V0 v k' ≠ 0`!
    have hOrth : star (V0 u k) * V0 u k' + star (V0 v k) * V0 v k' = 0 := by
      have h1 := congrFun (congrFun hV0.1 k) k'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg (Ne.symm hk'k)] at h1
      rw [← h1]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Qubit × B)))]
      · rw [Finset.sum_pair huv]
      · intro w _ hw
        have hwu : w ≠ u := fun h => hw (by simp [h])
        have hwv : w ≠ v := fun h => hw (by simp [h])
        rw [hColk_supp w hwu hwv]; simp
    have huk' : V0 u k' ≠ 0 := by
      rcases hk'nz with h | h
      · exact h
      · intro h0; rw [h0, mul_zero, zero_add] at hOrth
        exact mul_ne_zero (star_ne_zero.mpr hvk) h hOrth
    have hvk' : V0 v k' ≠ 0 := by
      rcases hk'nz with h | h
      · intro h0; rw [h0, mul_zero, add_zero] at hOrth
        exact mul_ne_zero (star_ne_zero.mpr huk) h hOrth
      · exact h
    -- By `hRowBound` on row `u`, `{k, k'} = {u, v}`!
    have hKK' : (k = u ∧ k' = v) ∨ (k = v ∧ k' = u) :=
      hRowBound g0 hg0 V0 A0 hA0 hg0_eq u k k' (Ne.symm hk'k) huk huk'
    have hAll4 : V0 u u ≠ 0 ∧ V0 u v ≠ 0 ∧ V0 v u ≠ 0 ∧ V0 v v ≠ 0 := by
      rcases hKK' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huk, huk', hvk, hvk'⟩
      · exact ⟨huk', huk, hvk', hvk⟩
    have hPres : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V0 i j = 0 := by
      intro i j hCross
      by_contra hne
      by_cases hi : i = u ∨ i = v
      · have hj : j ≠ u ∧ j ≠ v := not_or.mp (hCross.mp hi)
        rcases hi with hiu | hiv
        · rw [hiu] at hne
          rcases hRowBound g0 hg0 V0 A0 hA0 hg0_eq u u j (Ne.symm hj.1) hAll4.1 hne with ⟨_, h⟩ | ⟨h, _⟩
          · exact hj.2 h
          · exact huv h
        · rw [hiv] at hne
          rcases hRowBound g0 hg0 V0 A0 hA0 hg0_eq v u j (Ne.symm hj.1) hAll4.2.2.1 hne with ⟨_, h⟩ | ⟨h, _⟩
          · exact hj.2 h
          · exact huv h
      · have hj : j = u ∨ j = v := by
          by_contra hnj; exact hi (hCross.mpr hnj)
        have hi' : i ≠ u ∧ i ≠ v := not_or.mp hi
        rcases hj with hju | hjv
        · rw [hju] at hne
          rcases hColBound g0 hg0 V0 A0 (fun x => (hA0 x).2) hg0_eq u u i (Ne.symm hi'.1) hAll4.1 hne with ⟨_, h⟩ | ⟨h, _⟩
          · exact hi'.2 h
          · exact huv h
        · rw [hjv] at hne
          rcases hColBound g0 hg0 V0 A0 (fun x => (hA0 x).2) hg0_eq v u i (Ne.symm hi'.1) hAll4.2.1 hne with ⟨_, h⟩ | ⟨h, _⟩
          · exact hi'.2 h
          · exact huv h
    -- Finally, `g0ᴴ = (1 ⊗ V0') * diagControlledA A0'` gives `A0 v ∝ (A0' u)ᴴ ∝ A0 u`!
    have hg0'_mem : localLiftA g0ᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg0
    have hg0'_unit := localLiftA_unitary_of_mem ctx g0ᴴ hg0'_mem
    obtain ⟨V0', A0', _, hA0'_unit, hg0'_eq⟩ :=
      diagonal_orbit_factorization g0ᴴ hg0'_unit (hDiagA g0ᴴ hg0'_mem)
    have hEuu := (diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq u u).1
    have hEvu := (diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq v u).1
    have hV'uu : V0' u u ≠ 0 := by
      intro h0; exact hAll4.1 ((diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq u u).2.mp h0)
    have hV'vu : V0' v u ≠ 0 := by
      intro h0; exact hAll4.2.1 ((diagFactor_conj_entries g0 V0 V0' A0 A0' hA0 hA0'_unit hg0_eq hg0'_eq v u).2.mp h0)
    let μ : ℂ := star (V0' v u * (V0' u u)⁻¹ * star (V0 u u) * (star (V0 u v))⁻¹)
    have hAv : A0 v = μ • A0 u := by
      ext a1 a2
      have h1 := hEuu a2 a1
      have h2 := hEvu a2 a1
      have hA1 : (A0 v)ᴴ a2 a1 = (V0' v u * (V0' u u)⁻¹ * star (V0 u u) * (star (V0 u v))⁻¹) * (A0 u)ᴴ a2 a1 := by
        have hV1 : star (V0 u v) ≠ 0 := star_ne_zero.mpr hAll4.2.1
        have hEq1 : A0' u a2 a1 = (V0' u u)⁻¹ * (star (V0 u u) * (A0 u)ᴴ a2 a1) := by
          rw [← h1, ← mul_assoc, inv_mul_cancel₀ hV'uu, one_mul]
        calc (A0 v)ᴴ a2 a1 = (star (V0 u v))⁻¹ * (star (V0 u v) * (A0 v)ᴴ a2 a1) := by
                rw [← mul_assoc, inv_mul_cancel₀ hV1, one_mul]
          _ = (star (V0 u v))⁻¹ * (V0' v u * A0' u a2 a1) := by rw [← h2]
          _ = (star (V0 u v))⁻¹ * (V0' v u * ((V0' u u)⁻¹ * (star (V0 u u) * (A0 u)ᴴ a2 a1))) := by rw [hEq1]
          _ = (V0' v u * (V0' u u)⁻¹ * star (V0 u u) * (star (V0 u v))⁻¹) * (A0 u)ᴴ a2 a1 := by ring
      have hStar := congrArg star hA1
      simpa [μ, Matrix.conjTranspose_apply, star_mul'] using hStar
    have hμ_unit : star μ * μ = 1 := by
      have h1 := congrFun (congrFun (hA0 v).1 0) 0
      rw [hAv] at h1
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, (hA0 u).1,
        Matrix.smul_apply, smul_eq_mul] at h1
      simpa [mul_comm] using h1
    exact ⟨hAll4.1, hAll4.2.1, hAll4.2.2.1, hAll4.2.2.2, hPres, ⟨μ, hμ_unit, hAv⟩⟩
  have hG1 := hNonMonoLock g1 hg1_mem V1 A1 hV1_unit hA1_unit hg1_eq k1 hu1 hv1
  refine ⟨hG1, ?_⟩
  intro g hg_mem
  have hg_unit := localLiftA_unitary_of_mem ctx g hg_mem
  obtain ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hAg, hg_eq⟩ :=
    diagonal_orbit_factorization g hg_unit (hDiagA g hg_mem)
  refine ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hAg, hg_eq, ?_⟩
  -- Outside `{u, v}`, every column of `Vg` has a unique nonzero entry (by `hColBound` + unitarity)!
  have hMonoOut : ∀ k : Qubit × B, k ≠ u → k ≠ v → ∃! r : Qubit × B, Vg r k ≠ 0 := by
    intro k hku hkv
    have hEx : ∃ r : Qubit × B, Vg r k ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hVgL k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have h0 : ∑ r : Qubit × B, star (Vg r k) * Vg r k = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
      rw [h0] at h1; exact zero_ne_one h1
    obtain ⟨r, hr⟩ := hEx
    refine ⟨r, hr, fun r' hr' => ?_⟩
    by_contra hne
    have hUV := hColBound g hg_mem Vg Ag (fun x => (hAg x).2) hg_eq k r r' (Ne.symm hne) hr hr'
    have hLock := hNonMonoLock g hg_mem Vg Ag ⟨hVgL, hVgR⟩ hAg hg_eq k
      (by rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      (by rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
    -- `hLock` says `Vg` preserves `{u, v}`, so `Vg u k = 0` for `k ∉ {u, v}` — contradiction!
    have hZero : Vg u k = 0 := hLock.2.2.2.2.1 u k (by simp [hku, hkv])
    rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr hZero
    · exact hr' hZero
  -- Now split: either `Vg` is non-monomial on `{u, v}` (immediately locked by `hNonMonoLock`!)
  -- or `Vg` is monomial everywhere (then `g * g1` locks preservation and `g1 * g` locks `Ag v ∝ Ag u`!).
  by_cases hNM : ∃ k : Qubit × B, Vg u k ≠ 0 ∧ Vg v k ≠ 0
  · obtain ⟨k, huk, hvk⟩ := hNM
    have hLock := hNonMonoLock g hg_mem Vg Ag ⟨hVgL, hVgR⟩ hAg hg_eq k huk hvk
    exact ⟨hLock.2.2.2.2.1, hLock.2.2.2.2.2, hMonoOut⟩
  · push_neg at hNM
    -- Every column of `Vg` has a unique nonzero entry (since any 2 nonzeros in a column must be `{u, v}`, ruled out by `hNM`!)
    have hMonoAll : ∀ k : Qubit × B, ∃! r : Qubit × B, Vg r k ≠ 0 := by
      intro k
      have hEx : ∃ r : Qubit × B, Vg r k ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hVgL k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ r : Qubit × B, star (Vg r k) * Vg r k = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
        rw [h0] at h1; exact zero_ne_one h1
      obtain ⟨r, hr⟩ := hEx
      refine ⟨r, hr, fun r' hr' => ?_⟩
      by_contra hne
      rcases hColBound g hg_mem Vg Ag (fun x => (hAg x).2) hg_eq k r r' (Ne.symm hne) hr hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr' (hNM k hr)
      · exact hr (hNM k hr')
    choose π hπ_nz hπ_uniq using hMonoAll
    have hπ_inj : Function.Injective π := by
      intro k1 k2 hEq
      by_contra hne
      have h1 := congrFun (congrFun hVgL k1) k2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
      rw [Finset.sum_eq_single (π k1)] at h1
      · rw [hEq] at h1
        exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπ_nz k1)) (hπ_nz k2) h1
      · intro r _ hr
        have h0 : Vg r k1 = 0 := by by_contra h; exact hr (hπ_uniq k1 r h)
        rw [h0]; simp
      · intro h; exact (h (Finset.mem_univ (π k1))).elim
    -- Consider `g * g1 ∈ G_A`: column `u` of `V_{g * g1}` has nonzero entries at `π u` and `π v`!
    have hgg1_mem : localLiftA (g * g1) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg_mem _ hg1_mem
    have hgg1_unit := localLiftA_unitary_of_mem ctx (g * g1) hgg1_mem
    obtain ⟨V2, A2, _, hA2, hgg1_eq⟩ :=
      diagonal_orbit_factorization (g * g1) hgg1_unit (hDiagA _ hgg1_mem)
    have hProdEntry : ∀ (x : Qubit × B) (a1 a2 : Qubit),
        (g * g1) (a1, π x) (a2, u) = Vg (π x) x * V1 x u * (Ag x * A1 u) a1 a2 := by
      intro x a1 a2
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hg_eq, hg1_eq, diagFactor_apply]
      have hSumM : ∀ r : Qubit, ∑ m : Qubit × B,
          (Vg (π x) m * Ag m a1 r) * (V1 m u * A1 u r a2) =
          (Vg (π x) x * Ag x a1 r) * (V1 x u * A1 u r a2) := by
        intro r
        rw [Finset.sum_eq_single x]
        · intro m _ hmx
          have h0 : Vg (π x) m = 0 := by
            by_contra hne
            exact hmx (hπ_inj (hπ_uniq m (π x) hne).symm)
          rw [h0, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ x)).elim
      simp_rw [hSumM]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hV2_nz : ∀ x : Qubit × B, V1 x u ≠ 0 → V2 (π x) u ≠ 0 := by
      intro x hV1x hV20
      have hUnit : (Ag x * A1 u)ᴴ * (Ag x * A1 u) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ag x)ᴴ,
          (hAg x).1, Matrix.one_mul, (hA1_unit u).1]
      have hEx : ∃ a1 a2 : Qubit, (Ag x * A1 u) a1 a2 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h0 : Ag x * A1 u = 0 := by ext a1 a2; exact hAll a1 a2
        rw [h0, Matrix.mul_zero] at hUnit
        exact zero_ne_one (congrFun (congrFun hUnit 0) 0)
      obtain ⟨a1, a2, ha⟩ := hEx
      have h1 := congrFun (congrFun hgg1_eq (a1, π x)) (a2, u)
      rw [hProdEntry x a1 a2, diagFactor_apply, hV20, zero_mul] at h1
      exact mul_ne_zero (mul_ne_zero (hπ_nz x) hV1x) ha h1
    have hπUV : (π u = u ∧ π v = v) ∨ (π u = v ∧ π v = u) :=
      hColBound (g * g1) hgg1_mem V2 A2 (fun x => (hA2 x).2) hgg1_eq u (π u) (π v)
        (fun h => huv (hπ_inj h)) (hV2_nz u hG1.1) (hV2_nz v hG1.2.2.1)
    have hPresVg : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → Vg i j = 0 := by
      intro i j hCross
      by_contra hne
      have hir : i = π j := hπ_uniq j i hne
      subst hir
      by_cases hj : j = u ∨ j = v
      · have hi : ¬ (π j = u ∨ π j = v) := fun h => hCross.mp h hj
        rcases hj with rfl | rfl <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
      · have hi : π j = u ∨ π j = v := hCross.mpr hj
        rcases hi with h | h <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hj (Or.inl (hπ_inj (h.trans h1.symm)))
        · exact hj (Or.inr (hπ_inj (h.trans h2.symm)))
        · exact hj (Or.inr (hπ_inj (h.trans h2.symm)))
        · exact hj (Or.inl (hπ_inj (h.trans h1.symm)))
    -- Now consider `g1 * g ∈ G_A`: it is non-monomial on `{u, v}`, locking `Ag v ∝ Ag u`!
    have hg1g_mem : localLiftA (g1 * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg1_mem _ hg_mem
    have hg1g_unit := localLiftA_unitary_of_mem ctx (g1 * g) hg1g_mem
    obtain ⟨V3, A3, ⟨hV3L, hV3R⟩, hA3, hg1g_eq⟩ :=
      diagonal_orbit_factorization (g1 * g) hg1g_unit (hDiagA _ hg1g_mem)
    have hProdEntry2 : ∀ (r x : Qubit × B) (a1 a2 : Qubit),
        (g1 * g) (a1, r) (a2, x) = V1 r (π x) * Vg (π x) x * (A1 (π x) * Ag x) a1 a2 := by
      intro r x a1 a2
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hg1_eq, hg_eq, diagFactor_apply]
      have hSumM : ∀ s : Qubit, ∑ m : Qubit × B,
          (V1 r m * A1 m a1 s) * (Vg m x * Ag x s a2) =
          (V1 r (π x) * A1 (π x) a1 s) * (Vg (π x) x * Ag x s a2) := by
        intro s
        rw [Finset.sum_eq_single (π x)]
        · intro m _ hm
          have h0 : Vg m x = 0 := by by_contra h; exact hm (hπ_uniq x m h)
          rw [h0, zero_mul, mul_zero]
        · intro h; exact (h (Finset.mem_univ (π x))).elim
      simp_rw [hSumM]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hV3_nz : ∀ (r x : Qubit × B), V1 r (π x) ≠ 0 → V3 r x ≠ 0 := by
      intro r x hV1r hV30
      have hUnit : (A1 (π x) * Ag x)ᴴ * (A1 (π x) * Ag x) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A1 (π x))ᴴ,
          (hA1_unit (π x)).1, Matrix.one_mul, (hAg x).1]
      have hEx : ∃ a1 a2 : Qubit, (A1 (π x) * Ag x) a1 a2 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h0 : A1 (π x) * Ag x = 0 := by ext a1 a2; exact hAll a1 a2
        rw [h0, Matrix.mul_zero] at hUnit
        exact zero_ne_one (congrFun (congrFun hUnit 0) 0)
      obtain ⟨a1, a2, ha⟩ := hEx
      have h1 := congrFun (congrFun hg1g_eq (a1, r)) (a2, x)
      rw [hProdEntry2 r x a1 a2, diagFactor_apply, hV30, zero_mul] at h1
      exact mul_ne_zero (mul_ne_zero hV1r (hπ_nz x)) ha h1
    have hV1_uπu : V1 u (π u) ≠ 0 := by rcases hπUV with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hG1.1; exact hG1.2.1
    have hV1_vπu : V1 v (π u) ≠ 0 := by rcases hπUV with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hG1.2.2.1; exact hG1.2.2.2.1
    have hV1_uπv : V1 u (π v) ≠ 0 := by rcases hπUV with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hG1.2.1; exact hG1.1
    have hLock3 := hNonMonoLock (g1 * g) hg1g_mem V3 A3 ⟨hV3L, hV3R⟩ hA3 hg1g_eq u
      (hV3_nz u u hV1_uπu) (hV3_nz v u hV1_vπu)
    obtain ⟨μ3, _, hA3v⟩ := hLock3.2.2.2.2.2
    obtain ⟨μ1, hμ1_unit, hA1v⟩ := hG1.2.2.2.2.2
    -- From `V3 u u • A3 u = (V1 u (π u) * Vg (π u) u) • (A1 (π u) * Ag u)` and similarly for `v`,
    -- both `A1 (π u) * Ag u` and `A1 (π v) * Ag v` are scalar multiples of `A3 u`, and `A1 (π u) ∝ A1 (π v)`!
    have hEq_u : V3 u u • A3 u = (V1 u (π u) * Vg (π u) u) • (A1 (π u) * Ag u) := by
      ext a1 a2
      have h1 := congrFun (congrFun hg1g_eq (a1, u)) (a2, u)
      rw [hProdEntry2 u u a1 a2, diagFactor_apply] at h1
      simpa using h1.symm
    have hEq_v : V3 u v • A3 v = (V1 u (π v) * Vg (π v) v) • (A1 (π v) * Ag v) := by
      ext a1 a2
      have h1 := congrFun (congrFun hg1g_eq (a1, u)) (a2, v)
      rw [hProdEntry2 u v a1 a2, diagFactor_apply] at h1
      simpa using h1.symm
    have hA1π : ∃ ν : ℂ, ν ≠ 0 ∧ A1 (π v) = ν • A1 (π u) := by
      rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; refine ⟨μ1, ?_, hA1v⟩
        intro h0; rw [h0, mul_zero] at hμ1_unit; exact zero_ne_one hμ1_unit
      · rw [h1, h2]
        have hμ1_ne : μ1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hμ1_unit; exact zero_ne_one hμ1_unit
        refine ⟨μ1⁻¹, inv_ne_zero hμ1_ne, ?_⟩
        rw [hA1v, smul_smul, inv_mul_cancel₀ hμ1_ne, one_smul]
    obtain ⟨ν, hν_ne, hA1π_eq⟩ := hA1π
    have hScale_v : (V1 u (π v) * Vg (π v) v * ν) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hV1_uπv (hπ_nz v)) hν_ne
    have hV3uu_ne : V3 u u ≠ 0 := hLock3.1
    let μg : ℂ := (V1 u (π v) * Vg (π v) v * ν)⁻¹ * (V3 u v * μ3 * (V3 u u)⁻¹ * (V1 u (π u) * Vg (π u) u))
    have hAgv : Ag v = μg • Ag u := by
      have hLeft : (V1 u (π v) * Vg (π v) v * ν) • (A1 (π u) * Ag v) =
          (V3 u v * μ3 * (V3 u u)⁻¹ * (V1 u (π u) * Vg (π u) u)) • (A1 (π u) * Ag u) := by
        calc (V1 u (π v) * Vg (π v) v * ν) • (A1 (π u) * Ag v)
            = (V1 u (π v) * Vg (π v) v) • ((ν • A1 (π u)) * Ag v) := by
                rw [Matrix.smul_mul, smul_smul]
          _ = V3 u v • A3 v := by rw [← hA1π_eq, ← hEq_v]
          _ = (V3 u v * μ3 * (V3 u u)⁻¹) • (V3 u u • A3 u) := by
                rw [hA3v, smul_smul, smul_smul]
                congr 1; field_simp [hV3uu_ne]
          _ = (V3 u v * μ3 * (V3 u u)⁻¹ * (V1 u (π u) * Vg (π u) u)) • (A1 (π u) * Ag u) := by
                rw [hEq_u, smul_smul]
      have hMulA : A1 (π u) * Ag v = μg • (A1 (π u) * Ag u) := by
        have h1 := congrArg (fun M => (V1 u (π v) * Vg (π v) v * ν)⁻¹ • M) hLeft
        simpa only [smul_smul, inv_mul_cancel₀ hScale_v, one_smul, μg] using h1
      calc Ag v = ((A1 (π u))ᴴ * A1 (π u)) * Ag v := by rw [(hA1_unit (π u)).1, Matrix.one_mul]
        _ = (A1 (π u))ᴴ * (A1 (π u) * Ag v) := by rw [Matrix.mul_assoc]
        _ = (A1 (π u))ᴴ * (μg • (A1 (π u) * Ag u)) := by rw [hMulA]
        _ = μg • (((A1 (π u))ᴴ * A1 (π u)) * Ag u) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = μg • Ag u := by rw [(hA1_unit (π u)).1, Matrix.one_mul]
    have hμg_unit : star μg * μg = 1 := by
      have h1 := congrFun (congrFun (hAg v).1 0) 0
      rw [hAgv] at h1
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, (hAg u).1,
        Matrix.smul_apply, smul_eq_mul] at h1
      simpa [mul_comm] using h1
    exact ⟨hPresVg, ⟨μg, hμg_unit, hAgv⟩, hMonoOut⟩


/-- Clock powers act before any admitted word and preserve its matter
annihilation on a kernel probe supported in one physical order rectangle. -/
theorem ctx_clock_right_supported_annihilation {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hW : W ∈ ctx.G) (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (a b : Qubit)
    (hs : ∀ i j, X i j ≠ 0 → i.1 = a ∧ j.1 = b) (n : ℕ) :
    nativeMatterReadout W (clockedMatter ctx a b n) X = 0 := by
  have h := (ctx.hAnn _ (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) X hX).1
  change nativeMatterReadout (W * sharedTemporalOp ctx.LA ctx.LB ^ n) ctx.ω.matrix X = 0 at h
  rw [temporal_right_supported_readout ctx n W ctx.ω.matrix X a b hs] at h
  exact h

/-- The Heisenberg trace test for an arbitrary admitted word preceded by
a clock power, at the physical order rectangle of the input probe. -/
theorem ctx_clock_right_supported_trace_annihilation
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) (hs : ∀ i j, X i j ≠ 0 → i.1 = a ∧ j.1 = b)
    (O : CMatrix Path Path) (n : ℕ) :
    ((Wᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W) *
      (clockedMatter ctx a b n ⊗ₖ X)).trace = 0 := by
  let Z := clockedMatter ctx a b n ⊗ₖ X
  have h : partialTraceRight (W * Z * Wᴴ) = 0 :=
    ctx_clock_right_supported_annihilation ctx W hW X hX a b hs n
  change (Wᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W * Z).trace = 0
  calc
    _ = (Wᴴ * ((O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W * Z)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (((O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W * Z) * Wᴴ).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * (W * Z * Wᴴ)).trace := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [trace_partialTrace_pairing,h,Matrix.mul_zero,Matrix.trace_zero]

/-- Contraction along the active Site-B indices, retaining both Site-A indices. -/
def clockSlicePairing (ω : CMatrix Path Path) (O : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  fun a b => (siteBSlice ω a b * O).trace

private theorem clockSlicePairing_apply (ω : CMatrix Path Path) (O : CMatrix Qubit Qubit)
    (a b : Qubit) :
    clockSlicePairing ω O a b =
      ∑ u : Qubit, ∑ v : Qubit, ω (a,u) (b,v) * O v u := rfl

private theorem siteBSlice_spectator (P Q : CMatrix Qubit Qubit) (ω : CMatrix Path Path)
    (r s : Qubit) :
      siteBSlice ((P ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (Q ⊗ₖ (1 : CMatrix Qubit Qubit))) r s =
        ∑ i : Qubit, ∑ j : Qubit, (P r i * Q j s) • siteBSlice ω i j := by
  ext u v
  simp only [siteBSlice,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul, Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem clockSlicePairing_spectator (P Q : CMatrix Qubit Qubit) (ω : CMatrix Path Path)
    (C : CMatrix Qubit Qubit) :
    clockSlicePairing ((P ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (Q ⊗ₖ (1 : CMatrix Qubit Qubit))) C =
      P * clockSlicePairing ω C * Q := by
  ext r s
  change (siteBSlice _ r s * C).trace = _
  rw [siteBSlice_spectator]
  simp only [Matrix.sum_mul,Matrix.trace_sum,Matrix.smul_mul,Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.mul_apply,Finset.sum_mul,clockSlicePairing]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem siteBSlice_active (P Q : CMatrix Qubit Qubit) (ω : CMatrix Path Path)
    (i j : Qubit) :
    siteBSlice (((1 : CMatrix Qubit Qubit) ⊗ₖ P) * ω * (1 ⊗ₖ Q)) i j =
      P * siteBSlice ω i j * Q := by
  ext u v
  simp only [siteBSlice, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  simp

/-- Full clocked Site-B slices give a faithful trace pairing. The
invertible Site-A clock factors only change the retained slice coordinates. -/
theorem clockSlicePairing_injective_at_zero {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (a b : Qubit) (hFull : matterClockSliceSubspace ctx a b = ⊤)
    (C : CMatrix Qubit Qubit) (hClock : ∀ n, clockSlicePairing (clockedMatter ctx a b n) C = 0) :
    C = 0 := by
  let L : CMatrix Qubit Qubit →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (n := Qubit) (R := ℂ) ℂ).comp
    (LinearMap.mulRight ℂ C)
  have hSpan : matterClockSliceSubspace ctx a b ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i,j⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ctx.LB a ^ n * siteBSlice ctx.ω.matrix i j * (ctx.LB b ^ n)ᴴ * C).trace = 0
    have h := hClock n
    rw [clockedMatter, two_qubit_kronecker_pow, two_qubit_kronecker_pow,
      Matrix.conjTranspose_kronecker, siteB_slice_temporal_action, clockSlicePairing_spectator] at h
    have hA := local_power_adjoint_mul _ (ctx.hLA_unit a).1 n
    have hB := local_power_adjoint_mul _ (ctx.hLA_unit b).1 n
    let Z := ((1 : CMatrix Qubit Qubit) ⊗ₖ (ctx.LB a ^ n)) * ctx.ω.matrix *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (ctx.LB b ^ n)ᴴ)
    have h0 : clockSlicePairing Z C = 0 := by
      calc clockSlicePairing Z C =
          (ctx.LA a ^ n)ᴴ * (ctx.LA a ^ n * clockSlicePairing Z C * (ctx.LA b ^ n)ᴴ) *
            ctx.LA b ^ n := by
            symm
            calc _ = ((ctx.LA a ^ n)ᴴ * ctx.LA a ^ n) * clockSlicePairing Z C *
                      ((ctx.LA b ^ n)ᴴ * ctx.LA b ^ n) := by simp only [Matrix.mul_assoc]
                 _ = _ := by rw [hA, Matrix.one_mul, hB, Matrix.mul_one]
        _ = 0 := by rw [show ctx.LA a ^ n * clockSlicePairing Z C * (ctx.LA b ^ n)ᴴ = 0
                            from h, Matrix.mul_zero, Matrix.zero_mul]
    have hz := siteBSlice_active (ctx.LB a ^ n) (ctx.LB b ^ n)ᴴ ctx.ω.matrix i j
    change siteBSlice Z i j = _ at hz
    have he := congrFun (congrFun h0 i) j
    simpa only [clockSlicePairing,hz,Matrix.zero_apply] using he
  ext i j
  have h := LinearMap.mem_ker.mp (hSpan (show Matrix.single j i (1 : ℂ) ∈
    matterClockSliceSubspace ctx a b by rw [hFull]; trivial))
  change (Matrix.single j i (1 : ℂ) * C).trace = 0 at h
  simpa [Matrix.trace_single_mul] using h


private theorem matterBlock_adjoint {M : Type*}
    (W : CMatrix (Whole M) (Whole M)) (i j : M) :
    matterBlock Wᴴ i j = (matterBlock W j i)ᴴ := rfl

private theorem matterBlock_single_conjugation {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (ω : CMatrix Path Path) (i j k : M) :
    matterBlock (W * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) k k =
      matterBlock W k i * ω * (matterBlock W k j)ᴴ := by
  rw [matterBlock_mul,Finset.sum_eq_single j]
  · rw [matterBlock_mul,Finset.sum_eq_single i,matterBlock_kronecker,Matrix.single_apply_same,
        one_smul,matterBlock_adjoint]
    · intro r _ hr
      rw [matterBlock_kronecker,Matrix.single_apply_of_ne _ _ _ _ _
        (fun e => hr e.1.symm),zero_smul,Matrix.mul_zero]
    · simp
  · intro r _ hr
    rw [matterBlock_mul,Finset.sum_eq_zero,Matrix.zero_mul]
    intro t _
    rw [matterBlock_kronecker,Matrix.single_apply_of_ne _ _ _ _ _
      (fun e => hr e.2.symm),zero_smul,Matrix.mul_zero]
  · simp

private theorem nativeMatterReadout_single {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (ω : CMatrix Path Path) (i j : M) :
    nativeMatterReadout W ω (Matrix.single i j 1) =
      ∑ k, matterBlock W k i * ω * (matterBlock W k j)ᴴ := by
  ext p q
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ =>
    congrFun (congrFun (matterBlock_single_conjugation W ω i j k) p) q

private theorem trace_kron_sandwich (ω : CMatrix Path Path)
    (A P Q OA OB : CMatrix Qubit Qubit) :
    ((OA ⊗ₖ OB) * ((A ⊗ₖ P) * ω * (A ⊗ₖ Q)ᴴ)).trace =
      (ω * ((Aᴴ * OA * A) ⊗ₖ (Qᴴ * OB * P))).trace := by
  calc
    _ = (((OA ⊗ₖ OB) * (A ⊗ₖ P) * ω) * (A ⊗ₖ Q)ᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((A ⊗ₖ Q)ᴴ * ((OA ⊗ₖ OB) * (A ⊗ₖ P) * ω)).trace := Matrix.trace_mul_comm _ _
    _ = ((A ⊗ₖ Q)ᴴ * (OA ⊗ₖ OB) * (A ⊗ₖ P) * ω).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_comm _ ω,Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

private theorem trace_smul_kron_sandwich (ω : CMatrix Path Path)
    (A P Q OA OB : CMatrix Qubit Qubit) (x y : ℂ) :
    ((OA ⊗ₖ OB) * ((x • (A ⊗ₖ P)) * ω * (y • (A ⊗ₖ Q))ᴴ)).trace =
      (star y * x) * (ω * ((Aᴴ * OA * A) ⊗ₖ (Qᴴ * OB * P))).trace := by
  simp only [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [← mul_assoc,trace_kron_sandwich]

private theorem trace_single_kron_eq_slice (ω : CMatrix Path Path)
    (a b : Qubit) (C : CMatrix Qubit Qubit) :
    (ω * (Matrix.single a b 1 ⊗ₖ C)).trace = clockSlicePairing ω C b a := by
  rw [trace_kronecker_pairing]
  have he : (show CMatrix Qubit Qubit from fun i j =>
      ∑ r : Qubit, ∑ q : Qubit, Matrix.single a b (1 : ℂ) q r * ω (r,i) (q,j)) =
      siteBSlice ω b a := by
    ext i j
    rw [Finset.sum_eq_single b]
    · simp [Matrix.single_apply,siteBSlice]
    · intro r _ hr
      exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hr]
    · simp
  rw [he]
  rfl

private lemma b_preserves_unique_edge {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (hᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h) (b1, i) (b2, j) = 0)
    (u v : Qubit × B) (huv : u ≠ v)
    (hOnlyEdge : ∀ i j : Qubit × B, i ≠ j → (H i j ≠ 0 ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u)))
    (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg1_mem : localLiftA g1 ∈ ctx.G)
    (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : CMatrix Qubit Qubit)
    (hV1_unit : V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1)
    (hA1_unit : A1ᴴ * A1 = 1 ∧ A1 * A1ᴴ = 1)
    (hV1_all4 : V1 u u ≠ 0 ∧ V1 u v ≠ 0 ∧ V1 v u ≠ 0 ∧ V1 v v ≠ 0)
    (hV1_pres : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V1 i j = 0)
    (hg1_column : ∀ (a1 a2 : Qubit) (i j : Qubit × B), (j = u ∨ j = v) →
      g1 (a1, i) (a2, j) = V1 i j * A1 a1 a2)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh_mem : localLiftB h ∈ ctx.G) :
    ∃ (Vh : CMatrix (Qubit × B) (Qubit × B)) (Bh : (Qubit × B) → CMatrix Qubit Qubit),
      (Vhᴴ * Vh = 1 ∧ Vh * Vhᴴ = 1) ∧
      (∀ i, (Bh i)ᴴ * Bh i = 1 ∧ Bh i * (Bh i)ᴴ = 1) ∧
      h = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vh) * diagControlledA Bh ∧
      (∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → Vh i j = 0) ∧
      (∀ k : Qubit × B, k ≠ u → k ≠ v → ∃! r : Qubit × B, Vh r k ≠ 0) := by
  have hh_unit := localLiftB_unitary_of_mem ctx h hh_mem
  obtain ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq⟩ :=
    diagonal_orbit_factorization h hh_unit (hDiagB h hh_mem)
  -- Symmetric column bound on site `B` via `ctx.swap`:
  have hKer' : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
  have hColBoundB : ∀ h0, localLiftA h0 ∈ ctx.swap.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (B0 : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, B0 i * (B0 i)ᴴ = 1) →
      h0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA B0 →
      ∀ k i j : Qubit × B, i ≠ j → V0 i k ≠ 0 → V0 j k ≠ 0 →
        (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro h0 hh0 V0 B0 hB0 hh0_eq k i j hij hVi hVj
    have hh0Adj : localLiftA h0ᴴ ∈ ctx.swap.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.swap.hG_adj _ hh0
    obtain ⟨Dk, ck, hEq⟩ := compressedEffect_in_L_real ctx.swap H hH_herm hH_diag hH_ne hKer'
      (localLiftA h0ᴴ) hh0Adj k
    have hEntry : V0 i k * star (V0 j k) = (ck : ℂ) * H i j := by
      rw [← compressedEffect_diagFactor_adj ctx.swap h0 V0 B0 hB0 hh0_eq k i j, hEq]
      simp [hij]
    have hHne : H i j ≠ 0 := by
      have hprod : V0 i k * star (V0 j k) ≠ 0 := mul_ne_zero hVi (star_ne_zero.mpr hVj)
      rw [hEntry] at hprod; exact right_ne_zero_of_mul hprod
    exact (hOnlyEdge i j hij).mp hHne
  have hDiagA_swap : ∀ h0, localLiftA h0 ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (h0ᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h0) (b1, i) (b2, j) = 0 := by
    intro h0 hh0; apply hDiagB h0
    change swapWholeMatrix (localLiftA h0) ∈ ctx.G at hh0
    rwa [swapWholeMatrix_localLiftA] at hh0
  by_cases hNM : ∃ k : Qubit × B, Vh u k ≠ 0 ∧ Vh v k ≠ 0
  · obtain ⟨k, huk, hvk⟩ := hNM
    have hh_swap : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]; exact hh_mem
    have hLock := nonmonomial_preserves_unique_edge_A ctx.swap hDiagA_swap u v huv hColBoundB
      h hh_swap Vh Bh ⟨hVhL, hVhR⟩ hBh hh_eq k huk hvk
    obtain ⟨Vh', Bh', hVh'_u, hBh', hh'_eq, hPres', _, hMono'⟩ := hLock.2 h hh_swap
    exact ⟨Vh', Bh', hVh'_u, hBh', hh'_eq, hPres', hMono'⟩
  · push_neg at hNM
    have hh_swap : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]; exact hh_mem
    have hMonoAll : ∀ k : Qubit × B, ∃! r : Qubit × B, Vh r k ≠ 0 := by
      intro k
      have hEx : ∃ r : Qubit × B, Vh r k ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hVhL k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ r : Qubit × B, star (Vh r k) * Vh r k = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
        rw [h0] at h1; exact zero_ne_one h1
      obtain ⟨r, hr⟩ := hEx
      refine ⟨r, hr, fun r' hr' => ?_⟩
      by_contra hne
      rcases hColBoundB h hh_swap Vh Bh (fun x => (hBh x).2) hh_eq k r r' (Ne.symm hne) hr hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr' (hNM k hr)
      · exact hr (hNM k hr')
    choose π hπ_nz hπ_uniq using hMonoAll
    have hπ_inj : Function.Injective π := by
      intro k1 k2 hEq
      by_contra hne
      have h1 := congrFun (congrFun hVhL k1) k2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
      rw [Finset.sum_eq_single (π k1)] at h1
      · rw [hEq] at h1
        exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπ_nz k1)) (hπ_nz k2) h1
      · intro r _ hr
        have h0 : Vh r k1 = 0 := by by_contra h0'; exact hr (hπ_uniq k1 r h0')
        rw [h0]; simp
      · intro h0; exact (h0 (Finset.mem_univ (π k1))).elim
    have hη_unit : ∀ k : Qubit × B, star (Vh (π k) k) * Vh (π k) k = 1 := by
      intro k
      have h1 := congrFun (congrFun hVhL k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single (π k)] at h1
      · exact h1
      · intro r _ hr
        have h0 : Vh r k = 0 := by by_contra h0'; exact hr (hπ_uniq k r h0')
        rw [h0]; simp
      · intro h0; exact (h0 (Finset.mem_univ (π k))).elim
    -- Prove `{π u, π v} = {u, v}` by contradiction using `W = h g1 hᴴ` and `g1 hᴴ`!
    have hπUV : (π u = u ∧ π v = v) ∨ (π u = v ∧ π v = u) := by
      by_contra hNotUV
      have hπuv_ne : π u ≠ π v := fun h0 => huv (hπ_inj h0)
      have hH_zero : H (π u) (π v) = 0 := by
        by_contra hne; exact hNotUV ((hOnlyEdge (π u) (π v) hπuv_ne).mp hne)
      -- `X := Matrix.single (π v) (π u) 1` lies in `InQuantumShadowKernel`!
      let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single (π v) (π u) (1 : ℂ)
      have hX_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        rw [hKer]
        refine ⟨fun i => ?_, ?_⟩
        · simp [X, Matrix.single_apply]
          intro h1 h2; exact hπuv_ne (h2.trans h1.symm)
        · simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single (π u)]
          · rw [Finset.sum_eq_single (π v)]
            · simp [hH_zero]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h0; exact (h0 (Finset.mem_univ (π v))).elim
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Ne.symm hi]
          · intro h0; exact (h0 (Finset.mem_univ (π u))).elim
      let σ : Equiv.Perm (Qubit × B) :=
        Equiv.ofBijective π ⟨hπ_inj,Finite.surjective_of_injective hπ_inj⟩
      let η (x : Qubit × B) := Vh (π x) x
      let G := localLiftA g1
      let F := localLiftB h
      let W1 := G * Fᴴ
      let W := F * W1
      let V := V1
      have hη (x : Qubit × B) : η x * star (η x) = 1 := by
        rw [mul_comm]; exact hη_unit x
      have hF (k x : Qubit × B) :
          matterBlock F (π k) x =
            if k = x then η x • ((1 : CMatrix Qubit Qubit) ⊗ₖ Bh x) else 0 := by
        by_cases e : k = x
        · subst x
          rw [if_pos rfl]
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [matterBlock,Matrix.submatrix_apply,F,
            HeadlineShadowGQFTExclusion.localLiftB_apply,hh_eq,diagFactor_apply,
            Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,η]
          ring
        · have hz : Vh (π k) x = 0 := by
            by_contra hn
            exact e (hπ_inj (hπ_uniq x (π k) hn))
          rw [if_neg e]
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [matterBlock,Matrix.submatrix_apply,F,
            HeadlineShadowGQFTExclusion.localLiftB_apply,hh_eq,diagFactor_apply,
            hz,zero_mul,mul_zero,Matrix.zero_apply]
      have hG (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock G k x = V k x • (A1 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
        ext ⟨a,b⟩ ⟨c,d⟩
        simp only [matterBlock,Matrix.submatrix_apply,G,localLiftA_entry,hg1_column a c k x hx,
          Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,Matrix.one_apply,V]
        split <;> simp
      have hW1 (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock W1 k (π x) = (V k x * star (η x)) • (A1 ⊗ₖ (Bh x)ᴴ) := by
        rw [matterBlock_mul,Finset.sum_eq_single x]
        · rw [matterBlock_adjoint,hF,if_pos rfl,hG k x hx,Matrix.conjTranspose_smul,
            Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
            smul_smul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
        · intro r _ hr
          rw [matterBlock_adjoint,hF,if_neg hr.symm,Matrix.conjTranspose_zero,Matrix.mul_zero]
        · simp
      have hW (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock W (π k) (π x) =
            (η k * (V k x * star (η x))) • (A1 ⊗ₖ (Bh k * (Bh x)ᴴ)) := by
        rw [matterBlock_mul,Finset.sum_eq_single k]
        · rw [hF,if_pos rfl,hW1 k x hx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
            ← Matrix.mul_kronecker_mul,Matrix.one_mul]
        · intro r _ hr; rw [hF,if_neg hr.symm,Matrix.zero_mul]
        · simp
      have hW1_mem : W1 ∈ ctx.G := ctx.hG_mul _ hg1_mem _ (ctx.hG_adj _ hh_mem)
      have hW_mem : W ∈ ctx.G := ctx.hG_mul _ hh_mem _ hW1_mem
      have hOnlyCut : ∀ i j, X i j ≠ 0 → i.1 = (π v).1 ∧ j.1 = (π u).1 := by
        intro i j hne
        by_cases e : π v = i ∧ π u = j
        · exact ⟨congrArg Prod.fst e.1.symm,congrArg Prod.fst e.2.symm⟩
        · exact (hne (Matrix.single_apply_of_ne (π v) (π u) 1 i j e)).elim
      have hTwo (ω : CMatrix Path Path) :
          nativeMatterReadout W ω X =
            matterBlock W (π u) (π v) * ω * (matterBlock W (π u) (π u))ᴴ +
            matterBlock W (π v) (π v) * ω * (matterBlock W (π v) (π u))ᴴ := by
        rw [show X = Matrix.single (π v) (π u) 1 from rfl,nativeMatterReadout_single,
          ← Equiv.sum_comp σ]
        change (∑ k, matterBlock W (π k) (π v) * ω * (matterBlock W (π k) (π u))ᴴ) = _
        rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Qubit × B)))]
        · rw [Finset.sum_pair huv]
        · intro k _ hk
          have hk' : ¬ (k = u ∨ k = v) := by simpa using hk
          have hz : V k v = 0 := hV1_pres k v (by simp [hk'])
          rw [hW k v (Or.inr rfl),hz,zero_mul,mul_zero,zero_smul,Matrix.zero_mul,Matrix.zero_mul]
      have hOrth : V v v * star (V v u) = -(V u v * star (V u u)) := by
        have he := congrFun (congrFun hV1_unit.1 u) v
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_neg huv] at he
        rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Qubit × B)))] at he
        · rw [Finset.sum_pair huv] at he; linear_combination he
        · intro k _ hk
          have hk' : ¬ (k = u ∨ k = v) := by simpa using hk
          rw [hV1_pres k u (by simp [hk']),star_zero,zero_mul]
      let z := V u v * star (V u u) * η u * star (η v)
      have hz : z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hV1_all4.2.1 (star_ne_zero.mpr hV1_all4.1))
          (hπ_nz u)) (star_ne_zero.mpr (hπ_nz v))
      have hScal (k : Qubit × B) :
          star (η k * (V k u * star (η u))) * (η k * (V k v * star (η v))) =
            V k v * star (V k u) * η u * star (η v) := by
        simp only [star_mul',star_star]
        calc _ = (V k v * star (V k u) * η u * star (η v)) * (η k * star (η k)) := by ring
             _ = _ := by rw [hη,mul_one]
      have hTrace (ω : CMatrix Path Path) (OA OB : CMatrix Qubit Qubit) :
          ((OA ⊗ₖ OB) * nativeMatterReadout W ω X).trace =
            z * (ω * ((A1ᴴ * OA * A1) ⊗ₖ (OB * (Bh u * (Bh v)ᴴ) -
              (Bh u * (Bh v)ᴴ) * OB))).trace := by
        rw [hTwo,Matrix.mul_add,Matrix.trace_add,hW u v (Or.inr rfl), hW u u (Or.inl rfl),
          hW v v (Or.inr rfl),hW v u (Or.inl rfl)]
        rw [trace_smul_kron_sandwich,trace_smul_kron_sandwich,hScal u,hScal v,hOrth]
        let K := A1ᴴ * OA * A1
        let R := Bh u * (Bh v)ᴴ
        have hsplit : K ⊗ₖ (OB * R - R * OB) = (K ⊗ₖ (OB * R)) - (K ⊗ₖ (R * OB)) := by
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]
        change _ = z * (ω * (K ⊗ₖ (OB * R - R * OB))).trace
        rw [hsplit,Matrix.mul_sub,Matrix.trace_sub]
        simp only [(hBh u).2,(hBh v).2,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
          Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,z,K,R]
        ring
      have hCommB : ∀ OB : CMatrix Qubit Qubit, OB * (Bh u * (Bh v)ᴴ) = (Bh u * (Bh v)ᴴ) * OB := by
        intro OB
        let C := OB * (Bh u * (Bh v)ᴴ) - (Bh u * (Bh v)ᴴ) * OB
        apply sub_eq_zero.mp
        apply clockSlicePairing_injective_at_zero ctx (π v).1 (π u).1 (hFull _ _) C
        intro n
        let ω := clockedMatter ctx (π v).1 (π u).1 n
        have hAnn : nativeMatterReadout W ω X = 0 :=
          ctx_clock_right_supported_annihilation ctx W hW_mem X hX_ker _ _ hOnlyCut n
        ext a b
        let E := Matrix.single b a (1 : ℂ)
        let OA := A1 * E * A1ᴴ
        have hOA : A1ᴴ * OA * A1 = E := by
          calc _ = (A1ᴴ * A1) * E * (A1ᴴ * A1) := by simp only [OA,Matrix.mul_assoc]
               _ = _ := by rw [hA1_unit.1,Matrix.one_mul,Matrix.mul_one]
        have he := hTrace ω OA OB
        rw [hAnn,Matrix.mul_zero,Matrix.trace_zero,hOA,trace_single_kron_eq_slice] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hz
      -- Hence `Bh u * (Bh v)ᴴ = μ • 1` with `μ ≠ 0`!
      have hBuv_scal : ∃ μ : ℂ, μ ≠ 0 ∧ Bh u * (Bh v)ᴴ = μ • 1 := by
        let M := Bh u * (Bh v)ᴴ
        have h01 : M 0 1 = 0 := by
          have h1 := congrFun (congrFun (hCommB (Matrix.single 0 0 1)) 0) 1
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h1
        have h10 : M 1 0 = 0 := by
          have h1 := congrFun (congrFun (hCommB (Matrix.single 1 1 1)) 1) 0
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h1
        have h00_11 : M 0 0 = M 1 1 := by
          have h1 := congrFun (congrFun (hCommB (Matrix.single 0 1 1)) 0) 1
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h1.symm
        let μ : ℂ := M 0 0
        have hM_eq : M = μ • 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [μ, h01, h10, h00_11]
        have hM_unit : Mᴴ * M = 1 := by
          calc Mᴴ * M = Bh v * ((Bh u)ᴴ * Bh u) * (Bh v)ᴴ := by
                  simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            _ = 1 := by rw [(hBh u).1, Matrix.mul_one, (hBh v).2]
        have hμ_ne : μ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hM_eq; rw [hM_eq, Matrix.mul_zero] at hM_unit
          exact zero_ne_one (congrFun (congrFun hM_unit 0) 0)
        exact ⟨μ, hμ_ne, hM_eq⟩
      obtain ⟨μ, hμ_ne, hBuv_eq⟩ := hBuv_scal
      -- Contradiction from `compressedEffect ctx.ω.matrix W1 u (π u) (π v) ≠ 0` vs `H (π u) (π v) = 0`!
      have hPop0 := (ctx.hAnn W1 hW1_mem X hX_ker).2 u
      rw [compressedEffect_trace_eq_diag_sum] at hPop0
      change (matterBlock (W1 * (ctx.ω.matrix ⊗ₖ X) * W1ᴴ) u u).trace = 0 at hPop0
      rw [show X = Matrix.single (π v) (π u) 1 from rfl,matterBlock_single_conjugation,
        hW1 u v (Or.inr rfl),hW1 u u (Or.inl rfl)] at hPop0
      have hTr : (((A1 ⊗ₖ (Bh v)ᴴ) * ctx.ω.matrix * (A1 ⊗ₖ (Bh u)ᴴ)ᴴ)).trace = μ := by
        have he := trace_kron_sandwich ctx.ω.matrix A1 (Bh v)ᴴ (Bh u)ᴴ 1 1
        rw [Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
          hA1_unit.1,Matrix.conjTranspose_conjTranspose,hBuv_eq,Matrix.kronecker_smul,
          Matrix.one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,
          ctx.ω.trace_one,smul_eq_mul,mul_one] at he
        exact he
      simp only [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
        smul_eq_mul,hTr] at hPop0
      exact mul_ne_zero
        (star_ne_zero.mpr (mul_ne_zero hV1_all4.1 (star_ne_zero.mpr (hπ_nz u))))
        (mul_ne_zero (mul_ne_zero hV1_all4.2.1 (star_ne_zero.mpr (hπ_nz v))) hμ_ne) hPop0
    refine ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq, ?_, fun k _ _ => ⟨π k, hπ_nz k, hπ_uniq k⟩⟩
    intro i j hCross
    by_contra hne
    have hir : i = π j := hπ_uniq j i hne
    subst hir
    by_cases hj : j = u ∨ j = v
    · have hi : ¬ (π j = u ∨ π j = v) := fun h0 => hCross.mp h0 hj
      rcases hj with rfl | rfl <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
    · have hi : π j = u ∨ π j = v := hCross.mpr hj
      rcases hi with h0 | h0 <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hj (Or.inl (hπ_inj (h0.trans h1.symm)))
      · exact hj (Or.inr (hπ_inj (h0.trans h2.symm)))
      · exact hj (Or.inr (hπ_inj (h0.trans h2.symm)))
      · exact hj (Or.inl (hπ_inj (h0.trans h1.symm)))

/-- **Universal Block-Decoupled + Monomial Separability Return (`Theorem 1B` Final Return):**
If a whole unitary `W` preserves a subset `S : Finset M` of mediator labels, acts as a pure
`A | BM` product `UA_S ⊗ UBM_S` on `S`, and acts as a monomial controlled product on `S^c`,
then for EVERY separable `ω` and EVERY PSD `ρM`, `partialTraceRight (W * (ω ⊗ ρM) * Wᴴ)`
is `IsPSDProductSum` (hence unconditionally PPT)! -/
private lemma isPSDProductSum_of_block_decoupled_circuit {M : Type} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hSep : Classification.SeparableMatrix ω)
    (ρM : CMatrix M M) (hρM : ρM.PosSemidef)
    (W : CMatrix (Whole M) (Whole M))
    (S : Finset M)
    (hPres : ∀ (p q : Path) (m1 m2 : M), (m1 ∈ S ↔ m2 ∉ S) → W (p, m1) (q, m2) = 0)
    (UA_S : CMatrix Qubit Qubit) (UBM_S : CMatrix (Qubit × M) (Qubit × M))
    (hOnS : ∀ (a1 b1 a2 b2 : Qubit) (m1 m2 : M), m1 ∈ S → m2 ∈ S →
      W ((a1, b1), m1) ((a2, b2), m2) = UA_S a1 a2 * UBM_S (b1, m1) (b2, m2))
    (π : M → M) (hπ_inj : ∀ i j : M, i ∉ S → j ∉ S → π i = π j → i = j)
    (hπ_out : ∀ i : M, i ∉ S → π i ∉ S)
    (UA_out UB_out : M → CMatrix Qubit Qubit)
    (hOnOut : ∀ (a1 b1 a2 b2 : Qubit) (m1 m2 : M), m1 ∉ S → m2 ∉ S →
      W ((a1, b1), m1) ((a2, b2), m2) =
        if m1 = π m2 then UA_out m2 a1 a2 * UB_out m2 b1 b2 else 0) :
    IsPSDProductSum (partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ)) := by
  obtain ⟨n, p, α, β, hp, _hsum, hω⟩ := hSep
  -- Split `partialTraceRight` into `m ∈ S` and `m ∉ S`!
  let R_S : CMatrix Path Path := fun p1 p2 =>
    ∑ m ∈ S, (W * (ω ⊗ₖ ρM) * Wᴴ) (p1, m) (p2, m)
  let R_out : CMatrix Path Path := fun p1 p2 =>
    ∑ m ∈ (Finset.univ \ S), (W * (ω ⊗ₖ ρM) * Wᴴ) (p1, m) (p2, m)
  have hSplit : partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ) = R_S + R_out := by
    ext p1 p2
    simp only [partialTraceRight, R_S, R_out, Matrix.add_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  -- 1. `R_S` is a sum over `k : Fin n` of `((p k) • UA_S * α k * UA_Sᴴ) ⊗ σB_k` with `σB_k ≥ 0`!
  let PS : CMatrix M M := Matrix.diagonal (fun m => if m ∈ S then (1 : ℂ) else 0)
  let ρS : CMatrix M M := PS * ρM * PSᴴ
  have hρS_psd : ρS.PosSemidef := hρM.mul_mul_conjTranspose_same PS
  let σA_S : Fin n → CMatrix Qubit Qubit := fun k => ((p k : ℝ) : ℂ) • (UA_S * (α k).matrix * UA_Sᴴ)
  let σB_S : Fin n → CMatrix Qubit Qubit := fun k =>
    fun b1 b2 => ∑ m ∈ S, (UBM_S * ((β k).matrix ⊗ₖ ρS) * UBM_Sᴴ) (b1, m) (b2, m)
  have hσA_S_psd : ∀ k, (σA_S k).PosSemidef := fun k =>
    ((α k).positive.mul_mul_conjTranspose_same UA_S).smul (by exact_mod_cast hp k)
  have hσB_S_psd : ∀ k, (σB_S k).PosSemidef := by
    intro k
    let M0 := UBM_S * ((β k).matrix ⊗ₖ ρS) * UBM_Sᴴ
    have hM0_psd : M0.PosSemidef := ((β k).positive.kronecker hρS_psd).mul_mul_conjTranspose_same UBM_S
    have hEq : σB_S k = ∑ m ∈ S, Matrix.of (fun b1 b2 => M0 (b1, m) (b2, m)) := by
      ext b1 b2; simp [σB_S, M0, Matrix.sum_apply]
    rw [hEq]
    refine Matrix.posSemidef_sum S fun m _ => ?_
    let E : CMatrix Qubit (Qubit × M) := fun b q => if q = (b, m) then 1 else 0
    have hSlice : Matrix.of (fun b1 b2 => M0 (b1, m) (b2, m)) = E * M0 * Eᴴ := by
      ext b1 b2
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
      rw [Finset.sum_eq_single (b2, m)]
      · rw [Finset.sum_eq_single (b1, m)]
        · simp
        · intro q _ hq; simp [hq]
        · intro h0; exact (h0 (Finset.mem_univ (b1, m))).elim
      · intro q _ hq; simp [hq]
      · intro h0; exact (h0 (Finset.mem_univ (b2, m))).elim
    rw [hSlice]
    exact hM0_psd.mul_mul_conjTranspose_same E
  have hRS_eq : R_S = ∑ k : Fin n, σA_S k ⊗ₖ σB_S k := by
    have hω' : ω = ∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix) := by
      simpa [Complex.real_smul] using hω
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [R_S, Matrix.sum_apply, Matrix.kroneckerMap_apply, σA_S, σB_S, Matrix.smul_apply, smul_eq_mul]
    rw [hω']
    have hTerm : ∀ m ∈ S,
        (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM) * Wᴴ)
          ((a1, b1), m) ((a2, b2), m) =
        ∑ k : Fin n, ((p k : ℝ) : ℂ) * (UA_S * (α k).matrix * UA_Sᴴ) a1 a2 *
          (UBM_S * ((β k).matrix ⊗ₖ ρS) * UBM_Sᴴ) (b1, m) (b2, m) := by
      intro m hm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hKill2 : ∀ q2 : Path, ∑ m2 : M,
          (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m2) *
          Wᴴ (q2, m2) ((a2, b2), m) =
          ∑ m2 ∈ S,
            (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m2) *
            star (W ((a2, b2), m) (q2, m2)) := by
        intro q2
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun m2 _ => rfl
        · intro m2 _ hm2
          simp only [Matrix.conjTranspose_apply, hPres (a2, b2) q2 m m2 (by simp [hm, hm2]), star_zero, mul_zero]
      simp_rw [hKill2]
      have hLeft : ∀ (q2 : Path) (m2 : M), m2 ∈ S →
          (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m2) =
          ∑ k : Fin n, ((p k : ℝ) : ℂ) *
            ((UA_S * (α k).matrix) a1 q2.1) *
            ((UBM_S * ((β k).matrix ⊗ₖ ρS)) (b1, m) (q2.2, m2)) := by
        intro q2 m2 hm2
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hKill1 : ∀ q1 : Path, ∑ m1 : M,
            W ((a1, b1), m) (q1, m1) *
              ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM) (q1, m1) (q2, m2) =
            ∑ m1 ∈ S, (UA_S a1 q1.1 * UBM_S (b1, m) (q1.2, m1)) *
              ((∑ k : Fin n, ((p k : ℝ) : ℂ) * (α k).matrix q1.1 q2.1 * (β k).matrix q1.2 q2.2) * ρS m1 m2) := by
          intro q1
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun m1 hm1 => ?_
            rw [hOnS a1 b1 q1.1 q1.2 m m1 hm hm1]
            have hρSm : ρS m1 m2 = ρM m1 m2 := by
              simp [ρS, PS, Matrix.mul_apply, Matrix.diagonal_apply, hm1, hm2]
            rw [hρSm]
            simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, mul_assoc]
          · intro m1 _ hm1
            rw [hPres (a1, b1) q1 m m1 (by simp [hm, hm1]), zero_mul]
        simp_rw [hKill1]
        have hUBM_S : ∀ k : Fin n,
            (UBM_S * ((β k).matrix ⊗ₖ ρS)) (b1, m) (q2.2, m2) =
            ∑ s1 : Qubit, ∑ m1 ∈ S, UBM_S (b1, m) (s1, m1) * ((β k).matrix s1 q2.2 * ρS m1 m2) := by
          intro k
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s1 _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun m1 _ => by simp [Matrix.kroneckerMap_apply]
          · intro m1 _ hm1
            have h0 : ρS m1 m2 = 0 := by simp [ρS, PS, Matrix.mul_apply, Matrix.diagonal_apply, hm1]
            simp [Matrix.kroneckerMap_apply, h0]
        simp_rw [hUBM_S, Matrix.mul_apply]
        rw [Fintype.sum_prod_type]
        -- Reorder sums to match `k, r1, s1, m1`!
        have hLHS_exp : ∑ r1 : Qubit, ∑ s1 : Qubit, ∑ m1 ∈ S,
            UA_S a1 r1 * UBM_S (b1, m) (s1, m1) *
              ((∑ k : Fin n, ((p k : ℝ) : ℂ) * (α k).matrix r1 q2.1 * (β k).matrix s1 q2.2) * ρS m1 m2) =
            ∑ k : Fin n, ∑ r1 : Qubit, ∑ s1 : Qubit, ∑ m1 ∈ S,
              ((p k : ℝ) : ℂ) * (UA_S a1 r1 * (α k).matrix r1 q2.1) *
                (UBM_S (b1, m) (s1, m1) * ((β k).matrix s1 q2.2 * ρS m1 m2)) := by
          have hIn : ∀ r1 s1 : Qubit, ∀ m1 ∈ S,
              UA_S a1 r1 * UBM_S (b1, m) (s1, m1) *
                ((∑ k : Fin n, ((p k : ℝ) : ℂ) * (α k).matrix r1 q2.1 * (β k).matrix s1 q2.2) * ρS m1 m2) =
              ∑ k : Fin n, ((p k : ℝ) : ℂ) * (UA_S a1 r1 * (α k).matrix r1 q2.1) *
                (UBM_S (b1, m) (s1, m1) * ((β k).matrix s1 q2.2 * ρS m1 m2)) := by
            intro r1 s1 m1 _
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          conv_lhs =>
            arg 2; ext r1; arg 2; ext s1
            rw [Finset.sum_congr rfl (hIn r1 s1)]
          conv_lhs => arg 2; ext r1; arg 2; ext s1; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hLHS_exp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        conv_rhs => arg 2; ext r1; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.sum_mul]
      have hOuter : ∀ k : Fin n,
          (UBM_S * ((β k).matrix ⊗ₖ ρS) * UBM_Sᴴ) (b1, m) (b2, m) =
          ∑ s2 : Qubit, ∑ m2 ∈ S,
            (UBM_S * ((β k).matrix ⊗ₖ ρS)) (b1, m) (s2, m2) * star (UBM_S (b2, m) (s2, m2)) := by
        intro k
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun m2 _ => by simp [Matrix.conjTranspose_apply]
        · intro m2 _ hm2
          have h0 : (UBM_S * ((β k).matrix ⊗ₖ ρS)) (b1, m) (s2, m2) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun m1 _ => ?_
            have hρ0 : ρS m1 m2 = 0 := by
              simp [ρS, PS, Matrix.mul_apply, Matrix.diagonal_apply, hm2]
            simp [Matrix.kroneckerMap_apply, hρ0]
          rw [h0, zero_mul]
      rw [Fintype.sum_prod_type]
      have hStep : ∑ r2 : Qubit, ∑ s2 : Qubit, ∑ m2 ∈ S,
            (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) ((r2, s2), m2) *
            star (W ((a2, b2), m) ((r2, s2), m2)) =
          ∑ k : Fin n, ((p k : ℝ) : ℂ) * (UA_S * (α k).matrix * UA_Sᴴ) a1 a2 *
            (UBM_S * ((β k).matrix ⊗ₖ ρS) * UBM_Sᴴ) (b1, m) (b2, m) := by
        have hSub : ∀ r2 s2 : Qubit, ∑ m2 ∈ S,
            (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) ((r2, s2), m2) *
            star (W ((a2, b2), m) ((r2, s2), m2)) =
            ∑ m2 ∈ S, ∑ k : Fin n, ((p k : ℝ) : ℂ) *
              ((UA_S * (α k).matrix) a1 r2 * star (UA_S a2 r2)) *
              ((UBM_S * ((β k).matrix ⊗ₖ ρS)) (b1, m) (s2, m2) * star (UBM_S (b2, m) (s2, m2))) := by
          intro r2 s2
          refine Finset.sum_congr rfl fun m2 hm2 => ?_
          rw [hLeft (r2, s2) m2 hm2, hOnS a2 b2 r2 s2 m m2 hm hm2, star_mul', Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hSub]
        conv_lhs => arg 2; ext r2; arg 2; ext s2; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext r2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hOuter k]
        have hA2 : (UA_S * (α k).matrix * UA_Sᴴ) a1 a2 =
            ∑ r2 : Qubit, (UA_S * (α k).matrix) a1 r2 * star (UA_S a2 r2) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hA2, Finset.mul_sum, Finset.mul_sum]
        conv_rhs => arg 2; ext r2; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        rw [Finset.sum_mul]
      exact hStep
    rw [Finset.sum_congr rfl hTerm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  -- 2. `R_out` is a sum over `(m2 ∉ S, k : Fin n)` of `((ρM m2 m2).re * p k • UA_out m2 α_k UA_out m2ᴴ) ⊗ (UB_out m2 β_k UB_out m2ᴴ)`!
  let ι_out := {m : M // m ∉ S} × Fin n
  let σA_out : ι_out → CMatrix Qubit Qubit := fun ⟨m, k⟩ =>
    (((ρM m.1 m.1).re * p k : ℝ) : ℂ) • (UA_out m.1 * (α k).matrix * (UA_out m.1)ᴴ)
  let σB_out : ι_out → CMatrix Qubit Qubit := fun ⟨m, k⟩ =>
    UB_out m.1 * (β k).matrix * (UB_out m.1)ᴴ
  have hρ_diag_real : ∀ m : M, ρM m m = ((ρM m m).re : ℂ) ∧ 0 ≤ (ρM m m).re := by
    intro m
    have hHerm := congrFun (congrFun hρM.isHermitian.eq m) m
    have hIm : (ρM m m).im = 0 := by
      have h1 := congrArg Complex.im hHerm
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h1; linarith
    have hRe : 0 ≤ (ρM m m).re := by
      have hQ := hρM.2 (Finsupp.single m (1 : ℂ))
      have hEval : (Finsupp.single m (1 : ℂ)).sum (fun i xi => (Finsupp.single m (1 : ℂ)).sum
          (fun j xj => star xi * ρM i j * xj)) = ρM m m := by
        simp [Finsupp.sum_single_index]
      rw [hEval] at hQ; exact hQ.1
    exact ⟨Complex.ext rfl (by simpa using hIm), hRe⟩
  have hσA_out_psd : ∀ x : ι_out, (σA_out x).PosSemidef := fun ⟨m, k⟩ =>
    ((α k).positive.mul_mul_conjTranspose_same (UA_out m.1)).smul
      (by exact_mod_cast mul_nonneg (hρ_diag_real m.1).2 (hp k))
  have hσB_out_psd : ∀ x : ι_out, (σB_out x).PosSemidef := fun ⟨m, k⟩ =>
    (β k).positive.mul_mul_conjTranspose_same (UB_out m.1)
  have hRout_eq : R_out = ∑ x : ι_out, σA_out x ⊗ₖ σB_out x := by
    have hω' : ω = ∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix) := by
      simpa [Complex.real_smul] using hω
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [R_out, Matrix.sum_apply, Matrix.kroneckerMap_apply, σA_out, σB_out]
    rw [hω']
    -- Every `m ∉ S` is hit by at most one `m2 ∉ S` via `π m2 = m`!
    -- Even cleaner: write `R_out` by expanding `(W * (ω ⊗ ρM) * Wᴴ) ((a1, b1), m) ((a2, b2), m)` directly!
    have hTerm : ∀ m ∈ (Finset.univ \ S),
        (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM) * Wᴴ)
          ((a1, b1), m) ((a2, b2), m) =
        ∑ m0 ∈ (Finset.univ \ S), if m = π m0 then
          ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
            (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 *
            (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2
        else 0 := by
      intro m hm
      have hm_notS : m ∉ S := (Finset.mem_sdiff.mp hm).2
      by_cases hHit : ∃ m0 ∈ (Finset.univ \ S), m = π m0
      · obtain ⟨m0, hm0, hm_eq⟩ := hHit
        have hm0_notS : m0 ∉ S := (Finset.mem_sdiff.mp hm0).2
        rw [Finset.sum_eq_single m0]
        · rw [if_pos hm_eq]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          have hKill2 : ∀ q2 : Path, ∑ m2 : M,
              (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m2) *
              Wᴴ (q2, m2) ((a2, b2), m) =
              (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m0) *
              (star (UA_out m0 a2 q2.1) * star (UB_out m0 b2 q2.2)) := by
            intro q2
            rw [Finset.sum_eq_single m0]
            · simp only [Matrix.conjTranspose_apply, hOnOut a2 b2 q2.1 q2.2 m m0 hm_notS hm0_notS,
                if_pos hm_eq, star_mul']
            · intro m2 _ hm2
              by_cases hm2S : m2 ∈ S
              · simp [Matrix.conjTranspose_apply, hPres (a2, b2) q2 m m2 (by simp [hm_notS, hm2S])]
              · have hne : m ≠ π m2 := fun h0 => hm2 (hπ_inj m2 m0 hm2S hm0_notS (h0.symm.trans hm_eq))
                simp [Matrix.conjTranspose_apply, hOnOut a2 b2 q2.1 q2.2 m m2 hm_notS hm2S, if_neg hne]
            · intro h0; exact (h0 (Finset.mem_univ m0)).elim
          simp_rw [hKill2]
          have hLeft : ∀ q2 : Path,
              (W * ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM)) ((a1, b1), m) (q2, m0) =
              ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
                (UA_out m0 * (α k).matrix) a1 q2.1 * (UB_out m0 * (β k).matrix) b1 q2.2 := by
            intro q2
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            have hKill1 : ∀ q1 : Path, ∑ m1 : M,
                W ((a1, b1), m) (q1, m1) *
                ((∑ k : Fin n, ((p k : ℝ) : ℂ) • ((α k).matrix ⊗ₖ (β k).matrix)) ⊗ₖ ρM) (q1, m1) (q2, m0) =
                (UA_out m0 a1 q1.1 * UB_out m0 b1 q1.2) *
                ((∑ k : Fin n, ((p k : ℝ) : ℂ) * (α k).matrix q1.1 q2.1 * (β k).matrix q1.2 q2.2) * ((ρM m0 m0).re : ℂ)) := by
              intro q1
              rw [Finset.sum_eq_single m0]
              · rw [hOnOut a1 b1 q1.1 q1.2 m m0 hm_notS hm0_notS, if_pos hm_eq, ← (hρ_diag_real m0).1]
                simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, mul_assoc]
              · intro m1 _ hm1
                by_cases hm1S : m1 ∈ S
                · rw [hPres (a1, b1) q1 m m1 (by simp [hm_notS, hm1S]), zero_mul]
                · have hne : m ≠ π m1 := fun h0 => hm1 (hπ_inj m1 m0 hm1S hm0_notS (h0.symm.trans hm_eq))
                  rw [hOnOut a1 b1 q1.1 q1.2 m m1 hm_notS hm1S, if_neg hne, zero_mul]
              · intro h0; exact (h0 (Finset.mem_univ m0)).elim
            simp_rw [hKill1]
            rw [Fintype.sum_prod_type]
            have hIn : ∀ r1 s1 : Qubit,
                UA_out m0 a1 r1 * UB_out m0 b1 s1 *
                  ((∑ k : Fin n, ((p k : ℝ) : ℂ) * (α k).matrix r1 q2.1 * (β k).matrix s1 q2.2) * ((ρM m0 m0).re : ℂ)) =
                ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
                  (UA_out m0 a1 r1 * (α k).matrix r1 q2.1) * (UB_out m0 b1 s1 * (β k).matrix s1 q2.2) := by
              intro r1 s1
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by push_cast; ring
            simp_rw [hIn]
            conv_lhs => arg 2; ext r1; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp_rw [Matrix.mul_apply]
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => arg 2; ext s1; rw [Finset.sum_mul]
            rw [Finset.sum_comm]
          simp_rw [hLeft]
          rw [Fintype.sum_prod_type]
          conv_lhs => arg 2; ext r2; arg 2; ext s2; rw [Finset.sum_mul]
          conv_lhs => arg 2; ext r2; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hA : (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 =
              ∑ r2 : Qubit, (UA_out m0 * (α k).matrix) a1 r2 * star (UA_out m0 a2 r2) := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hB : (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2 =
              ∑ s2 : Qubit, (UB_out m0 * (β k).matrix) b1 s2 * star (UB_out m0 b2 s2) := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [hA, hB, Finset.mul_sum, Finset.mul_sum]
          conv_rhs => arg 2; ext s2; rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun s2 _ => by ring
        · intro m' hm' hm'0
          have hm'_notS : m' ∉ S := (Finset.mem_sdiff.mp hm').2
          rw [if_neg (fun h0 => hm'0 (hπ_inj m' m0 hm'_notS hm0_notS (h0.symm.trans hm_eq)))]
        · intro h0; exact (h0 hm0).elim
      · push_neg at hHit
        have hRHS0 : ∑ m0 ∈ (Finset.univ \ S), (if m = π m0 then
            ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
              (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 *
              (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2
            else 0) = 0 := Finset.sum_eq_zero fun m0 hm0 => if_neg (hHit m0 hm0)
        rw [hRHS0]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun m2 _ => ?_
        by_cases hm2S : m2 ∈ S
        · simp [Matrix.conjTranspose_apply, hPres (a2, b2) q2 m m2 (by simp [hm_notS, hm2S])]
        · have hne : m ≠ π m2 := hHit m2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm2S⟩)
          simp [Matrix.conjTranspose_apply, hOnOut a2 b2 q2.1 q2.2 m m2 hm_notS hm2S, if_neg hne]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_comm]
    have hCollapse : ∑ m0 ∈ (Finset.univ \ S), ∑ m ∈ (Finset.univ \ S),
        (if m = π m0 then
          ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
            (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 *
            (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2
        else 0) =
        ∑ m0 ∈ (Finset.univ \ S),
          ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
            (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 *
            (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2 := by
      refine Finset.sum_congr rfl fun m0 hm0 => ?_
      have hπ_in : π m0 ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hπ_out m0 (Finset.mem_sdiff.mp hm0).2⟩
      rw [Finset.sum_eq_single (π m0)]
      · simp
      · intro m _ hm; simp [hm]
      · intro h0; exact (h0 hπ_in).elim
    rw [hCollapse]
    rw [Fintype.sum_prod_type]
    have hSubEq : (∑ x : {m : M // m ∉ S},
        ∑ k : Fin n, (((ρM x.1 x.1).re * p k : ℝ) : ℂ) *
          (UA_out x.1 * (α k).matrix * (UA_out x.1)ᴴ) a1 a2 *
          (UB_out x.1 * (β k).matrix * (UB_out x.1)ᴴ) b1 b2) =
        ∑ m0 ∈ (Finset.univ \ S),
          ∑ k : Fin n, (((ρM m0 m0).re * p k : ℝ) : ℂ) *
            (UA_out m0 * (α k).matrix * (UA_out m0)ᴴ) a1 a2 *
            (UB_out m0 * (β k).matrix * (UB_out m0)ᴴ) b1 b2 := by
      rw [← Finset.sum_attach (Finset.univ \ S)]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun m => by simp [Finset.mem_sdiff]) ?_ ?_
      · intro x; simp
      · intro x _; rfl
    exact hSubEq.symm
  -- Combine `R_S` (`Fin n`) and `R_out` (`ι_out`) into one `Sum (Fin n) ι_out`!
  refine ⟨Sum (Fin n) ι_out, inferInstance, Sum.elim σA_S σA_out, Sum.elim σB_S σB_out,
    fun x => Sum.casesOn x hσA_S_psd hσA_out_psd,
    fun x => Sum.casesOn x hσB_S_psd hσB_out_psd, ?_⟩
  rw [hSplit, hRS_eq, hRout_eq, Fintype.sum_sum_type]
  rfl

/-- Helper: inductive composition of block-decoupled + monomial local letters along ANY word! -/
private lemma localCircuit_block_decoupled_of_letters {B : Type} [Fintype B] [DecidableEq B]
    (S : Finset (Qubit × B))
    (word : List (LocalLetter B))
    (hLetters : ∀ l ∈ word,
      match l with
      | .siteA g =>
          ∃ (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit)
            (UA_S : CMatrix Qubit Qubit) (π : (Qubit × B) → (Qubit × B)),
            g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag ∧
            (∀ i j, (i ∈ S ↔ j ∉ S) → Vg i j = 0) ∧
            (∀ a1 a2 i j, i ∈ S → j ∈ S → g (a1, i) (a2, j) = UA_S a1 a2 * Vg i j) ∧
            (∀ i j, i ∉ S → j ∉ S → π i = π j → i = j) ∧
            (∀ i, i ∉ S → π i ∉ S) ∧
            (∀ a1 a2 i j, i ∉ S → j ∉ S → g (a1, i) (a2, j) = if i = π j then Vg (π j) j * Ag j a1 a2 else 0)
      | .siteB h =>
          ∃ (Vh : CMatrix (Qubit × B) (Qubit × B)) (Bh : (Qubit × B) → CMatrix Qubit Qubit)
            (π : (Qubit × B) → (Qubit × B)),
            h = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vh) * diagControlledA Bh ∧
            (∀ i j, (i ∈ S ↔ j ∉ S) → Vh i j = 0) ∧
            (∀ i j, i ∉ S → j ∉ S → π i = π j → i = j) ∧
            (∀ i, i ∉ S → π i ∉ S) ∧
            (∀ b1 b2 i j, i ∉ S → j ∉ S → h (b1, i) (b2, j) = if i = π j then Vh (π j) j * Bh j b1 b2 else 0)) :
    ∃ (UA_S : CMatrix Qubit Qubit) (UBM_S : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (π : (Qubit × B) → (Qubit × B))
      (UA_out UB_out : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ p q m1 m2, (m1 ∈ S ↔ m2 ∉ S) → localCircuit word (p, m1) (q, m2) = 0) ∧
      (∀ a1 b1 a2 b2 m1 m2, m1 ∈ S → m2 ∈ S →
        localCircuit word ((a1, b1), m1) ((a2, b2), m2) = UA_S a1 a2 * UBM_S (b1, m1) (b2, m2)) ∧
      (∀ i j, i ∉ S → j ∉ S → π i = π j → i = j) ∧
      (∀ i, i ∉ S → π i ∉ S) ∧
      (∀ a1 b1 a2 b2 m1 m2, m1 ∉ S → m2 ∉ S →
        localCircuit word ((a1, b1), m1) ((a2, b2), m2) =
          if m1 = π m2 then UA_out m2 a1 a2 * UB_out m2 b1 b2 else 0) := by
  induction word with
  | nil =>
    refine ⟨1, 1, id, fun _ => 1, fun _ => 1, ?_, ?_, fun _ _ _ _ h => h, fun _ hi => hi, ?_⟩
    · intro p q m1 m2 hCross
      have hne : m1 ≠ m2 := fun h => by subst h; tauto
      simp [localCircuit, hne]
    · intro a1 b1 a2 b2 m1 m2 _ _
      simp only [localCircuit, Matrix.one_apply]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
    · intro a1 b1 a2 b2 m1 m2 _ _
      simp only [localCircuit, Matrix.one_apply, id]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp [ha, hb, hm]
  | cons l rest ih =>
    obtain ⟨UA_S, UBM_S, π, UA_out, UB_out, hPres, hOnS, hπ_inj, hπ_out, hOnOut⟩ :=
      ih (fun l' hl' => hLetters l' (List.mem_cons_of_mem l hl'))
    have hL := hLetters l (List.mem_cons_self)
    -- Remember: `localCircuit (l :: rest) = localCircuit rest * l.toMatrix`!
    -- Wait: check definition of `localCircuit` via `l :: rest`! Let's check:
    -- `localCircuit (l :: rest) = localCircuit rest * l.toMatrix`!
    cases l with
    | siteA g =>
      obtain ⟨Vg, Ag, UAg_S, πg, hg_eq, hVg_pres, hg_onS, hπg_inj, hπg_out, hg_out⟩ := hL
      refine ⟨UA_S * UAg_S, UBM_S * ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg), π ∘ πg,
        fun i => UA_out (πg i) * (Vg (πg i) i • Ag i), fun i => UB_out (πg i),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro p q m1 m2 hCross
        change (localCircuit rest * localLiftA g) (p, m1) (q, m2) = 0
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m ∈ S
        · by_cases hm1 : m1 ∈ S
          · have hm2 : m2 ∉ S := hCross.mp hm1
            rw [localLiftA_entry]
            by_cases hb : r.2 = q.2
            · rw [if_pos hb, hg_eq, diagFactor_apply, hVg_pres m m2 (by simp [hm, hm2]), zero_mul, mul_zero]
            · rw [if_neg hb, mul_zero]
          · rw [hPres p r m1 m (by simp [hm1, hm]), zero_mul]
        · by_cases hm1 : m1 ∈ S
          · rw [hPres p r m1 m (by simp [hm1, hm]), zero_mul]
          · have hm2 : m2 ∈ S := by by_contra h; exact hm1 (hCross.mpr h)
            rw [localLiftA_entry]
            by_cases hb : r.2 = q.2
            · rw [if_pos hb, hg_eq, diagFactor_apply, hVg_pres m m2 (by simp [hm, hm2]), zero_mul, mul_zero]
            · rw [if_neg hb, mul_zero]
      · intro a1 b1 a2 b2 m1 m2 hm1 hm2
        change (localCircuit rest * localLiftA g) ((a1, b1), m1) ((a2, b2), m2) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b2]
        · have hInner : ∀ a' : Qubit, ∑ m : Qubit × B,
              localCircuit rest ((a1, b1), m1) ((a', b2), m) * localLiftA g ((a', b2), m) ((a2, b2), m2) =
              ∑ m ∈ S, (UA_S a1 a' * UBM_S (b1, m1) (b2, m)) * (UAg_S a' a2 * Vg m m2) := by
            intro a'
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun m hm => ?_
              rw [hOnS a1 b1 a' b2 m1 m hm1 hm, localLiftA_entry, if_pos rfl, hg_onS a' a2 m m2 hm hm2]
            · intro m _ hm
              rw [hPres (a1, b1) (a', b2) m1 m (by simp [hm1, hm]), zero_mul]
          simp_rw [hInner]
          have hUBM : (UBM_S * ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg)) (b1, m1) (b2, m2) =
              ∑ m ∈ S, UBM_S (b1, m1) (b2, m) * Vg m m2 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b2]
            · rw [← Finset.sum_subset (Finset.subset_univ S)]
              · refine Finset.sum_congr rfl fun m _ => by simp [Matrix.kroneckerMap_apply]
              · intro m _ hm
                simp [Matrix.kroneckerMap_apply, hVg_pres m m2 (by simp [hm, hm2])]
            · intro b' _ hb'; refine Finset.sum_eq_zero fun m _ => by simp [Matrix.kroneckerMap_apply, hb']
            · intro h0; exact (h0 (Finset.mem_univ b2)).elim
          rw [Matrix.mul_apply, hUBM, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m _ => ?_
          rw [localLiftA_entry, if_neg hb', mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ b2)).elim
      · intro i j hi hj hEq
        exact hπg_inj i j hi hj (hπ_inj (πg i) (πg j) (hπg_out i hi) (hπg_out j hj) hEq)
      · intro i hi; exact hπ_out (πg i) (hπg_out i hi)
      · intro a1 b1 a2 b2 m1 m2 hm1 hm2
        change (localCircuit rest * localLiftA g) ((a1, b1), m1) ((a2, b2), m2) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b2]
        · have hInner : ∀ a' : Qubit, ∑ m : Qubit × B,
              localCircuit rest ((a1, b1), m1) ((a', b2), m) * localLiftA g ((a', b2), m) ((a2, b2), m2) =
              (if m1 = π (πg m2) then UA_out (πg m2) a1 a' * UB_out (πg m2) b1 b2 else 0) *
              (Vg (πg m2) m2 * Ag m2 a' a2) := by
            intro a'
            rw [Finset.sum_eq_single (πg m2)]
            · rw [hOnOut a1 b1 a' b2 m1 (πg m2) hm1 (hπg_out m2 hm2), localLiftA_entry, if_pos rfl,
                hg_out a' a2 (πg m2) m2 (hπg_out m2 hm2) hm2, if_pos rfl]
            · intro m _ hm
              by_cases hmS : m ∈ S
              · rw [hPres (a1, b1) (a', b2) m1 m (by simp [hm1, hmS]), zero_mul]
              · rw [localLiftA_entry, if_pos rfl, hg_out a' a2 m m2 hmS hm2, if_neg hm, mul_zero]
            · intro h0; exact (h0 (Finset.mem_univ (πg m2))).elim
          simp_rw [hInner]
          by_cases hEq : m1 = π (πg m2)
          · simp only [Function.comp_apply, if_pos hEq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ => by ring
          · simp [Function.comp_apply, if_neg hEq]
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m _ => ?_
          rw [localLiftA_entry, if_neg hb', mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ b2)).elim
    | siteB h =>
      obtain ⟨Vh, Bh, πh, hh_eq, hVh_pres, hπh_inj, hπh_out, hh_out⟩ := hL
      refine ⟨UA_S, UBM_S * h, π ∘ πh,
        fun i => UA_out (πh i), fun i => UB_out (πh i) * (Vh (πh i) i • Bh i),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro p q m1 m2 hCross
        change (localCircuit rest * localLiftB h) (p, m1) (q, m2) = 0
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun ⟨ra, rb⟩ _ => Finset.sum_eq_zero fun m _ => ?_
        rcases q with ⟨qa, qb⟩
        by_cases hm : m ∈ S
        · by_cases hm1 : m1 ∈ S
          · have hm2 : m2 ∉ S := hCross.mp hm1
            by_cases ha : ra = qa
            · simp [localLiftB_apply, ha, hh_eq, diagFactor_apply, hVh_pres m m2 (by simp [hm, hm2])]
            · simp [localLiftB_apply, ha]
          · rw [hPres p (ra, rb) m1 m (by simp [hm1, hm]), zero_mul]
        · by_cases hm1 : m1 ∈ S
          · rw [hPres p (ra, rb) m1 m (by simp [hm1, hm]), zero_mul]
          · have hm2 : m2 ∈ S := by by_contra h0; exact hm1 (hCross.mpr h0)
            by_cases ha : ra = qa
            · simp [localLiftB_apply, ha, hh_eq, diagFactor_apply, hVh_pres m m2 (by simp [hm, hm2])]
            · simp [localLiftB_apply, ha]
      · intro a1 b1 a2 b2 m1 m2 hm1 hm2
        change (localCircuit rest * localLiftB h) ((a1, b1), m1) ((a2, b2), m2) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a2]
        · have hInner : ∀ b' : Qubit, ∑ m : Qubit × B,
              localCircuit rest ((a1, b1), m1) ((a2, b'), m) * localLiftB h ((a2, b'), m) ((a2, b2), m2) =
              ∑ m ∈ S, (UA_S a1 a2 * UBM_S (b1, m1) (b', m)) * h (b', m) (b2, m2) := by
            intro b'
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun m hm => ?_
              simp [hOnS a1 b1 a2 b' m1 m hm1 hm, localLiftB_apply]
            · intro m _ hm
              rw [hPres (a1, b1) (a2, b') m1 m (by simp [hm1, hm]), zero_mul]
          simp_rw [hInner]
          have hUBM : (UBM_S * h) (b1, m1) (b2, m2) =
              ∑ b' : Qubit, ∑ m ∈ S, UBM_S (b1, m1) (b', m) * h (b', m) (b2, m2) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · intro m _ hm
              rw [hh_eq, diagFactor_apply, hVh_pres m m2 (by simp [hm, hm2]), zero_mul, mul_zero]
          rw [hUBM, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m _ => ?_
          simp [localLiftB_apply, ha']
        · intro h0; exact (h0 (Finset.mem_univ a2)).elim
      · intro i j hi hj hEq
        exact hπh_inj i j hi hj (hπ_inj (πh i) (πh j) (hπh_out i hi) (hπh_out j hj) hEq)
      · intro i hi; exact hπ_out (πh i) (hπh_out i hi)
      · intro a1 b1 a2 b2 m1 m2 hm1 hm2
        change (localCircuit rest * localLiftB h) ((a1, b1), m1) ((a2, b2), m2) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a2]
        · have hInner : ∀ b' : Qubit, ∑ m : Qubit × B,
              localCircuit rest ((a1, b1), m1) ((a2, b'), m) * localLiftB h ((a2, b'), m) ((a2, b2), m2) =
              (if m1 = π (πh m2) then UA_out (πh m2) a1 a2 * UB_out (πh m2) b1 b' else 0) *
              (Vh (πh m2) m2 * Bh m2 b' b2) := by
            intro b'
            rw [Finset.sum_eq_single (πh m2)]
            · simp [hOnOut a1 b1 a2 b' m1 (πh m2) hm1 (hπh_out m2 hm2), localLiftB_apply,
                hh_out b' b2 (πh m2) m2 (hπh_out m2 hm2) hm2]
            · intro m _ hm
              by_cases hmS : m ∈ S
              · rw [hPres (a1, b1) (a2, b') m1 m (by simp [hm1, hmS]), zero_mul]
              · simp [localLiftB_apply, hh_out b' b2 m m2 hmS hm2, hm]
            · intro h0; exact (h0 (Finset.mem_univ (πh m2))).elim
          simp_rw [hInner]
          by_cases hEq : m1 = π (πh m2)
          · simp only [Function.comp_apply, if_pos hEq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => by ring
          · simp [Function.comp_apply, if_neg hEq]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m _ => ?_
          simp [localLiftB_apply, ha']
        · intro h0; exact (h0 (Finset.mem_univ a2)).elim

/-- Helper: complete `IsPSDProductSum` for the diagonal one-site branch when NO `B`-only
non-monomial symmetry swap is needed (either all `g ∈ G_A, h ∈ G_B` are monomial, OR some
`g1 ∈ G_A` is non-monomial on the unique edge `{u, v}` of `H`). -/
private lemma theorem_1B_onesided_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a1, i) (a2, j) = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (hᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h) (b1, i) (b2, j) = 0)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hCase : (∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
        (k1 u v : Qubit × B),
        localLiftA g1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
        (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
        g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
        u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0) ∨
      (∀ l ∈ word, match l with
        | .siteA g => ∃ (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit),
            (Vgᴴ * Vg = 1 ∧ Vg * Vgᴴ = 1) ∧ g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag ∧
            ∀ k, ∃! r, Vg r k ≠ 0
        | .siteB h => ∃ (Vh : CMatrix (Qubit × B) (Qubit × B)) (Bh : (Qubit × B) → CMatrix Qubit Qubit),
            (Vhᴴ * Vh = 1 ∧ Vh * Vhᴴ = 1) ∧ h = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vh) * diagControlledA Bh ∧
            ∀ k, ∃! r, Vh r k ≠ 0)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  rcases hCase with ⟨g1, V1, A1, k1, u, v, hg1_mem, hV1_u, hA1_u, hg1_eq, huv, hu1, hv1⟩ | hAllMono
  · -- Non-monomial `g1 ∈ G_A` on unique edge `S = {u, v}`!
    obtain ⟨hOnlyEdge, hColBound⟩ :=
      nonmonomial_Vg_forces_single_edge ctx H hH_herm hH_diag hH_ne hKer
        g1 hg1_mem V1 A1 hV1_u.2 (fun i => (hA1_u i).2) hg1_eq k1 u v huv hu1 hv1
    obtain ⟨hG1, hAllA⟩ :=
      nonmonomial_preserves_unique_edge_A ctx hDiagA u v huv hColBound
        g1 hg1_mem V1 A1 hV1_u hA1_u hg1_eq k1 hu1 hv1
    obtain ⟨μ1, hμ1_unit, hA1v⟩ := hG1.2.2.2.2.2
    -- Absorb `μ1` into column `v` of `V1` so `g1` acts literally as `V1' i j * A1 u a1 a2` on `{u, v}`!
    let d1 : (Qubit × B) → ℂ := fun j => if j = v then μ1 else 1
    let V1' : CMatrix (Qubit × B) (Qubit × B) := V1 * Matrix.diagonal d1
    have hd1_unit : ∀ j, star (d1 j) * d1 j = 1 ∧ d1 j ≠ 0 := by
      intro j
      by_cases hj : j = v
      · subst hj; refine ⟨by simpa [d1] using hμ1_unit, ?_⟩
        intro h0; simp only [d1, if_pos rfl] at h0; rw [h0, mul_zero] at hμ1_unit; exact zero_ne_one hμ1_unit
      · simp [d1, hj]
    have hV1'_unit : V1'ᴴ * V1' = 1 ∧ V1' * V1'ᴴ = 1 := by
      have hD : (Matrix.diagonal d1)ᴴ * Matrix.diagonal d1 = 1 := by
        ext i j; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
        by_cases hij : i = j
        · subst hij; simpa using (hd1_unit i).1
        · simp [hij]
      have hL : V1'ᴴ * V1' = 1 := by
        calc V1'ᴴ * V1' = (Matrix.diagonal d1)ᴴ * (V1ᴴ * V1) * Matrix.diagonal d1 := by
                simp only [V1', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hV1_u.1, Matrix.mul_one, hD]
      exact ⟨hL, mul_eq_one_comm.mp hL⟩
    have hV1'_all4 : V1' u u ≠ 0 ∧ V1' u v ≠ 0 ∧ V1' v u ≠ 0 ∧ V1' v v ≠ 0 := by
      simp only [V1', Matrix.mul_diagonal, d1, if_neg huv, mul_one]
      exact ⟨hG1.1, mul_ne_zero hG1.2.1 (by simpa [d1] using (hd1_unit v).2),
        hG1.2.2.1, mul_ne_zero hG1.2.2.2.1 (by simpa [d1] using (hd1_unit v).2)⟩
    have hV1'_pres : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V1' i j = 0 := by
      intro i j hC; simp only [V1', Matrix.mul_diagonal, hG1.2.2.2.2.1 i j hC, zero_mul]
    have hg1_on_J : ∀ (a1 a2 : Qubit) (i j : Qubit × B), (j = u ∨ j = v) →
        g1 (a1, i) (a2, j) = V1' i j * A1 u a1 a2 := by
      intro a1 a2 i j hj
      rw [hg1_eq, diagFactor_apply]
      rcases hj with rfl | rfl
      · simp [V1', Matrix.mul_diagonal, d1, huv]
      · simp [V1', Matrix.mul_diagonal, d1, hA1v]; ring
    let S : Finset (Qubit × B) := {u, v}
    have hS_iff : ∀ i : Qubit × B, i ∈ S ↔ i = u ∨ i = v := fun i => by simp [S]
    -- Verify EVERY letter in `word` satisfies the block-decoupled + monomial contract on `S`!
    obtain ⟨UA_S, UBM_S, π, UA_out, UB_out, hPres, hOnS, hπ_inj, hπ_out, hOnOut⟩ :=
      localCircuit_block_decoupled_of_letters S word (by
        intro l hl
        have hl_mem := hWord l hl
        cases l with
        | siteA g =>
          obtain ⟨Vg, Ag, hVg_u, hAg_u, hg_eq, hPresg, ⟨μg, hμg_u, hAgv⟩, hMonoOut⟩ := hAllA g hl_mem
          let dg : (Qubit × B) → ℂ := fun j => if j = v then μg else 1
          let Vg' : CMatrix (Qubit × B) (Qubit × B) := Vg * Matrix.diagonal dg
          let Ag' : (Qubit × B) → CMatrix Qubit Qubit := fun j => if j = v then Ag u else Ag j
          have hdg_nz : ∀ j, dg j ≠ 0 := fun j => by
            by_cases hj : j = v
            · subst hj; simp only [dg, if_pos rfl]
              intro h0; rw [h0, mul_zero] at hμg_u; exact zero_ne_one hμg_u
            · simp [dg, hj]
          have hg_eq' : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg') * diagControlledA Ag' := by
            ext ⟨a1, i⟩ ⟨a2, j⟩
            rw [hg_eq, diagFactor_apply, diagFactor_apply]
            by_cases hj : j = v
            · subst hj; simp [Vg', Ag', dg, Matrix.mul_diagonal, hAgv]; ring
            · simp [Vg', Ag', dg, Matrix.mul_diagonal, hj]
          have hVg'_pres : ∀ i j, (i ∈ S ↔ j ∉ S) → Vg' i j = 0 := by
            intro i j hC
            simp only [Vg', Matrix.mul_diagonal, hPresg i j (by simpa [hS_iff] using hC), zero_mul]
          let πg : (Qubit × B) → (Qubit × B) := fun k =>
            if hk : k ≠ u ∧ k ≠ v then (hMonoOut k hk.1 hk.2).choose else k
          have hπg_nz : ∀ k, k ∉ S → Vg (πg k) k ≠ 0 := by
            intro k hk
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πg, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.1
          have hπg_uniq : ∀ k r, k ∉ S → Vg r k ≠ 0 → r = πg k := by
            intro k r hk hr
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πg, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.2 r hr
          refine ⟨Vg', Ag', Ag u, πg, hg_eq', hVg'_pres, ?_, ?_, ?_, ?_⟩
          · intro a1 a2 i j _ hj
            rw [hg_eq', diagFactor_apply]
            rcases (hS_iff j).mp hj with rfl | rfl
            · simp [Ag']; ring
            · simp [Ag']; ring
          · intro i j hi hj hEq
            by_contra hne
            have h1 := congrFun (congrFun hVg_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πg i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπg_nz i hi)) (hπg_nz j hj) h1
            · intro r _ hr
              have h0 : Vg r i = 0 := by by_contra h0'; exact hr (hπg_uniq i r hi h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πg i))).elim
          · intro i hi hInS
            exact hπg_nz i hi (hPresg (πg i) i (by simpa [hS_iff] using Iff.intro (fun _ => hi) (fun _ => hInS)))
          · intro a1 a2 i j hi hj
            rw [hg_eq', diagFactor_apply]
            by_cases hEq : i = πg j
            · subst hEq; simp
            · have h0 : Vg i j = 0 := by by_contra h0'; exact hEq (hπg_uniq j i hj h0')
              simp [hEq, Vg', Matrix.mul_diagonal, h0]
        | siteB h =>
          obtain ⟨Vh, Bh, hVh_u, _hBh_u, hh_eq, hPresh, hMonoOut⟩ :=
            b_preserves_unique_edge ctx hFull H hH_herm hH_diag hH_ne hKer hDiagB u v huv
              hOnlyEdge g1 hg1_mem V1' (A1 u) hV1'_unit (hA1_u u) hV1'_all4 hV1'_pres hg1_on_J h hl_mem
          let πh : (Qubit × B) → (Qubit × B) := fun k =>
            if hk : k ≠ u ∧ k ≠ v then (hMonoOut k hk.1 hk.2).choose else k
          have hπh_nz : ∀ k, k ∉ S → Vh (πh k) k ≠ 0 := by
            intro k hk
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πh, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.1
          have hπh_uniq : ∀ k r, k ∉ S → Vh r k ≠ 0 → r = πh k := by
            intro k r hk hr
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πh, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.2 r hr
          refine ⟨Vh, Bh, πh, hh_eq, fun i j hC => hPresh i j (by simpa [hS_iff] using hC), ?_, ?_, ?_⟩
          · intro i j hi hj hEq
            by_contra hne
            have h1 := congrFun (congrFun hVh_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πh i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπh_nz i hi)) (hπh_nz j hj) h1
            · intro r _ hr
              have h0 : Vh r i = 0 := by by_contra h0'; exact hr (hπh_uniq i r hi h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πh i))).elim
          · intro i hi hInS
            exact hπh_nz i hi (hPresh (πh i) i (by simpa [hS_iff] using Iff.intro (fun _ => hi) (fun _ => hInS)))
          · intro b1 b2 i j hi hj
            rw [hh_eq, diagFactor_apply]
            by_cases hEq : i = πh j
            · subst hEq; simp
            · have h0 : Vh i j = 0 := by by_contra h0'; exact hEq (hπh_uniq j i hj h0')
              simp [hEq, h0])
    exact isPSDProductSum_of_block_decoupled_circuit ctx.ω.matrix ctx.hSep ρM.matrix ρM.positive
      (localCircuit word) S hPres UA_S UBM_S hOnS π hπ_inj hπ_out UA_out UB_out hOnOut
  · -- Purely monomial case: apply `localCircuit_block_decoupled_of_letters` with `S = ∅`!
    obtain ⟨UA_S, UBM_S, π, UA_out, UB_out, hPres, hOnS, hπ_inj, hπ_out, hOnOut⟩ :=
      localCircuit_block_decoupled_of_letters (∅ : Finset (Qubit × B)) word (by
        intro l hl
        have hM := hAllMono l hl
        cases l with
        | siteA g =>
          obtain ⟨Vg, Ag, hVg_u, hg_eq, hMono⟩ := hM
          choose πg hπg_nz hπg_uniq using hMono
          refine ⟨Vg, Ag, 1, πg, hg_eq, by simp, by simp, ?_, by simp, ?_⟩
          · intro i j _ _ hEq
            by_contra hne
            have h1 := congrFun (congrFun hVg_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πg i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπg_nz i)) (hπg_nz j) h1
            · intro r _ hr
              have h0 : Vg r i = 0 := by by_contra h0'; exact hr (hπg_uniq i r h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πg i))).elim
          · intro a1 a2 i j _ _
            rw [hg_eq, diagFactor_apply]
            by_cases hEq : i = πg j
            · subst hEq; simp
            · have h0 : Vg i j = 0 := by by_contra h0'; exact hEq (hπg_uniq j i h0')
              simp [hEq, h0]
        | siteB h =>
          obtain ⟨Vh, Bh, hVh_u, hh_eq, hMono⟩ := hM
          choose πh hπh_nz hπh_uniq using hMono
          refine ⟨Vh, Bh, πh, hh_eq, by simp, ?_, by simp, ?_⟩
          · intro i j _ _ hEq
            by_contra hne
            have h1 := congrFun (congrFun hVh_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πh i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπh_nz i)) (hπh_nz j) h1
            · intro r _ hr
              have h0 : Vh r i = 0 := by by_contra h0'; exact hr (hπh_uniq i r h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πh i))).elim
          · intro b1 b2 i j _ _
            rw [hh_eq, diagFactor_apply]
            by_cases hEq : i = πh j
            · subst hEq; simp
            · have h0 : Vh i j = 0 := by by_contra h0'; exact hEq (hπh_uniq j i h0')
              simp [hEq, h0])
    exact isPSDProductSum_of_block_decoupled_circuit ctx.ω.matrix ctx.hSep ρM.matrix ρM.positive
      (localCircuit word) ∅ hPres UA_S UBM_S hOnS π hπ_inj hπ_out UA_out UB_out hOnOut

theorem ctx_clock_diagonal_onesite_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      activeHeisenbergBlock g O a1 a2 i j = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      activeHeisenbergBlock h O b1 b2 i j = 0)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  by_cases hExA : ∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
      (k1 u v : Qubit × B),
      localLiftA g1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
      (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
      g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
      u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0
  · exact theorem_1B_onesided_sep ctx hFullB H hH_herm hH_diag hH_ne hKer hDiagA hDiagB word hWord ρM (Or.inl hExA)
  · by_cases hExB : ∃ (h1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (V1 : CMatrix (Qubit × B) (Qubit × B)) (B1 : (Qubit × B) → CMatrix Qubit Qubit)
        (k1 u v : Qubit × B),
        localLiftB h1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
        (∀ i, (B1 i)ᴴ * B1 i = 1 ∧ B1 i * (B1 i)ᴴ = 1) ∧
        h1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA B1 ∧
        u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0
    · -- Symmetric site `B` non-monomial case via `ctx.swap` + `isPSDProductSum_swap`!
      have hKer' : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
          (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := fun X =>
        (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
      have hDiagA' : ∀ g, localLiftA g ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
          (i j : Qubit × B), i ≠ j →
          activeHeisenbergBlock g O a1 a2 i j = 0 := by
        intro g hg; apply hDiagB g
        change swapWholeMatrix (localLiftA g) ∈ ctx.G at hg
        rwa [swapWholeMatrix_localLiftA] at hg
      have hDiagB' : ∀ h, localLiftB h ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
          (i j : Qubit × B), i ≠ j →
          activeHeisenbergBlock h O b1 b2 i j = 0 := by
        intro h hh; apply hDiagA h
        change swapWholeMatrix (localLiftB h) ∈ ctx.G at hh
        rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive] at hh
      let word' : List (LocalLetter B) := word.map LocalLetter.swap
      have hWord' : ∀ l ∈ word', l.toMatrix ∈ ctx.swap.G := by
        intro l hl
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        have h0 := hWord l0 hl0
        cases l0 with
        | siteA g =>
          change swapWholeMatrix (localLiftB g) ∈ ctx.G
          rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
        | siteB h =>
          change swapWholeMatrix (localLiftA h) ∈ ctx.G
          rwa [swapWholeMatrix_localLiftA]
      have hExA' : ∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
          (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
          (k1 u v : Qubit × B),
          localLiftA g1 ∈ ctx.swap.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
          (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
          g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
          u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0 := by
        obtain ⟨h1, V1, B1, k1, u, v, hh1, hrest⟩ := hExB
        refine ⟨h1, V1, B1, k1, u, v, ?_, hrest⟩
        change swapWholeMatrix (localLiftA h1) ∈ ctx.G
        rwa [swapWholeMatrix_localLiftA]
      have hSep' := theorem_1B_onesided_sep ctx.swap hFullA H hH_herm hH_diag hH_ne hKer'
        hDiagA' hDiagB' word' hWord' ρM (Or.inl hExA')
      have hSwapOut : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) =
          swapPathMatrix (partialTraceRight (localCircuit word' * (ctx.swap.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word')ᴴ)) := by
        have hCirc : localCircuit word' = swapWholeMatrix (localCircuit word) := (localCircuit_swap word).symm
        rw [hCirc]
        have hKr : ctx.swap.ω.matrix ⊗ₖ ρM.matrix = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρM.matrix) := rfl
        have hInner : swapWholeMatrix (localCircuit word) * (ctx.swap.ω.matrix ⊗ₖ ρM.matrix) *
            (swapWholeMatrix (localCircuit word))ᴴ =
            swapWholeMatrix (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) := by
          rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
        rw [hInner]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
      rw [hSwapOut]
      exact isPSDProductSum_swap hSep'
    · -- Neither site has any non-monomial letter: EVERY letter in `word` is monomial!
      refine theorem_1B_onesided_sep ctx hFullB H hH_herm hH_diag hH_ne hKer hDiagA hDiagB word hWord ρM (Or.inr ?_)
      intro l hl
      have hl_mem := hWord l hl
      cases l with
      | siteA g =>
        have hg_u := localLiftA_unitary_of_mem ctx g hl_mem
        obtain ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hAg, hg_eq⟩ :=
          diagonal_orbit_factorization g hg_u (hDiagA g hl_mem)
        refine ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hg_eq, fun k => ?_⟩
        have hEx : ∃ r : Qubit × B, Vg r k ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hVgL k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have h0 : ∑ r : Qubit × B, star (Vg r k) * Vg r k = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
          rw [h0] at h1; exact zero_ne_one h1
        obtain ⟨r, hr⟩ := hEx
        refine ⟨r, hr, fun r' hr' => ?_⟩
        by_contra hne
        exact hExA ⟨g, Vg, Ag, k, r, r', hl_mem, ⟨hVgL, hVgR⟩, hAg, hg_eq, Ne.symm hne, hr, hr'⟩
      | siteB h =>
        have hh_u := localLiftB_unitary_of_mem ctx h hl_mem
        obtain ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq⟩ :=
          diagonal_orbit_factorization h hh_u (hDiagB h hl_mem)
        refine ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hh_eq, fun k => ?_⟩
        have hEx : ∃ r : Qubit × B, Vh r k ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hVhL k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have h0 : ∑ r : Qubit × B, star (Vh r k) * Vh r k = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
          rw [h0] at h1; exact zero_ne_one h1
        obtain ⟨r, hr⟩ := hEx
        refine ⟨r, hr, fun r' hr' => ?_⟩
        by_contra hne
        exact hExB ⟨h, Vh, Bh, k, r, r', hl_mem, ⟨hVhL, hVhR⟩, hBh, hh_eq, Ne.symm hne, hr, hr'⟩



/-- Projecting a coupled clock tuple onto one order rectangle gives an
accessible slice in that rectangle's independent active span. -/
theorem coupledClockSlice_mem_matterClockSliceSubspace
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (S : (Qubit × Qubit) → CMatrix Qubit Qubit)
    (hS : S ∈ coupledClockSliceSubspace ctx) (a b : Qubit) :
    S (a,b) ∈ matterClockSliceSubspace ctx a b := by
  let π : ((Qubit × Qubit) → CMatrix Qubit Qubit) →ₗ[ℂ] CMatrix Qubit Qubit :=
    LinearMap.proj (a,b)
  have hL : coupledClockSliceSubspace ctx ≤ (matterClockSliceSubspace ctx a b).comap π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i,j⟩,rfl⟩
    change siteBSlice (clockedMatter ctx a b n) i j ∈ matterClockSliceSubspace ctx a b
    rw [clockedMatter, two_qubit_kronecker_pow, two_qubit_kronecker_pow,
      Matrix.conjTranspose_kronecker, siteB_slice_temporal_action, siteBSlice_spectator]
    simp only [siteBSlice_active]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n,x,y),rfl⟩)
  exact hL hS

/-- The arbitrary-depth PPT return of the diagonal one-site branch with
full clocked active slices at both sites. -/
theorem ctx_clock_diagonal_onesite_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt
    (ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM)

private theorem full_clock_span_of_cross_separation
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hSame : ∀ a, matterClockSliceSubspace ctx a a = ⊤)
    (hSeparate : ∀ a b : Qubit, a ≠ b → ∀ Y Z : CMatrix Qubit Qubit,
      ∃ S ∈ coupledClockSliceSubspace ctx, S (a,b) = Y ∧ S (b,a) = Z) :
    ∀ a b, matterClockSliceSubspace ctx a b = ⊤ := by
  intro a b
  by_cases e : a = b
  · subst b
    exact hSame a
  · apply top_unique
    intro Y _
    obtain ⟨S,hS,hY,_⟩ := hSeparate a b e Y 0
    rw [← hY]
    exact coupledClockSlice_mem_matterClockSliceSubspace ctx S hS a b

/-- The arbitrary-depth separability return for a strictly cross-order
phase, using the same-order spans and opposite-cut separation at both sites. -/
theorem ctx_clock_pure_cross_order_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hSameA : ∀ a, matterClockSliceSubspace ctx.swap a a = ⊤)
    (hSameB : ∀ a, matterClockSliceSubspace ctx a a = ⊤)
    (hSeparateA : ∀ a b : Qubit, a ≠ b → ∀ Y Z : CMatrix Qubit Qubit,
      ∃ S ∈ coupledClockSliceSubspace ctx.swap, S (a,b) = Y ∧ S (b,a) = Z)
    (hSeparateB : ∀ a b : Qubit, a ≠ b → ∀ Y Z : CMatrix Qubit Qubit,
      ∃ S ∈ coupledClockSliceSubspace ctx, S (a,b) = Y ∧ S (b,a) = Z)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  have hDiag (i : Qubit × B) := hCross i i rfl
  have hK (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
  refine ctx_clock_diagonal_onesite_sep ctx (full_clock_span_of_cross_separation ctx hSameB hSeparateB)
    (full_clock_span_of_cross_separation ctx.swap hSameA hSeparateA) H hH hDiag hNe hKer
    ?_ (ctx_clock_siteB_entrywise_diagonal_of_cross_separation ctx H hH hDiag hKer hCross hSameB
      hSeparateB) word hWord ρM
  intro g hg
  have hg' : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [← swapWholeMatrix_localLiftA,swapWholeMatrix_involutive]
  exact ctx_clock_siteB_entrywise_diagonal_of_cross_separation ctx.swap H hH hDiag hK hCross hSameA
    hSeparateA g hg'

/-- The arbitrary-depth diagonal one-site result at the literal GIE threshold. -/
theorem quantum_model_clock_diagonal_onesite_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_clock_diagonal_onesite_ppt ctx hFullB hFullA H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM


/-- With independent control of all four order rectangles, a phase
supported in more than one rectangle rules out every active one-site block. -/
theorem ctx_clock_siteB_diagonal_of_full_coupled_span
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ a b : Qubit, ∃ i j, (i.1,j.1) ≠ (a,b) ∧ H i j ≠ 0)
    (hFull : coupledClockSliceSubspace ctx = ⊤)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
    activeHeisenbergBlock g O u v i j = 0 := by
  let S (r : Qubit × Qubit) := if r = (j.1,i.1) then matUnit v u else 0
  have hS : S ∈ coupledClockSliceSubspace ctx := by rw [hFull]; trivial
  obtain ⟨d,z,he⟩ := ctx_clock_siteB_coupled_heisenberg_in_L ctx H hDiag hKer g hg S hS O
  obtain ⟨k,l,hkl,hn⟩ := hSupport i.1 j.1
  have hkl' : k ≠ l := fun h => hn (h ▸ hDiag k)
  have hrev : (l.1,k.1) ≠ (j.1,i.1) := fun h =>
    hkl (congrArg (Equiv.prodComm Qubit Qubit) h)
  have hz := congrFun (congrFun he k) l
  rw [coupled_heisenberg_entry, show S (l.1,k.1) = 0 by simp [S,hrev]] at hz
  simp only [clockHeisenbergSlice,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,
    Matrix.add_apply,Matrix.diagonal_apply_ne _ hkl',zero_add,Matrix.smul_apply,smul_eq_mul] at hz
  have hzero := (mul_eq_zero.mp hz.symm).resolve_right hn
  have hi := congrFun (congrFun he i) j
  rw [coupled_heisenberg_entry, show S (j.1,i.1) = matUnit v u by simp [S],
    clockHeisenbergSlice_matUnit] at hi
  simpa [hzero,hij] using hi

/-- The full coupled-span criterion closes every multi-rectangle phase at
arbitrary depth, including disjoint-pair phases meeting that support test. -/
theorem ctx_clock_full_coupled_multirectangle_sep
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ a b : Qubit, ∃ i j, (i.1,j.1) ≠ (a,b) ∧ H i j ≠ 0)
    (hFullA : coupledClockSliceSubspace ctx.swap = ⊤)
    (hFullB : coupledClockSliceSubspace ctx = ⊤)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  have hNe : H ≠ 0 := by
    obtain ⟨i,j,_,hn⟩ := hSupport 0 0
    intro h
    exact hn (by rw [h,Matrix.zero_apply])
  have hProjection (c : QuantumContext B) (hc : coupledClockSliceSubspace c = ⊤) (a b : Qubit) :
      matterClockSliceSubspace c a b = ⊤ := by
    apply top_unique
    intro Y _
    exact coupledClockSlice_mem_matterClockSliceSubspace c (fun _ => Y) (by rw [hc]; trivial) a b
  have hKer' (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
  refine ctx_clock_diagonal_onesite_sep ctx (hProjection ctx hFullB) (hProjection ctx.swap hFullA)
    H hH hDiag hNe hKer ?_
    (ctx_clock_siteB_diagonal_of_full_coupled_span ctx H hDiag hKer hSupport hFullB) word hWord ρM
  intro g hg
  have hg' : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [← swapWholeMatrix_localLiftA,swapWholeMatrix_involutive]
  exact ctx_clock_siteB_diagonal_of_full_coupled_span ctx.swap H hDiag hKer' hSupport hFullA g hg'

/-- A pure cross-order phase with the two clock criteria excludes a
positive GIE signal for an identified native output. -/
theorem quantum_model_clock_pure_cross_order_ppt_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hSameA : ∀ a, matterClockSliceSubspace ctx.swap a a = ⊤)
    (hSameB : ∀ a, matterClockSliceSubspace ctx a a = ⊤)
    (hSeparateA : ∀ a b : Qubit, a ≠ b → ∀ Y Z : CMatrix Qubit Qubit,
      ∃ S ∈ coupledClockSliceSubspace ctx.swap, S (a,b) = Y ∧ S (b,a) = Z)
    (hSeparateB : ∀ a b : Qubit, a ≠ b → ∀ Y Z : CMatrix Qubit Qubit,
      ∃ S ∈ coupledClockSliceSubspace ctx, S (a,b) = Y ∧ S (b,a) = Z)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hp : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
    rw [hOut]
    exact isPSDProductSum_ppt (ctx_clock_pure_cross_order_sep ctx H hH hNe hKer hCross
      hSameA hSameB hSeparateA hSeparateB word hWord ρM)
  exact ⟨hp,not_gie_of_ppt_return m hp⟩


/-- Common orthogonal mediator projectors give a separable return for
arbitrary words and coherent mediator inputs. Each letter acts by a
matter product on each projector, which is the same-axis condition
needed at the word endpoint. -/
theorem localCircuit_common_projectors_sep
    {B S : Type} [Fintype B] [DecidableEq B] [Fintype S]
    (P : S → CMatrix (Qubit × B) (Qubit × B))
    (hHerm : ∀ i, (P i)ᴴ = P i)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i, P i = 1)
    (ω : CMatrix Path Path) (hSep : IsPSDProductSum ω)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (word : List (LocalLetter B))
    (hLetters : ∀ l ∈ word, ∃ U V : S → CMatrix Qubit Qubit,
      l.toMatrix = ∑ i, (U i ⊗ₖ V i) ⊗ₖ P i) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ)) := by
  have hWord : ∃ U V : S → CMatrix Qubit Qubit,
      localCircuit word = ∑ i, (U i ⊗ₖ V i) ⊗ₖ P i := by
    induction word with
    | nil =>
      refine ⟨fun _ => 1,fun _ => 1,?_⟩
      simp only [localCircuit,Matrix.one_kronecker_one]
      have he : (∑ i, (1 : CMatrix Path Path) ⊗ₖ P i) =
          (1 : CMatrix Path Path) ⊗ₖ (∑ i, P i) := by
        ext i j
        simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
      rw [he,hSum,Matrix.one_kronecker_one]
    | cons l w ih =>
      obtain ⟨U,V,hUV⟩ := ih (fun g hg => hLetters g (List.mem_cons_of_mem _ hg))
      obtain ⟨A,C,hAC⟩ := hLetters l (List.mem_cons_self ..)
      refine ⟨fun i => U i * A i,fun i => V i * C i,?_⟩
      rw [localCircuit,hUV,hAC,Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum,Finset.sum_eq_single i]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,hOrth,if_pos rfl]
      · intro j _ hj
        rw [← Matrix.mul_kronecker_mul,hOrth,if_neg hj.symm,Matrix.kronecker_zero]
      · simp
  obtain ⟨U,V,hUV⟩ := hWord
  let N (i : S) := U i ⊗ₖ V i
  have hDecomp :
      partialTraceRight (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ) =
        ∑ i, (P i * ρ * P i).trace • (N i * ω * (N i)ᴴ) := by
    change localCircuit word = ∑ i, N i ⊗ₖ P i at hUV
    rw [hUV, Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.conjTranspose_kronecker,hHerm,← Matrix.mul_kronecker_mul]
    simp_rw [HeadlineShadowGQuantumB2R3.partialTraceRight_sum]
    have hTrace (A : CMatrix Path Path) (M : CMatrix (Qubit × B) (Qubit × B)) :
        partialTraceRight (A ⊗ₖ M) = M.trace • A := by
      ext p q
      simp [partialTraceRight,Matrix.kroneckerMap_apply,Matrix.trace,Matrix.smul_apply,
        smul_eq_mul,Finset.mul_sum,mul_comm]
    simp_rw [hTrace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      rw [Matrix.trace_mul_cycle,hOrth,if_neg hj,Matrix.zero_mul,Matrix.trace_zero,zero_smul]
    · simp
  rw [hDecomp]
  refine Finset.sum_induction _ IsPSDProductSum
    (fun _ _ hx hy => isPSDProductSum_add hx hy) isPSDProductSum_zero fun i _ => ?_
  have hPos : (P i * ρ * P i).PosSemidef := by
    simpa only [hHerm] using hρ.mul_mul_conjTranspose_same (P i)
  have htr : 0 ≤ (P i * ρ * P i).trace := by
    apply Finset.sum_nonneg
    intro j _
    exact hPos.diag_nonneg
  have h := Complex.nonneg_iff.mp htr
  have hReal : (P i * ρ * P i).trace = (((P i * ρ * P i).trace.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using h.2.symm)
  rw [hReal]
  change IsPSDProductSum ((P i * ρ * P i).trace.re • (N i * ω * (N i)ᴴ))
  exact isPSDProductSum_smul h.1 (isPSDProductSum_conj_local (U i) (V i) hSep)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
