import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

open FrozenCarrier Semantics
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

private theorem unitary_conj_sq {M : Type*} [Fintype M] [DecidableEq M]
    (U K : CMatrix M M) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hK : K * K = 1) :
    (U * K * Uᴴ) * (U * K * Uᴴ) = 1 := by
  calc
    _ = U * (K * ((Uᴴ * U) * K)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUl, one_mul, hK, mul_one, hUr]

private theorem scaled_involution_affine_sign {M : Type*} [Fintype M] [DecidableEq M]
    (K : CMatrix M M) (hK : K * K = 1)
    (hNonscalar : ∀ z : ℂ, K ≠ z • 1) (a b : ℂ) (hb : b ≠ 0)
    (hSq : (a • (1 : CMatrix M M) + b • K) * (a • 1 + b • K) = 1) :
    a = 0 ∧ (b = 1 ∨ b = -1) := by
  have hEq : (a * a + b * b) • (1 : CMatrix M M) + (a * b + b * a) • K = 1 := by
    calc
      _ = (a • (1 : CMatrix M M) + b • K) * (a • 1 + b • K) := by
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hK]
        module
      _ = 1 := hSq
  have hab : a * b + b * a = 0 := by
    by_contra hne
    have hlin : (a * b + b * a) • K = (1 - (a * a + b * b)) • (1 : CMatrix M M) := by
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
      exact hEq
    have h := congrArg (fun X : CMatrix M M => (a * b + b * a)⁻¹ • X) hlin
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
    exact hNonscalar _ h
  have ha : a = 0 := by
    rw [mul_comm b a, ← two_mul] at hab
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left (by norm_num))).resolve_right hb
  have h1 : (b * b) • (1 : CMatrix M M) = 1 := by simpa [ha, hab] using hEq
  have hNE : Nonempty M := by
    by_contra h
    haveI : IsEmpty M := not_nonempty_iff.mp h
    exact hNonscalar 0 (Subsingleton.elim _ _)
  let i := hNE.some
  have hbb : b * b = 1 := by
    simpa using congrFun (congrFun h1 i) i
  exact ⟨ha, (sq_eq_one_iff.mp (by simpa only [sq] using hbb))⟩

/-- A diagonal involution cannot have scalar anticommutator with a matrix
whose support contains a triangle. -/
private theorem diagonal_involution_scalar_anticomm_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G T : CMatrix M M) (hTdiag : ∀ i j, i ≠ j → T i j = 0) (hT : T * T = 1)
    (a b c : M) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hGab : G a b ≠ 0) (hGbc : G b c ≠ 0) (hGca : G c a ≠ 0)
    (z : ℂ) (hAnti : G * T + T * G = z • 1) : False := by
  let d : M → ℂ := fun i => T i i
  have hd : T = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [d]
    · simp [hij, hTdiag _ _ hij]
  have hEdge : ∀ i j, i ≠ j → G i j ≠ 0 → d i + d j = 0 := by
    intro i j hij hG
    have h := congrFun (congrFun hAnti i) j
    rw [hd] at h
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] at h
    have hm : (d i + d j) * G i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp hm).resolve_right hG
  have ha : d a = 0 := by
    linear_combination (hEdge a b hab hGab + hEdge c a hca hGca - hEdge b c hbc hGbc) / 2
  rw [hd, Matrix.diagonal_mul_diagonal] at hT
  have h := congrFun (congrFun hT a) a
  simp [ha] at h

private theorem involution_conj_affine {M : Type*} [Fintype M] [DecidableEq M]
    (G K U : CMatrix M M) (hG : G * G = 1) (hK : K * K = 1) (hKh : Kᴴ = K)
    (hNs : ∀ z : ℂ, G ≠ z • 1)
    (x y : ℂ) (hy : y ≠ 0) (hU : U = x • 1 + y • G)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (hUK : U * K = s • (K * U)) :
    K * G * K = s • G := by
  have hKU : K * U * K = s • U := by
    rw [Matrix.mul_assoc, hUK, Matrix.mul_smul, ← Matrix.mul_assoc, hK, one_mul]
  have hScaled : y • (K * G * K) = ((s - 1) * x) • 1 + (s * y) • G := by
    rw [hU] at hKU
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      smul_add, mul_one, hK] at hKU
    rw [show ((s - 1) * x) • (1 : CMatrix M M) + (s * y) • G =
      (s * x) • 1 + (s * y) • G - x • 1 by module, ← hKU]
    abel
  have hConj : K * G * K = (y⁻¹ * ((s - 1) * x)) • 1 + s • G := by
    have h := congrArg (fun X : CMatrix M M => y⁻¹ • X) hScaled
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hy, one_smul,
      mul_left_comm y⁻¹ s y, mul_one] using h
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hSq := unitary_conj_sq K G (by rw [hKh, hK]) (by rw [hKh, hK]) hG
  rw [hKh, hConj] at hSq
  obtain ⟨h0, _⟩ := scaled_involution_affine_sign G hG hNs _ s hsne hSq
  simpa only [h0, zero_smul, zero_add] using hConj

/-- The two non-diagonal row Grams force a commuting or anticommuting
involution, even when their scalar terms are nonzero. -/
private theorem triangle_beta_two_nondiag_normalized_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G K U Q : CMatrix M M) (hG : G * G = 1)
    (hK : K * K = 1) (hKh : Kᴴ = K) (hKNs : ∀ z : ℂ, K ≠ z • 1)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hQl : Qᴴ * Q = 1) (hQr : Q * Qᴴ = 1)
    (x y a b c d : ℂ) (hy : y ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hU : U = x • 1 + y • G) (hQ : Q = a • 1 + b • K)
    (hRow : U * Q * Uᴴ = c • 1 + d • K)
    (i j k : M) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hGij : G i j ≠ 0) (hGjk : G j k ≠ 0) (hGki : G k i ≠ 0)
    (hDiag : ∀ p q, p ≠ q → (Q * G * Qᴴ) p q = 0) : False := by
  have hGNs : ∀ z : ℂ, G ≠ z • 1 := by
    intro z h
    exact hGij (by simp [h, Matrix.one_apply_ne hij])
  have hScaled : b • (U * K * Uᴴ) = (c - a) • 1 + d • K := by
    rw [hQ, Matrix.mul_add, Matrix.add_mul] at hRow
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUr] at hRow
    rw [sub_smul, sub_add_eq_add_sub, ← hRow, add_sub_cancel_left]
  let s : ℂ := b⁻¹ * d
  have hConj : U * K * Uᴴ = (b⁻¹ * (c - a)) • 1 + s • K := by
    have h := congrArg (fun X : CMatrix M M => b⁻¹ • X) hScaled
    simpa only [s, smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul] using h
  have hSq := unitary_conj_sq U K hUl hUr hK
  rw [hConj] at hSq
  obtain ⟨hs0, hs⟩ :=
    scaled_involution_affine_sign K hK hKNs _ s (mul_ne_zero (inv_ne_zero hb) hd) hSq
  have hUK : U * K = s • (K * U) := by
    have h := congrArg (fun X : CMatrix M M => X * U) hConj
    simpa only [hs0, zero_smul, zero_add, Matrix.mul_assoc, hUl, mul_one, Matrix.smul_mul] using h
  have hKGK := involution_conj_affine G K U hG hK hKh hGNs x y hy hU s hs hUK
  rcases hs with hplus | hminus
  · have hKG : K * G = G * K := by
      have h := congrArg (fun X : CMatrix M M => X * K) hKGK
      simpa only [hplus, one_smul, Matrix.mul_assoc, hK, mul_one] using h
    have hQG : Q * G = G * Q := by
      simp only [hQ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one,
        one_mul, hKG]
    exact hGij (by simpa only [hQG, Matrix.mul_assoc, hQr, mul_one] using hDiag i j hij)
  · have hKG : K * G = -(G * K) := by
      have h := congrArg (fun X : CMatrix M M => X * K) hKGK
      simpa only [hminus, neg_one_smul, Matrix.neg_mul, Matrix.mul_assoc, hK, mul_one] using h
    have hQadj : Qᴴ = star a • 1 + star b • K := by
      simp only [hQ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hKh]
    have hLeft : G * (Q * G * Qᴴ) =
        (a * star a - b * star b) • (1 : CMatrix M M) +
        (a * star b - b * star a) • K := by
      have h : G * (Q * G) = a • (1 : CMatrix M M) - b • K := by
        rw [hQ]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
          hG, hKG, Matrix.mul_neg, ← Matrix.mul_assoc G G K, one_mul, smul_neg, sub_eq_add_neg]
      rw [← Matrix.mul_assoc, h, hQadj]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, hK]
      module
    have hRight : (Q * G * Qᴴ) * G =
        (a * star a - b * star b) • (1 : CMatrix M M) +
        (b * star a - a * star b) • K := by
      have h : G * (Qᴴ * G) = star a • (1 : CMatrix M M) - star b • K := by
        rw [hQadj]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
          hG, hKG, Matrix.mul_neg, ← Matrix.mul_assoc G G K, one_mul, smul_neg, sub_eq_add_neg]
      rw [Matrix.mul_assoc Q G Qᴴ, Matrix.mul_assoc Q (G * Qᴴ) G, Matrix.mul_assoc G Qᴴ G, h, hQ]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, hK]
      module
    apply diagonal_involution_scalar_anticomm_false G _ hDiag (unitary_conj_sq Q G hQl hQr hG)
      i j k hij hjk hki hGij hGjk hGki (2 * (a * star a - b * star b))
    rw [hLeft, hRight]
    module

private theorem norm_scale_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (r : ℝ) (hr : r ≠ 0)
    (hA : Aᴴ * A = ((r : ℂ) * (r : ℂ)) • 1) :
    (((r : ℂ)⁻¹) • A)ᴴ * (((r : ℂ)⁻¹) • A) = 1 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul]
  have h : (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ))) = 1 := by field_simp
  rw [h, one_smul]

private theorem unitary_product_left {M : Type*} [Fintype M] [DecidableEq M]
    (A B : CMatrix M M) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hA, one_mul, hB]

private theorem scalar_gram_reverse {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (z : ℂ) (hz : z ≠ 0) (hA : Aᴴ * A = z • 1) :
    A * Aᴴ = z • 1 := by
  have h : (z⁻¹ • Aᴴ) * A = 1 := by rw [Matrix.smul_mul, hA, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h' := congrArg (fun X : CMatrix M M => z • X) (mul_eq_one_comm.mp h)
  simpa only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul] using h'

private theorem beta_normalized_blocks {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r * r + s * s = 1)
    (hA : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((r : ℂ) * (r : ℂ)) • 1) :
    ∃ V U Q : CMatrix M M, Vᴴ * V = 1 ∧ Uᴴ * U = 1 ∧ Qᴴ * Q = 1 ∧
      gBlk g 0 0 = (r : ℂ) • V ∧ gBlk g 0 1 = (s : ℂ) • (V * Qᴴ) ∧
      gBlk g 1 0 = (s : ℂ) • (V * U) ∧ gBlk g 1 1 = (-(r : ℂ)) • (V * U * Qᴴ) := by
  let A := gBlk g 0 0
  let B := gBlk g 0 1
  let C := gBlk g 1 0
  let D := gBlk g 1 1
  have hrr : (r : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hr)
  have hss : (s : ℂ) * (s : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast hs)
  have hsum : (r : ℂ) * (r : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hrs
  have hA' : A * Aᴴ = ((r : ℂ) * (r : ℂ)) • 1 := scalar_gram_reverse _ _ hrr hA
  have hAC : Aᴴ * A + Cᴴ * C = 1 := by
    simpa [A, C, Fin.sum_univ_two] using gBlk_col_gram_sum g hg 0 0
  have hg' : (gᴴ)ᴴ * gᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hg
  have hAB : A * Aᴴ + B * Bᴴ = 1 := by
    simpa only [A, B, Fin.sum_univ_two, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ite_true] using gBlk_col_gram_sum gᴴ hg' 0 0
  have hC : Cᴴ * C = ((s : ℂ) * (s : ℂ)) • 1 := by
    rw [hA] at hAC
    apply add_left_cancel (a := ((r : ℂ) * (r : ℂ)) • 1)
    rw [hAC, ← add_smul, hsum, one_smul]
  have hB' : B * Bᴴ = ((s : ℂ) * (s : ℂ)) • 1 := by
    rw [hA'] at hAB
    apply add_left_cancel (a := ((r : ℂ) * (r : ℂ)) • 1)
    rw [hAB, ← add_smul, hsum, one_smul]
  have hB : Bᴴ * B = ((s : ℂ) * (s : ℂ)) • 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using scalar_gram_reverse Bᴴ _ hss
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hB')
  let V := (r : ℂ)⁻¹ • A
  let E := (s : ℂ)⁻¹ • C
  let F := (s : ℂ)⁻¹ • B
  have hV : Vᴴ * V = 1 := norm_scale_unitary A r hr hA
  have hE := norm_scale_unitary C s hs hC
  have hF := norm_scale_unitary B s hs hB
  let U := Vᴴ * E
  let Q := Fᴴ * V
  have hVr := mul_eq_one_comm.mp hV
  have hFr := mul_eq_one_comm.mp hF
  have hU : Uᴴ * U = 1 := unitary_product_left Vᴴ E
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hVr) hE
  have hQ : Qᴴ * Q = 1 := unitary_product_left Fᴴ V
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hFr) hV
  have hVB : V * Qᴴ = F := by
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hVr, one_mul]
  have hVC : V * U = E := by rw [show U = Vᴴ * E from rfl, ← Matrix.mul_assoc, hVr, one_mul]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hAV : A = (r : ℂ) • V := by simp only [V, smul_smul, mul_inv_cancel₀ hrC, one_smul]
  have hBV : B = (s : ℂ) • (V * Qᴴ) := by
    simp only [hVB, F, smul_smul, mul_inv_cancel₀ hsC, one_smul]
  have hCV : C = (s : ℂ) • (V * U) := by
    simp only [hVC, E, smul_smul, mul_inv_cancel₀ hsC, one_smul]
  have hCross : Aᴴ * B + Cᴴ * D = 0 := by
    simpa [A, B, C, D, Fin.sum_univ_two] using gBlk_col_gram_sum g hg 0 1
  have hCU : (V * U)ᴴ * D = (-(r : ℂ)) • Qᴴ := by
    rw [hAV, hBV, hCV] at hCross
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc Vᴴ V, hV, one_mul] at hCross
    have hEq := congrArg (fun X : CMatrix M M => (s : ℂ)⁻¹ • X) hCross
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hsC, one_smul, smul_zero,
      ← mul_assoc ((s : ℂ)⁻¹) (s : ℂ) (r : ℂ), one_mul] at hEq
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_right hEq
  have hVUr : (V * U) * (V * U)ᴴ = 1 := mul_eq_one_comm.mp (unitary_product_left V U hV hU)
  have hDV : D = (-(r : ℂ)) • (V * U * Qᴴ) := by
    have h := congrArg (fun X : CMatrix M M => (V * U) * X) hCU
    simpa only [← Matrix.mul_assoc (V * U) (V * U)ᴴ D, hVUr, one_mul, Matrix.mul_smul] using h
  exact ⟨V, U, Q, hV, hU, hQ, hAV, hBV, hCV, hDV⟩

/-- On a connected graph with a triangle, diagonal conjugated involution and
two non-diagonal row Grams are incompatible for an active beta gate. -/
theorem nonbipartite_shifted_beta_diagW_two_nondiag_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d₀ : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d₀ + γ • H) * F.W) i j = 0)
    (hCol : InStrictB2L H ((gBlk g 0 0)ᴴ * gBlk g 1 0))
    (hRow0 : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow1 : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hND0 : ∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0)
    (hND1 : ∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) : False := by
  let G := Matrix.diagonal d₀ + γ • H
  let t := ‖F.u0p 0‖ ^ 2
  have htprod : 0 < t * (1 - t) :=
    (beta_adj_grams_unitary_scaled G hG hGsq g hgl (mul_eq_one_comm.mp hgl) F hIP hBeta).1
  have ht : 0 < t := by
    have h := sq_nonneg ‖F.u0p 0‖
    change 0 ≤ t at h
    by_contra! hle
    have hz : t = 0 := le_antisymm hle h
    simp [hz] at htprod
  have ht' : 0 < 1 - t := pos_of_mul_pos_right htprod (le_of_lt ht)
  let r := Real.sqrt t
  let s := Real.sqrt (1 - t)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  have hrr : r * r = t := Real.mul_self_sqrt (le_of_lt ht)
  have hss : s * s = 1 - t := Real.mul_self_sqrt (le_of_lt ht')
  have hNorm (u : ℂ) : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hA : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((r : ℂ) * (r : ℂ)) • 1 := by
    have hrC : (r : ℂ) * (r : ℂ) = (t : ℂ) := by exact_mod_cast hrr
    rw [(activeSliceFormGen_col_grams G hG hGsq g F 0 0).1, hNorm, hNorm,
      ← hBeta, ← smul_add, invSectorP_sum G, hrC]
  obtain ⟨V, U, Q, hV, hU, hQ, hA0, hB0, hC0, hD0⟩ :=
    beta_normalized_blocks g hgl r s hr hs (by linarith) hA
  have hVr := mul_eq_one_comm.mp hV
  have hUr := mul_eq_one_comm.mp hU
  have hQr := mul_eq_one_comm.mp hQ
  let z : ℂ := (r : ℂ) * (s : ℂ)
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hs)
  have hCol0Eq : (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • U := by
    rw [hA0, hC0]
    simp only [z, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_comm]
  have hCol1Eq : (gBlk g 0 1)ᴴ * gBlk g 1 1 = (-z) • (Q * U * Qᴴ) := by
    rw [hB0, hD0]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, z, neg_mul]
  have hRow0Eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • (V * Q * Vᴴ) := by
    rw [hA0, hB0]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, z, mul_comm]
  have hRow1Eq : gBlk g 1 0 * (gBlk g 1 1)ᴴ = (-z) • (V * (U * Q * Uᴴ) * Vᴴ) := by
    rw [hC0, hD0]
    simp only [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, z, neg_mul]
  have hAffine (X : CMatrix M M) (q : ℂ) (hq : q ≠ 0) (hX : Xᴴ * X = 1)
      (hXL : InStrictB2L H (q • X)) (hND : ∃ i j, i ≠ j ∧ (q • X) i j ≠ 0) :
      ∃ x y : ℂ, y ≠ 0 ∧ X = x • 1 + y • G := by
    have hL := inStrictB2L_smul q⁻¹ hXL
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at hL
    rcases hL with ⟨δ, α, hEq⟩
    rcases nonbipartite_shifted_unitary_in_L_dichotomy H hH hDiag hConn a b c hab hbc hca
      d₀ γ hγ hG hGsq X hX δ α hEq with ⟨_, hd⟩ | ⟨hα, x, hx, _, _⟩
    · obtain ⟨i, j, hij, hne⟩ := hND
      simp [hd, Matrix.diagonal_apply_ne _ hij] at hne
    · change X = (α / γ) • G + x • 1 at hx
      exact ⟨x, α / γ, div_ne_zero hα hγ, by rw [add_comm]; exact hx⟩
  have hNDCol : ∃ i j, i ≠ j ∧ ((gBlk g 0 0)ᴴ * gBlk g 1 0) i j ≠ 0 := by
    by_contra! hZero
    apply hActive
    intro e f i j hij
    have hGramB : (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 - ((r : ℂ) * (r : ℂ)) • 1 := by
      have h := gBlk_col_gram_sum g hgl 0 0
      simp only [Fin.sum_univ_two, ite_true] at h
      rw [hA] at h
      exact eq_sub_of_add_eq' h
    fin_cases e <;> fin_cases f
    · simp [hA, Matrix.one_apply_ne hij]
    · exact hZero i j hij
    · have ho := hZero j i hij.symm
      have hstar := congrArg star ho
      simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using hstar
    · simp [hGramB, Matrix.one_apply_ne hij]
  rw [hCol0Eq] at hCol hNDCol
  rw [hRow0Eq] at hRow0 hND0
  rw [hRow1Eq] at hRow1 hND1
  obtain ⟨x, y, hy, hUeq⟩ := hAffine U z hz hU hCol hNDCol
  have hVQ : (V * Q * Vᴴ)ᴴ * (V * Q * Vᴴ) = 1 :=
    unitary_product_left (V * Q) Vᴴ (unitary_product_left V Q hV hQ)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hVr)
  have hUQ : (U * Q * Uᴴ)ᴴ * (U * Q * Uᴴ) = 1 :=
    unitary_product_left (U * Q) Uᴴ (unitary_product_left U Q hU hQ)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hUr)
  have hVUQ : (V * (U * Q * Uᴴ) * Vᴴ)ᴴ * (V * (U * Q * Uᴴ) * Vᴴ) = 1 :=
    unitary_product_left (V * (U * Q * Uᴴ)) Vᴴ (unitary_product_left V _ hV hUQ)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hVr)
  obtain ⟨x₀, y₀, hy₀, hQeq⟩ := hAffine _ z hz hVQ hRow0 hND0
  obtain ⟨x₁, y₁, hy₁, hR1eq⟩ := hAffine _ (-z) (neg_ne_zero.mpr hz) hVUQ hRow1 hND1
  let K := Vᴴ * G * V
  have hpull (X : CMatrix M M) (μ ν : ℂ)
      (hX : V * X * Vᴴ = μ • 1 + ν • G) : X = μ • 1 + ν • K := by
    have h := congrArg (fun W : CMatrix M M => Vᴴ * W * V) hX
    simpa only [K, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, hV, one_mul, ← Matrix.mul_assoc Vᴴ V] using h
  have hKsq : K * K = 1 := by
    simpa only [K, Matrix.conjTranspose_conjTranspose] using unitary_conj_sq Vᴴ G
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hVr)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hV) hGsq
  have hGstar : Gᴴ = G := hG.eq
  have hKh : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGstar, Matrix.mul_assoc]
  have hEdge (i j : M) (hij : H i j ≠ 0) : i ≠ j ∧ G i j ≠ 0 := by
    have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
    exact ⟨hne, by simpa [G, Matrix.diagonal_apply_ne _ hne] using mul_ne_zero hγ hij⟩
  obtain ⟨hab', habG⟩ := hEdge a b hab
  obtain ⟨hbc', hbcG⟩ := hEdge b c hbc
  obtain ⟨hca', hcaG⟩ := hEdge c a hca
  have hKNs (μ : ℂ) (hμ : K = μ • 1) : False := by
    have h : V * K * Vᴴ = G := by
      simp only [K, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hVr, one_mul, mul_one]
    have he : G = μ • 1 := by rw [← h, hμ, Matrix.mul_smul, mul_one, Matrix.smul_mul, hVr]
    exact habG (by simp [he, Matrix.one_apply_ne hab'])
  have hCol1Diag (i j : M) (hij : i ≠ j) :
      ((gBlk g 0 1)ᴴ * gBlk g 1 1) i j = 0 := by
    have hP (k : Qubit) : (F.Wᴴ * invSectorP G k * F.W) i j = 0 := by
      have hW : (F.Wᴴ * G * F.W) i j = 0 := hWdiag i j hij
      fin_cases k <;>
        simp [invSectorP, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          F.hW_l, Matrix.one_apply_ne hij, hW]
    rw [(activeSliceFormGen_col_grams G hG hGsq g F 1 0).2]
    simp only [Matrix.add_apply, Matrix.smul_apply, hP, smul_zero, add_zero]
  have hQDiag (i j : M) (hij : i ≠ j) : (Q * G * Qᴴ) i j = 0 := by
    have h := hCol1Diag i j hij
    rw [hCol1Eq, Matrix.smul_apply, smul_eq_mul] at h
    have h' := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hz)
    rw [hUeq, Matrix.mul_add, Matrix.add_mul] at h'
    simp only [Matrix.mul_smul, mul_one, Matrix.smul_mul, hQr, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add] at h'
    exact (mul_eq_zero.mp h').resolve_left hy
  exact triangle_beta_two_nondiag_normalized_false G K U Q hGsq hKsq hKh hKNs
    hU hUr hQ hQr x y x₀ y₀ x₁ y₁ hy hy₀ hy₁ hUeq (hpull _ _ _ hQeq) (hpull _ _ _ hR1eq)
    a b c hab' hbc' hca' habG hbcG hcaG hQDiag

/-- Discharges the two-nondiagonal-row beta guard at site A using the
literal rank-two Type-I matter probes and group closure under adjoints. -/
theorem ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d₀ : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B₀ B₁ : CMatrix Qubit Qubit)
    (hIndep : ∀ z₀ z₁ : ℂ, z₀ • B₀ + z₁ • B₁ = 0 → z₀ = 0 ∧ z₁ = 0)
    (hω : ∀ a₁ b₁ a₂ b₂ : Qubit, ctx.ω.matrix (a₁, b₁) (a₂, b₂) =
      if a₁ = a₂ then (if a₁ = 0 then B₀ b₁ b₂ else B₁ b₁ b₂) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d₀ + γ • H) * F.W) i j = 0)
    (hND0 : ∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0)
    (hND1 : ∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) : False := by
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  have hCol := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B₀ B₁ hIndep hω g hg 1 0).1
  obtain ⟨hRow0, hRow1⟩ :=
    localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B₀ B₁ hIndep hω g hg 1 0
  exact nonbipartite_shifted_beta_diagW_two_nondiag_false H hH hDiag hConn a b c hab hbc hca
    d₀ γ hγ hG hGsq g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) hActive F hIP hBeta
    hWdiag hCol hRow0 hRow1 hND0 hND1

/-- Discharges the two-nondiagonal-row beta guard at site B using the
literal rank-two Type-I matter probes and group closure under adjoints. -/
theorem ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d₀ : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (A₀ A₁ : CMatrix Qubit Qubit)
    (hIndep : ∀ z₀ z₁ : ℂ, z₀ • A₀ + z₁ • A₁ = 0 → z₀ = 0 ∧ z₁ = 0)
    (hω : ∀ a₁ b₁ a₂ b₂ : Qubit, ctx.ω.matrix (a₁, b₁) (a₂, b₂) =
      if b₁ = b₂ then (if b₁ = 0 then A₀ a₁ a₂ else A₁ a₁ a₂) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d₀ + γ • H) * F.W) i j = 0)
    (hND0 : ∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0)
    (hND1 : ∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) : False := by
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  have hCol := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A₀ A₁ hIndep hω g hg 1 0).1
  obtain ⟨hRow0, hRow1⟩ :=
    localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A₀ A₁ hIndep hω g hg 1 0
  exact nonbipartite_shifted_beta_diagW_two_nondiag_false H hH hDiag hConn a b c hab hbc hca
    d₀ γ hγ hG hGsq g (localLiftB_unitary_left g (ctx.hG_unit _ hg).1) hActive F hIP hBeta
    hWdiag hCol hRow0 hRow1 hND0 hND1

/-- A single matrix-unit input tests the cross-component population entry
of every group word. -/
theorem ctx_strictB2_population_cross_component_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (k i j : Qubit × B) (hSep : compOf H hH i ≠ compOf H hH j) :
    compressedEffect ctx.ω.matrix W k i j = 0 := by
  let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single j i 1
  have hne : j ≠ i := fun h => hSep (congrArg (compOf H hH) h.symm)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKern X).mpr
    constructor
    · intro d
      have h : ¬ (j = d ∧ i = d) := fun ⟨hj, hi⟩ => hne (hj.trans hi.symm)
      simp [X, h]
    · simpa [X, Matrix.trace_mul_single] using H_eq_zero_across_comp H hH hSep
  simpa [X, Matrix.trace_mul_single] using (ctx.hAnn W hW X hX).2 k

/-- For a gate that factors across matter and mediator, each mediator
output row has support in at most one input component. -/
theorem ctx_strictB2_product_mediator_row_component_support
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (V : CMatrix (Qubit × B) (Qubit × B)) (hW : U ⊗ₖ V ∈ ctx.G)
    (k i j : Qubit × B) (hi : V k i ≠ 0) (hj : V k j ≠ 0) :
    compOf H hH i = compOf H hH j := by
  by_contra hSep
  have hEntry := ctx_strictB2_population_cross_component_zero ctx H hH hKern _ hW k i j hSep
  let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single j i 1
  have hTrace : Matrix.trace (compressedEffect ctx.ω.matrix (U ⊗ₖ V) k * X) = 0 := by
    simpa [X, Matrix.trace_mul_single] using hEntry
  rw [compressedEffect_trace_eq_diag_sum, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hTrace
  have hTraceU : Matrix.trace (U * ctx.ω.matrix * Uᴴ) = 1 := by
    rw [Matrix.trace_mul_comm (U * ctx.ω.matrix) Uᴴ, ← Matrix.mul_assoc, hU, one_mul]
    exact ctx.ω.trace_one
  simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at hTrace
  change Matrix.trace (U * ctx.ω.matrix * Uᴴ) * (V * X * Vᴴ) k k = 0 at hTrace
  rw [hTraceU, one_mul] at hTrace
  have hTerm : (V * X * Vᴴ) k k = V k j * star (V k i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [X, Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro m _ hm
      rw [show X = Matrix.single j i (1 : ℂ) from rfl, Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) j i k m hm V, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  rw [hTerm] at hTrace
  exact (mul_ne_zero hj (star_ne_zero.mpr hi)) hTrace

private theorem split_corners_vanish
    {M : Type*} [Fintype M] [DecidableEq M]
    {H G P N X Y : CMatrix M M}
    (hP : P * P = P) (hN : N * N = N) (hPN : P * N = 0) (hNP : N * P = 0)
    (hGP : G * P = P * G) (hGN : G * N = N * G)
    (e : ℂ) (hG : G = e • (P - N))
    (hAntiL : ∀ Z, InStrictB2L H Z → G * Z + Z * G = 0 → Z = 0)
    (z₀ z₁ : ℂ) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hL : InStrictB2L H (z₀ • (P * X * N) + z₁ • (N * Y * P))) :
    P * X * N = 0 ∧ N * Y * P = 0 := by
  have hGp : G * P = e • P := by
    rw [hG, Matrix.smul_mul, Matrix.sub_mul, hP, hNP, sub_zero]
  have hGn : G * N = (-e) • N := by
    rw [hG, Matrix.smul_mul, Matrix.sub_mul, hPN, hN, zero_sub, smul_neg, neg_smul]
  have hAnti (A : CMatrix M M) : G * (P * A * N) + (P * A * N) * G = 0 := by
    calc
      _ = (G * P) * A * N + P * A * (N * G) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [hGp, ← hGN, hGn]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, neg_smul, add_neg_cancel]
  have hAnti' (A : CMatrix M M) : G * (N * A * P) + (N * A * P) * G = 0 := by
    calc
      _ = (G * N) * A * P + N * A * (P * G) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [hGn, ← hGP, hGp]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, neg_smul, neg_add_cancel]
  have hZ := hAntiL _ hL (by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show z₀ • (G * (P * X * N)) + z₁ • (G * (N * Y * P)) +
        (z₀ • ((P * X * N) * G) + z₁ • ((N * Y * P) * G)) =
        z₀ • (G * (P * X * N) + (P * X * N) * G) +
        z₁ • (G * (N * Y * P) + (N * Y * P) * G) by module, hAnti X, hAnti' Y]
    simp)
  constructor
  · have h := congrArg (fun A : CMatrix M M => P * A * N) hZ
    have hh : z₀ • (P * X * N) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc (P * X) N N, hN, hP, hPN, Matrix.zero_mul, smul_zero, add_zero, Matrix.mul_zero] using
        (show P * (z₀ • (P * X * N) + z₁ • (N * Y * P)) * N = P * 0 * N from h)
    exact (smul_eq_zero.mp hh).resolve_left hz₀
  · have h := congrArg (fun A : CMatrix M M => N * A * P) hZ
    have hh : z₁ • (N * Y * P) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc (N * Y) P P, hP, hN, hNP, Matrix.zero_mul, smul_zero, zero_add, Matrix.mul_zero] using
        (show N * (z₀ • (P * X * N) + z₁ • (N * Y * P)) * P = N * 0 * P from h)
    exact (smul_eq_zero.mp hh).resolve_left hz₁

private theorem conj_pull_commutes
    {M : Type*} [Fintype M] [DecidableEq M]
    (T G X : CMatrix M M) (hTr : T * Tᴴ = 1)
    (e : ℂ) (he : e ≠ 0) (hTG : T * G * Tᴴ = e • G)
    (h : G * (Tᴴ * X * T) = (Tᴴ * X * T) * G) :
    G * X = X * G := by
  have h' := congrArg (fun A : CMatrix M M => T * A * Tᴴ) h
  have heq : (T * G * Tᴴ) * X = X * (T * G * Tᴴ) := by
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc T Tᴴ, hTr, one_mul, mul_one] using h'
  rw [hTG, Matrix.smul_mul, Matrix.mul_smul] at heq
  have h0 : e • (G * X - X * G) = 0 := by rw [smul_sub, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left he)

private theorem commute_of_zero_corners
    {M : Type*} [Fintype M] [DecidableEq M]
    (G P N X : CMatrix M M) (hSum : P + N = 1)
    (e : ℂ) (hG : G = e • (P - N))
    (h₀ : P * X * N = 0) (h₁ : N * X * P = 0) :
    G * X = X * G := by
  have hx₀ : P * X = P * X * P := by
    conv_lhs => rw [← mul_one (P * X), ← hSum, mul_add, h₀, add_zero]
  have hx₁ : X * P = P * X * P := by
    conv_lhs => rw [← one_mul (X * P), ← hSum, add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, add_zero]
  have hy₀ : N * X = N * X * N := by
    conv_lhs => rw [← mul_one (N * X), ← hSum, mul_add, h₁, zero_add]
  have hy₁ : X * N = N * X * N := by
    conv_lhs => rw [← one_mul (X * N), ← hSum, add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₀, zero_add]
  rw [hG, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, hx₀, hx₁, hy₀, hy₁]

private theorem alpha_corners_commute
    {M : Type*} [Fintype M] [DecidableEq M]
    (H G P N V W X Y : CMatrix M M)
    (hP : P * P = P) (hN : N * N = N) (hPN : P * N = 0) (hNP : N * P = 0)
    (hPs : Pᴴ = P) (hNs : Nᴴ = N) (hSum : P + N = 1)
    (e : ℂ) (hG : G = e • (P - N))
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (f : ℂ) (hf : f ≠ 0) (hVG : V * G * Vᴴ = f • G)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (hWP : Wᴴ * P = P * Wᴴ) (hWN : Wᴴ * N = N * Wᴴ)
    (hAntiL : ∀ Z, InStrictB2L H Z → G * Z + Z * G = 0 → Z = 0)
    (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h₀ : InStrictB2L H
      ((v • (V * N))ᴴ * X * (u • (V * P)) +
       (star u • (V * P * W))ᴴ * Y * ((-star v) • (V * N * W))))
    (h₁ : InStrictB2L H
      ((u • (V * P))ᴴ * X * (v • (V * N)) +
       ((-star v) • (V * N * W))ᴴ * Y * (star u • (V * P * W)))) :
    G * X = X * G ∧ G * Y = Y * G := by
  let X' := Vᴴ * X * V
  let Y' := (V * W)ᴴ * Y * (V * W)
  have hGP : G * P = P * G := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, hNP, hPN]
  have hGN : G * N = N * G := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, hNP, hPN]
  have hPW : P * W = W * P := by
    have h := congrArg Matrix.conjTranspose hWP
    simpa only [Matrix.conjTranspose_mul, hPs, Matrix.conjTranspose_conjTranspose] using h
  have hNW : N * W = W * N := by
    have h := congrArg Matrix.conjTranspose hWN
    simpa only [Matrix.conjTranspose_mul, hNs, Matrix.conjTranspose_conjTranspose] using h
  have hPV : (V * P)ᴴ = P * Vᴴ := by rw [Matrix.conjTranspose_mul, hPs]
  have hNV : (V * N)ᴴ = N * Vᴴ := by rw [Matrix.conjTranspose_mul, hNs]
  have hPVW : (V * P * W)ᴴ = P * (V * W)ᴴ := by
    rw [Matrix.conjTranspose_mul, hPV, ← Matrix.mul_assoc, hWP, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  have hNVW : (V * N * W)ᴴ = N * (V * W)ᴴ := by
    rw [Matrix.conjTranspose_mul, hNV, ← Matrix.mul_assoc, hWN, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  have hPout : V * P * W = V * W * P := by rw [Matrix.mul_assoc, hPW, ← Matrix.mul_assoc]
  have hNout : V * N * W = V * W * N := by rw [Matrix.mul_assoc, hNW, ← Matrix.mul_assoc]
  have h₀' : InStrictB2L H
      ((star v * u) • (N * X' * P) + (u * (-star v)) • (P * Y' * N)) := by
    simp only [Matrix.conjTranspose_smul, hNV, hPVW, star_star, hNout, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul] at h₀
    simpa only [X', Y', Matrix.mul_assoc, mul_comm] using h₀
  have h₁' : InStrictB2L H
      ((star u * v) • (P * X' * N) + ((-v) * star u) • (N * Y' * P)) := by
    simp only [Matrix.conjTranspose_smul, hPV, hNVW, star_neg, star_star, hPout, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul] at h₁
    simpa only [X', Y', Matrix.mul_assoc, mul_comm] using h₁
  have hSwapG : G = (-e) • (N - P) := by rw [hG, neg_smul, ← smul_neg, neg_sub]
  obtain ⟨hX₀, hY₀⟩ := split_corners_vanish hN hP hNP hPN hGN hGP (-e) hSwapG hAntiL _ _
    (mul_ne_zero (star_ne_zero.mpr hv) hu) (mul_ne_zero hu (neg_ne_zero.mpr (star_ne_zero.mpr hv))) h₀'
  obtain ⟨hX₁, hY₁⟩ := split_corners_vanish hP hN hPN hNP hGP hGN e hG hAntiL _ _
    (mul_ne_zero (star_ne_zero.mpr hu) hv) (mul_ne_zero (neg_ne_zero.mpr hv) (star_ne_zero.mpr hu)) h₁'
  have hWG : W * G = G * W := by
    rw [hG, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hPW, hNW]
  have hVTG : (V * W) * G * (V * W)ᴴ = f • G := by
    calc
      _ = V * (W * G * Wᴴ) * Vᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = f • G := by rw [hWG, Matrix.mul_assoc G W Wᴴ, hWr, mul_one, hVG]
  exact ⟨conj_pull_commutes V G X hVr f hf hVG
      (commute_of_zero_corners G P N X' hSum e hG hX₁ hX₀),
    conj_pull_commutes (V * W) G Y (mul_eq_one_comm.mp (unitary_product_left V W hVl hWl)) f hf hVTG
      (commute_of_zero_corners G P N Y' hSum e hG hY₀ hY₁)⟩

private theorem alpha_has_opposite_support
    (u v : Qubit → ℂ) (hu : vecIP u u = 1) (hv : vecIP v v = 1)
    (hu01 : u 0 * u 1 = 0) (hv01 : v 0 * v 1 = 0) (hip : ‖vecIP u v‖ < 1) :
    (u 1 = 0 ∧ v 0 = 0 ∧ u 0 ≠ 0 ∧ v 1 ≠ 0) ∨
    (u 0 = 0 ∧ v 1 = 0 ∧ v 0 ≠ 0 ∧ u 1 ≠ 0) := by
  have hn (f : Qubit → ℂ) (hf : vecIP f f = 1) (i j : Qubit) (hij : i ≠ j)
      (hj : f j = 0) : ‖f i‖ = 1 := by
    have hsum : star (f 0) * f 0 + star (f 1) * f 1 = 1 := by
      simpa only [vecIP, Fin.sum_univ_two] using hf
    have hsq : star (f i) * f i = 1 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change f 1 = 0 at hj
        simpa [hj] using hsum
      · change f 0 = 0 at hj
        simpa [hj] using hsum
      · exact (hij rfl).elim
    have h := congrArg norm hsq
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (f i)]
  have hne (z : ℂ) (hz : ‖z‖ = 1) : z ≠ 0 := by
    intro h
    simp [h] at hz
  rcases mul_eq_zero.mp hu01 with hu0 | hu1 <;> rcases mul_eq_zero.mp hv01 with hv0 | hv1
  · have h : vecIP u v = star (u 1) * v 1 := by simp [vecIP, Fin.sum_univ_two, hu0, hv0]
    rw [h, norm_mul, norm_star, hn _ hu 1 0 (by decide) hu0, hn _ hv 1 0 (by decide) hv0, one_mul] at hip
    exact (lt_irrefl _ hip).elim
  · exact Or.inr ⟨hu0, hv1, hne _ (hn _ hv 0 1 (by decide) hv1), hne _ (hn _ hu 1 0 (by decide) hu0)⟩
  · exact Or.inl ⟨hu1, hv0, hne _ (hn _ hu 0 1 (by decide) hu1), hne _ (hn _ hv 1 0 (by decide) hv0)⟩
  · have h : vecIP u v = star (u 0) * v 0 := by simp [vecIP, Fin.sum_univ_two, hu1, hv1]
    rw [h, norm_mul, norm_star, hn _ hu 0 1 (by decide) hu1, hn _ hv 0 1 (by decide) hv1, one_mul] at hip
    exact (lt_irrefl _ hip).elim

private theorem ctx_nonbipartite_activeB_alpha_passiveA_col_scalar
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (k : Qubit) (hPass : IsPassiveColSlice g k) (r s : Qubit) :
    ∃ z : ℂ, (gBlk g r k)ᴴ * gBlk g s k = z • 1 := by
  let G := Matrix.diagonal d + γ • H
  let X := (gBlk g r 0)ᴴ * gBlk g s 0
  let Y := (gBlk g r 1)ᴴ * gBlk g s 1
  let M₀ := (w (0, 0) : ℂ) • X + (w (1, 0) : ℂ) • Y
  let M₁ := (w (0, 1) : ℂ) • X + (w (1, 1) : ℂ) • Y
  have hNe : H ≠ 0 := fun he => hab (by rw [he]; rfl)
  have hL₀ : InStrictB2L H
      ((gBlk h 1 0)ᴴ * M₀ * gBlk h 0 0 + (gBlk h 1 1)ᴴ * M₁ * gBlk h 0 1) :=
    twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh s r 0 1
  have hL₁ : InStrictB2L H
      ((gBlk h 0 0)ᴴ * M₀ * gBlk h 1 0 + (gBlk h 0 1)ᴴ * M₁ * gBlk h 1 1) :=
    twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh s r 1 0
  have hAnti (Z : CMatrix (Qubit × B) (Qubit × B)) (hZ : InStrictB2L H Z)
      (hZA : G * Z + Z * G = 0) : Z = 0 :=
    nonbipartite_shifted_anticomm_in_L_eq_zero H hH hDiag hConn a b c hab hbc hca d γ hγ hGsq Z hZ hZA
  obtain ⟨f, hf, hfEq⟩ : ∃ f : ℂ, f ≠ 0 ∧ F.V0 * G * F.V0ᴴ = f • G := by
    rcases hV with h | h
    · exact ⟨1, one_ne_zero, by simpa only [one_smul] using h⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa only [neg_one_smul] using h⟩
  have hC (i j : Qubit) (hij : i ≠ j) (e u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
      (hE : G = e • (invSectorP G i - invSectorP G j))
      (h00 : gBlk h 0 0 = u • (F.V0 * invSectorP G i))
      (h10 : gBlk h 1 0 = v • (F.V0 * invSectorP G j))
      (h01 : gBlk h 0 1 = (-star v) • (F.V0 * invSectorP G j * F.W))
      (h11 : gBlk h 1 1 = star u • (F.V0 * invSectorP G i * F.W)) :
      G * M₀ = M₀ * G ∧ G * M₁ = M₁ * G := by
    rw [h00, h10, h01, h11] at hL₀ hL₁
    have hSum : invSectorP G i + invSectorP G j = 1 := by
      have he := invSectorP_sum G
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact he
      · change invSectorP G 1 + invSectorP G 0 = 1
        rwa [add_comm]
      · exact (hij rfl).elim
    exact alpha_corners_commute H G _ _ F.V0 F.W M₀ M₁
      (invSectorP_idem G hGsq _) (invSectorP_idem G hGsq _)
      (invSectorP_orth G hGsq i j hij) (invSectorP_orth G hGsq j i hij.symm)
      (invSectorP_herm G hG _).eq (invSectorP_herm G hG _).eq hSum e hE
      F.hV0_l F.hV0_r f hf hfEq F.hW_l F.hW_r (hW i) (hW j) hAnti u v hu hv hL₀ hL₁
  have hComm : G * M₀ = M₀ * G ∧ G * M₁ = M₁ * G := by
    have hG' : invSectorP G 0 - invSectorP G 1 = G := invSectorP_sub_eq G
    rcases alpha_has_opposite_support F.u0p F.u0m F.hu0p F.hu0m hAlphaP hAlphaM hIP with
      ⟨hp, hm, hu, hv⟩ | ⟨hp, hm, hu, hv⟩
    · apply hC 0 1 (by decide) 1 (F.u0p 0) (F.u0m 1) hu hv
      · simpa only [one_smul] using hG'.symm
      · simpa [hp, hm] using F.hBlk0 0
      · simpa [hp, hm] using F.hBlk0 1
      · simpa [orthQubitVec, hp, hm] using F.hBlk1 0
      · simpa [orthQubitVec, hp, hm] using F.hBlk1 1
    · apply hC 1 0 (by decide) (-1) (F.u0m 0) (F.u0p 1) hu hv
      · rw [neg_one_smul, neg_sub, hG']
      · simpa [hp, hm] using F.hBlk0 0
      · simpa [hp, hm] using F.hBlk0 1
      · simpa [orthQubitVec, hp, hm] using F.hBlk1 0
      · simpa [orthQubitVec, hp, hm] using F.hBlk1 1
  let Δ : ℂ := (w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ)
  have hΔ : Δ ≠ 0 := by
    change (w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ) ≠ 0
    exact_mod_cast hDet
  have hInvert (T : CMatrix (Qubit × B) (Qubit × B)) (u v : ℂ)
      (hT : Δ • T = u • M₀ - v • M₁) : G * T = T * G := by
    have h' : Δ • (G * T) = Δ • (T * G) := by
      calc
        _ = G * (Δ • T) := (Matrix.mul_smul _ _ _).symm
        _ = (Δ • T) * G := by
          rw [hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, hComm.1, hComm.2]
        _ = _ := Matrix.smul_mul _ _ _
    have he : Δ • (G * T - T * G) = 0 := by rw [smul_sub, h', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hΔ)
  let T := (gBlk g r k)ᴴ * gBlk g s k
  have hT : G * T = T * G := by
    fin_cases k
    · change G * X = X * G
      apply hInvert X (w (1, 1) : ℂ) (w (1, 0) : ℂ)
      dsimp only [Δ, M₀, M₁]
      module
    · change G * Y = Y * G
      apply hInvert Y (-(w (0, 1) : ℂ)) (-(w (0, 0) : ℂ))
      dsimp only [Δ, M₀, M₁]
      module
  let z : (Qubit × B) → ℂ := fun i => T i i
  have hXd : T = Matrix.diagonal z := by
    ext i j
    by_cases he : i = j
    · subst j; simp [z]
    · simpa [Matrix.diagonal_apply_ne _ he] using hPass r s i j he
  have hIn : InStrictB2L H (Matrix.diagonal z * G - G * Matrix.diagonal z) := by
    rw [← hXd, hT, sub_self]
    exact inStrictB2L_zero H
  have hConst := comm_diag_involution_in_L_forces_const H hH hDiag d γ hγ z hIn
  refine ⟨z a, ?_⟩
  change T = z a • 1
  rw [hXd]
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using hConst i a (hConn i a)
  · simp [he]

/-- With an opposite-site alpha witness on a connected shifted triangle graph,
both independent two-site matter readouts force scalar passive column Grams. -/
theorem ctx_nonbipartite_activeB_alpha_passiveA_col0_scalar
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (hPass : IsPassiveColSlice g 0) (r s : Qubit) :
    ∃ z : ℂ, (gBlk g r 0)ᴴ * gBlk g s 0 = z • 1 :=
  ctx_nonbipartite_activeB_alpha_passiveA_col_scalar ctx H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq hKern w hω hDet h g hh hg F hIP hAlphaP hAlphaM hV hW 0 hPass r s

private theorem unitary_scalar_col0_gram_real
    {M : Type*} [Fintype M] [DecidableEq M]
    (m : M) (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (z : ℂ) (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = z • 1) :
    0 ≤ z.re ∧ z.re ≤ 1 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (z.re : ℂ) • 1 := by
  have hA := (Matrix.posSemidef_conjTranspose_mul_self (gBlk g 0 0)).diag_nonneg (i := m)
  rw [h00, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hA
  have hReal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hA).2)
  have hB := (Matrix.posSemidef_conjTranspose_mul_self (gBlk g 1 0)).diag_nonneg (i := m)
  have hSum := gBlk_col_gram_sum g hgl 0 0
  simp only [Fin.sum_univ_two, ite_true, h00] at hSum
  have h10 : (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 - z • 1 := eq_sub_of_add_eq' hSum
  rw [h10, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hB
  refine ⟨(Complex.nonneg_iff.mp hA).1, ?_, by rwa [hReal]⟩
  simpa only [Complex.sub_re, Complex.one_re, sub_nonneg] using (Complex.nonneg_iff.mp hB).1

private theorem unitary_scalar_col0_product_or_preservesZ
    {M : Type*} [Fintype M] [DecidableEq M]
    (m : M) (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (q z v : ℂ)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = q • 1)
    (hCol : (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1)
    (hRow : gBlk g 0 0 * (gBlk g 0 1)ᴴ = v • 1) :
    PreservesZOnA g ∨ IsProductLocalA g := by
  obtain ⟨hq0, hq1, hA⟩ := unitary_scalar_col0_gram_real m g hgl q h00
  have hgr := mul_eq_one_comm.mp hgl
  by_cases hcpos : 0 < q.re
  · by_cases hclt : q.re < 1
    · exact Or.inr (unitary_passive_col0_and_adj_scalar_forces_productLocalA g hgl hgr q.re
        hcpos hclt hA z v hCol hRow)
    · have hc : q.re = 1 := le_antisymm hq1 (le_of_not_gt hclt)
      rw [hc, Complex.ofReal_one, one_smul] at hA
      have hS := gBlk_col_gram_sum g hgl 0 0
      simp only [Fin.sum_univ_two, ite_true, hA] at hS
      have hC : gBlk g 1 0 = 0 :=
        Matrix.conjTranspose_mul_self_eq_zero.mp (add_left_cancel (hS.trans (add_zero _).symm))
      have hS' := gBlk_col_gram_sum g hgl 0 1
      simp only [Fin.sum_univ_two, Fin.zero_ne_one, ite_false, hC, Matrix.conjTranspose_zero,
        Matrix.zero_mul, add_zero] at hS'
      have hB : gBlk g 0 1 = 0 := by
        have he := congrArg (gBlk g 0 0 * ·) hS'
        dsimp only at he
        rwa [← Matrix.mul_assoc, mul_eq_one_comm.mp hA, one_mul, Matrix.mul_zero] at he
      left
      refine ⟨Equiv.refl _, ?_⟩
      intro i j k l hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change gBlk g 0 1 k l = 0
        simp [hB]
      · change gBlk g 1 0 k l = 0
        simp [hC]
      · exact (hij rfl).elim
  · have hc : q.re = 0 := le_antisymm (le_of_not_gt hcpos) hq0
    rw [hc, Complex.ofReal_zero, zero_smul] at hA
    have hA0 := Matrix.conjTranspose_mul_self_eq_zero.mp hA
    have hS := gBlk_col_gram_sum g hgl 0 0
    simp only [Fin.sum_univ_two, ite_true, hA, zero_add] at hS
    have hS' := gBlk_col_gram_sum g hgl 0 1
    simp only [Fin.sum_univ_two, Fin.zero_ne_one, ite_false, hA0, Matrix.conjTranspose_zero,
      Matrix.zero_mul, zero_add] at hS'
    have hD : gBlk g 1 1 = 0 := by
      have he := congrArg (gBlk g 1 0 * ·) hS'
      dsimp only at he
      rwa [← Matrix.mul_assoc, mul_eq_one_comm.mp hS, one_mul, Matrix.mul_zero] at he
    left
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i j k l hij
    fin_cases i <;> fin_cases j
    · change gBlk g 0 0 k l = 0
      simp [hA0]
    · exact (hij (by decide)).elim
    · exact (hij (by decide)).elim
    · change gBlk g 1 1 k l = 0
      simp [hD]

/-- The shifted opposite-site alpha probe classifies passive site-A gates
once the adjoint is also passive on its first column. -/
theorem ctx_nonbipartite_activeB_alpha_passiveA_product_or_preservesZ
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (hPass : IsPassiveColSlice g 0) (hPassAdj : IsPassiveColSlice gᴴ 0) :
    PreservesZOnA g ∨ IsProductLocalA g := by
  have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hSc := ctx_nonbipartite_activeB_alpha_passiveA_col0_scalar ctx H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq hKern w hω hDet h
  obtain ⟨q, hq⟩ := hSc g hh hg F hIP hAlphaP hAlphaM hV hW hPass 0 0
  obtain ⟨z, hz⟩ := hSc g hh hg F hIP hAlphaP hAlphaM hV hW hPass 0 1
  obtain ⟨v, hv⟩ := hSc gᴴ hh hgAdj F hIP hAlphaP hAlphaM hV hW hPassAdj 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hv
  exact unitary_scalar_col0_product_or_preservesZ a g hgl q z v hq hz hv

private theorem ctx_swap_strict_kernel
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) :
    ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := by
  intro X
  change InQuantumShadowKernel (swapPathMatrix ctx.ω.matrix) (swapWholeMatrix ctx.T) X ↔ _
  rw [← hKern X]
  have hInner : swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix ctx.T)ᴴ =
      swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
    rfl
  have hPop (k : Qubit × B) :
      Matrix.trace (compressedEffect (swapPathMatrix ctx.ω.matrix) (swapWholeMatrix ctx.T) k * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix ctx.T k * X) := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hInner]
    exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
      (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, k) (q, k))
  simp only [InQuantumShadowKernel, hPop]

/-- The site-B passive classification follows by swapping the matter
sites and preserving every compressed population probe. -/
theorem ctx_nonbipartite_activeA_alpha_passiveB_product_or_preservesZ
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftA h ∈ ctx.G) (hg : localLiftB g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (hPass : IsPassiveColSlice g 0) (hPassAdj : IsPassiveColSlice gᴴ 0) :
    PreservesZOnA g ∨ IsProductLocalA g := by
  let w' : Path → ℝ := fun p => w (p.2, p.1)
  have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change ctx.ω.matrix (q, p) (s, r) = _
    rw [hω]
    simp [w', Matrix.diagonal_apply, and_comm]
  have hDet' : w' (0, 0) * w' (1, 1) - w' (0, 1) * w' (1, 0) ≠ 0 := by
    change w (0, 0) * w (1, 1) - w (1, 0) * w (0, 1) ≠ 0
    rwa [mul_comm (w (1, 0)) (w (0, 1))]
  have hh' : localLiftB h ∈ ctx.swap.G := hh
  have hg' : localLiftA g ∈ ctx.swap.G := hg
  exact ctx_nonbipartite_activeB_alpha_passiveA_product_or_preservesZ ctx.swap H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq (ctx_swap_strict_kernel ctx H hKern) w' hω' hDet'
    h g hh' hg' F hIP hAlphaP hAlphaM hV hW hPass hPassAdj

private theorem local_group_preservesZ_or_product
    {M : Type*} [Fintype M] [DecidableEq M]
    (S : Set (CMatrix (Qubit × M) (Qubit × M)))
    (hMul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hUnit : ∀ x ∈ S, xᴴ * x = 1 ∧ x * xᴴ = 1)
    (hEach : ∀ x ∈ S, PreservesZOnA x ∨ IsProductLocalA x) :
    (∀ x ∈ S, PreservesZOnA x) ∨ (∀ x ∈ S, IsProductLocalA x) := by
  by_cases hZ : ∀ x ∈ S, PreservesZOnA x
  · exact Or.inl hZ
  right
  intro y hy
  by_contra hY
  push_neg at hZ
  obtain ⟨x, hx, hX⟩ := hZ
  have hYz := (hEach y hy).resolve_right hY
  have hXp := (hEach x hx).resolve_left hX
  rcases hEach (x * y) (hMul x hx y hy) with hWz | hWp
  · have he : (x * y) * yᴴ = x := by rw [Matrix.mul_assoc, (hUnit y hy).2, mul_one]
    exact hX (he ▸ preservesZOnA_mul (x * y) yᴴ hWz (preservesZOnA_conjTranspose y hYz))
  · have he : xᴴ * (x * y) = y := by rw [← Matrix.mul_assoc, (hUnit x hx).1, one_mul]
    rcases hXp with ⟨U, V, hUV⟩
    rcases hWp with ⟨U', V', hUV'⟩
    apply hY
    refine ⟨Uᴴ * U', Vᴴ * V', ?_⟩
    rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker, ← hUV, ← hUV', he]

/-- An all-passive site A admits the frozen separability closure when
site B contains a shifted alpha witness. -/
theorem ctx_nonbipartite_activeB_alpha_allPassiveA_sep_closure
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (hPass : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) :
    HasOneSitePassiveSepClosureA ctx := by
  let S := {g | localLiftA g ∈ ctx.G}
  have hMul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    change localLiftA (x * y) ∈ ctx.G
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
    exact ctx.hG_mul _ hx _ hy
  have hUnit : ∀ g ∈ S, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg =>
    ⟨localLiftA_unitary_left g (ctx.hG_unit _ hg).1, localLiftA_unitary_right g (ctx.hG_unit _ hg).2⟩
  have hEach : ∀ g ∈ S, PreservesZOnA g ∨ IsProductLocalA g := by
    intro g hg
    have hAdj : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    exact ctx_nonbipartite_activeB_alpha_passiveA_product_or_preservesZ ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern w hω hDet h g hh hg F hIP
      hAlphaP hAlphaM hV hW (hPass g hg) (hPass gᴴ hAdj)
  rcases local_group_preservesZ_or_product S hMul hUnit hEach with hZ | hProduct
  · exact Or.inl hZ
  · exact Or.inr (Or.inl hProduct)

/-- An all-passive site B admits the frozen separability closure when
site A contains a shifted alpha witness. -/
theorem ctx_nonbipartite_activeA_alpha_allPassiveB_sep_closure
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftA h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAlphaP : F.u0p 0 * F.u0p 1 = 0) (hAlphaM : F.u0m 0 * F.u0m 1 = 0)
    (hV : F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = Matrix.diagonal d + γ • H ∨
      F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = -(Matrix.diagonal d + γ • H))
    (hW : ∀ i, F.Wᴴ * invSectorP (Matrix.diagonal d + γ • H) i =
      invSectorP (Matrix.diagonal d + γ • H) i * F.Wᴴ)
    (hPass : ∀ g, localLiftB g ∈ ctx.G → IsPassiveColSlice g 0) :
    HasOneSitePassiveSepClosureB ctx := by
  let S := {g | localLiftB g ∈ ctx.G}
  have hMul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    change localLiftB (x * y) ∈ ctx.G
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]
    exact ctx.hG_mul _ hx _ hy
  have hUnit : ∀ g ∈ S, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg =>
    ⟨localLiftB_unitary_left g (ctx.hG_unit _ hg).1, localLiftB_unitary_right g (ctx.hG_unit _ hg).2⟩
  have hEach : ∀ g ∈ S, PreservesZOnA g ∨ IsProductLocalA g := by
    intro g hg
    have hAdj : localLiftB gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
      exact ctx.hG_adj _ hg
    exact ctx_nonbipartite_activeA_alpha_passiveB_product_or_preservesZ ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern w hω hDet h g hh hg F hIP
      hAlphaP hAlphaM hV hW (hPass g hg) (hPass gᴴ hAdj)
  rcases local_group_preservesZ_or_product S hMul hUnit hEach with hZ | hProduct
  · exact Or.inl hZ
  · exact Or.inr (Or.inl hProduct)

private def popRow {M : Type*} (A : CMatrix M M) (k : M) : M → ℂ :=
  fun i => star (A k i)

private def popRowProjector {M : Type*} (A : CMatrix M M) (k : M) : CMatrix M M :=
  ketBra (popRow A k) (popRow A k)

private theorem popRowProjector_smul {M : Type*}
    (z : ℂ) (A : CMatrix M M) (k : M) :
    popRowProjector (z • A) k = (star z * z) • popRowProjector A k := by
  ext i j
  simp only [popRowProjector, popRow, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    star_star, Matrix.smul_apply, smul_eq_mul, star_mul']
  ring

private theorem popRow_mul_hermitian {M : Type*} [Fintype M]
    (A G : CMatrix M M) (hG : G.IsHermitian) (k : M) :
    popRow (A * G) k = G.mulVec (popRow A k) := by
  ext i
  simp only [popRow, Matrix.mul_apply, star_sum, star_mul', Matrix.mulVec, dotProduct, hG.apply, mul_comm]

private theorem popRowProjector_right_unitary_of_diag
    {M : Type*} [Fintype M] [DecidableEq M]
    (A Q : CMatrix M M) (hA : Aᴴ * A = 1) (hQ : Qᴴ * Q = 1)
    (hDiag : ∀ i j, i ≠ j → (A * Q * Aᴴ) i j = 0) (k : M) :
    popRowProjector (A * Qᴴ) k = popRowProjector A k := by
  let D := A * Q * Aᴴ
  let d : M → ℂ := fun i => D i i
  have hD : D = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · exact (hDiag i j hij).trans (Matrix.diagonal_apply_ne _ hij).symm
  have hA' := mul_eq_one_comm.mp hA
  have hUnit : Dᴴ * D = 1 := unitary_product_left _ _ (unitary_product_left A Q hA hQ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hA')
  have hUnitD : star (d k) * d k = 1 := by
    have h := congrFun (congrFun hUnit k) k
    simpa only [hD, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Matrix.one_apply_eq] using h
  have hMul : Dᴴ * A = A * Qᴴ := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hA, mul_one]
  rw [← hMul, hD, Matrix.diagonal_conjTranspose]
  ext i j
  simp only [popRowProjector, popRow, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    star_star, Matrix.diagonal_mul, star_mul']
  linear_combination (star (A k i) * A k j) * hUnitD

private theorem active_beta_has_normalized_blocks
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (F : ActiveSliceFormGen G g) (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2) :
    ∃ (r s : ℝ) (V U Q : CMatrix M M),
      0 < r ∧ 0 < s ∧ r * r + s * s = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * U = 1 ∧ Qᴴ * Q = 1 ∧
      gBlk g 0 0 = (r : ℂ) • V ∧ gBlk g 0 1 = (s : ℂ) • (V * Qᴴ) ∧
      gBlk g 1 0 = (s : ℂ) • (V * U) ∧ gBlk g 1 1 = (-(r : ℂ)) • (V * U * Qᴴ) := by
  let t := ‖F.u0p 0‖ ^ 2
  have htprod : 0 < t * (1 - t) :=
    (beta_adj_grams_unitary_scaled G hG hGsq g hgl (mul_eq_one_comm.mp hgl) F hIP hBeta).1
  have ht : 0 < t := by
    have hn : 0 ≤ t := sq_nonneg _
    by_contra! hle
    have hz : t = 0 := le_antisymm hle hn
    simp [hz] at htprod
  have ht' : 0 < 1 - t := pos_of_mul_pos_right htprod (le_of_lt ht)
  let r := Real.sqrt t
  let s := Real.sqrt (1 - t)
  have hr := Real.sqrt_pos.mpr ht
  have hs := Real.sqrt_pos.mpr ht'
  have hrr : r * r = t := Real.mul_self_sqrt (le_of_lt ht)
  have hss : s * s = 1 - t := Real.mul_self_sqrt (le_of_lt ht')
  have hNorm (u : ℂ) : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hA : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((r : ℂ) * (r : ℂ)) • 1 := by
    have hrC : (r : ℂ) * (r : ℂ) = (t : ℂ) := by exact_mod_cast hrr
    rw [(activeSliceFormGen_col_grams G hG hGsq g F 0 0).1, hNorm, hNorm,
      ← hBeta, ← smul_add, invSectorP_sum G, hrC]
  have hrs : r * r + s * s = 1 := by linarith
  obtain ⟨V, U, Q, hV, hU, hQ, hA0, hB0, hC0, hD0⟩ :=
    beta_normalized_blocks g hgl r s hr.ne' hs.ne' hrs hA
  exact ⟨r, s, V, U, Q, hr, hs, hrs, hV, hU, hQ, hA0, hB0, hC0, hD0⟩

private theorem shifted_involution_connected
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) :
    IsConnectedGraph (Matrix.diagonal d + γ • H) := by
  intro x y
  induction hH x y with
  | refl => exact .refl
  | @tail a b _ he ih =>
      apply Relation.ReflTransGen.tail ih
      refine ⟨he.1, ?_⟩
      simpa [Matrix.diagonal_apply_ne _ he.1] using mul_ne_zero hγ he.2

private theorem hermitian_shadow_real_decomposition
    {M : Type*} [DecidableEq M]
    (G E : CMatrix M M) (hG : G.IsHermitian) (hE : E.IsHermitian)
    (a b : M) (hab : a ≠ b) (habG : G a b ≠ 0)
    (hL : InStrictB2L G E) :
    ∃ (d : M → ℝ) (c : ℝ), E = Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • G := by
  obtain ⟨d, c, hForm⟩ := hL
  have hc : star c = c := by
    have he := hE.apply a b
    rw [hForm] at he
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab.symm,
      zero_add, Matrix.smul_apply, smul_eq_mul, star_mul', hG.apply a b] at he
    exact mul_right_cancel₀ habG (by simpa only [mul_comm] using he)
  have hd (i : M) : star (d i) = d i := by
    have he := hE.apply i i
    rw [hForm] at he
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      star_add, star_mul', hc, hG.apply i i] at he
    exact add_right_cancel (by simpa only [mul_comm] using he)
  have hr (z : ℂ) (hz : star z = z) : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · have he := congrArg Complex.im hz
      simp only [Complex.star_def, Complex.conj_im] at he
      simp only [Complex.ofReal_im]
      linarith
  exact ⟨fun i => (d i).re, c.re, by simpa only [fun i => hr (d i) (hd i), hr c hc] using hForm⟩

private theorem shift_shadow_to_involution
    {M : Type*} [DecidableEq M]
    {H E : CMatrix M M} (δ : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hL : InStrictB2L H E) : InStrictB2L (Matrix.diagonal δ + γ • H) E := by
  obtain ⟨d, c, rfl⟩ := hL
  refine ⟨fun i => d i - (c / γ) * δ i, c / γ, ?_⟩
  have h : c / γ * γ = c := div_mul_cancel₀ _ hγ
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(H i i) * h
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      smul_eq_mul, zero_add]
    rw [← mul_assoc, h]

private theorem antipodal_beta_normalized_first_column
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGsq : G * G = 1) (k : M)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (V U : CMatrix M M) (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (hA : gBlk g 0 0 = (r : ℂ) • V) (hC : gBlk g 1 0 = (s : ℂ) • (V * U)) :
    ∃ z : ℂ, star z * z = 1 ∧ U = z • G := by
  let p := star (F.u0p 0) * F.u0p 1
  let m := star (F.u0m 0) * F.u0m 1
  have hEqNorm : star (F.u0p 0) * F.u0p 0 = star (F.u0m 0) * F.u0m 0 := by
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hBeta]
  have hp0 : F.u0p 0 ≠ 0 :=
    (activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hIP hBeta).1
  have hpm : p + m = 0 := by
    apply (mul_eq_zero.mp (show F.u0p 0 * (p + m) = 0 from ?_)).resolve_left hp0
    dsimp only [p, m]
    linear_combination (star (F.u0m 0)) * hAnti + (F.u0p 1) * hEqNorm
  have hm : m = -p := eq_neg_of_add_eq_zero_right hpm
  let ξ : ℂ := (r : ℂ) * (s : ℂ)
  have hξ : ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')
  have hCol : (gBlk g 0 0)ᴴ * gBlk g 1 0 = ξ • U := by
    rw [hA, hC]
    simp only [ξ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_comm]
  have hSpec : ξ • U = p • G := by
    rw [← hCol, (activeSliceFormGen_col_grams G hG hGsq g F 1 0).1]
    change p • invSectorP G 0 + m • invSectorP G 1 = _
    rw [hm, neg_smul, ← sub_eq_add_neg, ← smul_sub, invSectorP_sub_eq]
  let z := ξ⁻¹ * p
  have hUz : U = z • G := by
    have h := congrArg (fun A : CMatrix M M => ξ⁻¹ • A) hSpec
    simpa only [z, smul_smul, inv_mul_cancel₀ hξ, one_smul] using h
  have hUnit : (star z * z) • (1 : CMatrix M M) = 1 := by
    simpa only [hUz, Matrix.conjTranspose_smul, hG.eq, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hGsq, mul_comm] using hU
  exact ⟨z, by simpa using congrFun (congrFun hUnit k) k, hUz⟩

private theorem popRowProjector_spectral_pair
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (w : M → ℂ)
    (α β : ℝ) (hSum : α + β = 1) :
    let u := (invSectorP G 0).mulVec w
    let v := (invSectorP G 1).mulVec w
    (α : ℂ) • ketBra w w + (β : ℂ) • ketBra (G.mulVec w) (G.mulVec w) =
      twoSliceBlock u v (((α - β : ℝ) : ℂ)) := by
  intro u v
  have hw : u + v = w := by
    rw [← Matrix.add_mulVec, invSectorP_sum, Matrix.one_mulVec]
  have hGw : u - v = G.mulVec w := by
    rw [← Matrix.sub_mulVec, invSectorP_sub_eq]
  have hc : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hSum
  ext i j
  rw [← hGw, ← hw]
  simp only [twoSliceBlock, ketBra, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.star_apply, star_add, star_sub,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub]
  linear_combination (u i * (starRingEnd ℂ) (u j) + v i * (starRingEnd ℂ) (v j)) * hc

/-- A connected involution on at least three coordinates excludes antipodal
beta gates with both row Grams diagonal, for arbitrary positive input weights. -/
theorem connected_beta_both_row_diagonal_antipodal_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hCard : 3 ≤ Fintype.card M) (a b : M) (hab : H a b ≠ 0)
    (d₀ : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hRow0 : ∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1 : ∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hPop : ∀ k : M, InStrictB2L H
      ((p : ℂ) •
        (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
         ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (q : ℂ) •
        (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
         ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) : False := by
  let G := Matrix.diagonal d₀ + γ • H
  obtain ⟨r, s, V, U, Q, hr, hs, hrs, hV, hU, hQ, hA, hB, hC, hD⟩ :=
    active_beta_has_normalized_blocks G hG hGsq g hgl F hIP hBeta
  obtain ⟨z, hzNorm, hz⟩ := antipodal_beta_normalized_first_column G hG hGsq a g F hIP hBeta
    hAnti r s hr hs V U hV hU hA hC
  let ξ : ℂ := (r : ℂ) * (s : ℂ)
  have hξ : ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')
  have hR0 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = ξ • (V * Q * Vᴴ) := by
    rw [hA, hB]
    simp only [ξ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, mul_comm]
  have hR1 : gBlk g 1 0 * (gBlk g 1 1)ᴴ = (-ξ) • ((V * U) * Q * (V * U)ᴴ) := by
    rw [hC, hD]
    simp only [ξ, Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, mul_comm, mul_neg]
  have hDiag0 (i j : M) (hij : i ≠ j) : (V * Q * Vᴴ) i j = 0 := by
    have he := hRow0 i j hij
    rw [hR0, Matrix.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hξ
  have hDiag1 (i j : M) (hij : i ≠ j) : ((V * U) * Q * (V * U)ᴴ) i j = 0 := by
    have he := hRow1 i j hij
    rw [hR1, Matrix.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hξ)
  have hUProj (k : M) : popRowProjector (V * U) k = ketBra (G.mulVec (popRow V k)) (G.mulVec (popRow V k)) := by
    rw [hz, Matrix.mul_smul, popRowProjector_smul, hzNorm, one_smul]
    simp only [popRowProjector, popRow_mul_hermitian V G hG]
  let α := p * (r * r) + q * (s * s)
  let β := p * (s * s) + q * (r * r)
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    calc
      _ = (p + q) * (r * r + s * s) := by ring
      _ = 1 := by rw [hpq, hrs, one_mul]
  have hα : 0 < α := add_pos (mul_pos hp (mul_pos hr hr)) (mul_pos hq (mul_pos hs hs))
  have hβ : 0 < β := add_pos (mul_pos hp (mul_pos hs hs)) (mul_pos hq (mul_pos hr hr))
  have hγ' : ‖(((α - β : ℝ) : ℂ))‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  let E (k : M) := twoSliceBlock ((invSectorP G 0).mulVec (popRow V k))
    ((invSectorP G 1).mulVec (popRow V k)) (((α - β : ℝ) : ℂ))
  have hEL (k : M) : InStrictB2L G (E k) := by
    have hP := hPop k
    change InStrictB2L H
      ((p : ℂ) • (popRowProjector (gBlk g 0 0) k + popRowProjector (gBlk g 1 0) k) +
       (q : ℂ) • (popRowProjector (gBlk g 0 1) k + popRowProjector (gBlk g 1 1) k)) at hP
    rw [hA, hB, hC, hD] at hP
    simp only [popRowProjector_smul, Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul_neg,
      popRowProjector_right_unitary_of_diag V Q hV hQ hDiag0 k,
      popRowProjector_right_unitary_of_diag (V * U) Q (unitary_product_left V U hV hU) hQ hDiag1 k] at hP
    have hRearr :
        (p : ℂ) • (((r : ℂ) * (r : ℂ)) • popRowProjector V k + ((s : ℂ) * (s : ℂ)) • popRowProjector (V * U) k) +
        (q : ℂ) • (((s : ℂ) * (s : ℂ)) • popRowProjector V k + ((r : ℂ) * (r : ℂ)) • popRowProjector (V * U) k) = E k := by
      have hsum :
          (p : ℂ) • (((r : ℂ) * (r : ℂ)) • popRowProjector V k + ((s : ℂ) * (s : ℂ)) • popRowProjector (V * U) k) +
          (q : ℂ) • (((s : ℂ) * (s : ℂ)) • popRowProjector V k + ((r : ℂ) * (r : ℂ)) • popRowProjector (V * U) k) =
          (α : ℂ) • popRowProjector V k + (β : ℂ) • popRowProjector (V * U) k := by
        dsimp only [α, β]
        push_cast
        module
      rw [hsum, hUProj]
      exact popRowProjector_spectral_pair G (popRow V k) α β hαβ
    rw [hRearr] at hP
    exact shift_shadow_to_involution d₀ γ hγ hP
  have hSum : ∑ k : M, ketBra (popRow V k) (popRow V k) = 1 := by
    ext i j
    have he := congrFun (congrFun hV i) j
    simpa only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, popRow, star_star,
      Matrix.mul_apply, Matrix.conjTranspose_apply] using he
  have hab' : a ≠ b := fun he => hab (he ▸ hDiag b)
  have habG : G a b ≠ 0 := by
    simpa [G, Matrix.diagonal_apply_ne _ hab'] using mul_ne_zero hγ hab
  have hReal (k : M) : ∃ (δ : M → ℝ) (c : ℝ),
      E k = Matrix.diagonal (fun i => (δ i : ℂ)) + (c : ℂ) • G :=
    hermitian_shadow_real_decomposition G (E k) hG
      (twoSliceBlock_posSemidef _ _ _ hγ').isHermitian a b hab' habG (hEL k)
  choose δ c hδ using hReal
  exact population_kernel_kill_ge3 G (shifted_involution_connected H hConn d₀ γ hγ)
    hCard (0 : M → ℂ) 1 one_ne_zero G (by simp) hG hGsq ⟨a, b, hab', habG⟩
    (popRow V) hSum _ hγ' δ c hδ

/-- The antipodal diagonal-row beta guard follows from the literal site-A population probes. -/
theorem ctx_connected_beta_both_row_diagonal_antipodal_false_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hCard : 3 ≤ Fintype.card (Qubit × B))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (d₀ : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hRow0 : ∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1 : ∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hMarg : ∀ i j : Qubit, matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p : ℂ) else (q : ℂ)) else 0) : False := by
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  apply connected_beta_both_row_diagonal_antipodal_false H hDiag hConn hCard a b hab
    d₀ γ hγ hG hGsq g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) F hIP hBeta
    hAnti hRow0 hRow1 p q hp hq hpq
  intro k
  obtain ⟨hEq, δ, c, hL⟩ :=
    localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p q hMarg g hg k
  rw [hEq] at hL
  exact ⟨fun i => (δ i : ℂ), (c : ℂ), hL⟩

/-- The antipodal diagonal-row beta guard follows from the literal site-B population probes. -/
theorem ctx_connected_beta_both_row_diagonal_antipodal_false_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hCard : 3 ≤ Fintype.card (Qubit × B))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (d₀ : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d₀ + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d₀ + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hRow0 : ∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1 : ∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hMarg : ∀ i j : Qubit, matterMarginalB ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p : ℂ) else (q : ℂ)) else 0) : False := by
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  apply connected_beta_both_row_diagonal_antipodal_false H hDiag hConn hCard a b hab
    d₀ γ hγ hG hGsq g (localLiftB_unitary_left g (ctx.hG_unit _ hg).1) F hIP hBeta
    hAnti hRow0 hRow1 p q hp hq hpq
  intro k
  obtain ⟨hEq, δ, c, hL⟩ :=
    localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern p q hMarg g hg k
  rw [hEq] at hL
  exact ⟨fun i => (δ i : ℂ), (c : ℂ), hL⟩

private theorem active_beta_diagW_diagonal_row_nonscalar
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen G g) (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * G * F.W) i j = 0)
    (k : Qubit) (hDiag : ∀ i j, i ≠ j → (gBlk g k 0 * (gBlk g k 1)ᴴ) i j = 0) :
    IsPassiveColSlice gᴴ k ∧ ¬ ∃ z : ℂ, gBlk g k 0 * (gBlk g k 1)ᴴ = z • 1 := by
  obtain ⟨r, s, V, U, Q, hr, hs, _, hV, hU, hQ, hA, hB, hC, hD⟩ :=
    active_beta_has_normalized_blocks G hG hGsq g hgl F hIP hBeta
  have hQr := mul_eq_one_comm.mp hQ
  have hQadj : Qᴴᴴ * Qᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hQr
  have hVU := unitary_product_left V U hV hU
  have hVQ := unitary_product_left V Qᴴ hV hQadj
  have hVUQ := unitary_product_left (V * U) Qᴴ hVU hQadj
  have hScalarGram (z : ℂ) (A : CMatrix M M) (hA' : Aᴴ * A = 1) :
      (z • A) * (z • A)ᴴ = (z * star z) • 1 := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_eq_one_comm.mp hA', mul_comm]
  have hGS (a b : Qubit) : ∃ z : ℂ, gBlk g a b * (gBlk g a b)ᴴ = z • 1 := by
    fin_cases a <;> fin_cases b
    · change ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 0)ᴴ = z • 1
      rw [hA]
      exact ⟨_, hScalarGram _ _ hV⟩
    · change ∃ z : ℂ, gBlk g 0 1 * (gBlk g 0 1)ᴴ = z • 1
      rw [hB]
      exact ⟨_, hScalarGram _ _ hVQ⟩
    · change ∃ z : ℂ, gBlk g 1 0 * (gBlk g 1 0)ᴴ = z • 1
      rw [hC]
      exact ⟨_, hScalarGram _ _ hVU⟩
    · change ∃ z : ℂ, gBlk g 1 1 * (gBlk g 1 1)ᴴ = z • 1
      rw [hD]
      exact ⟨_, hScalarGram _ _ hVUQ⟩
  constructor
  · intro a b i j hij
    simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose]
    fin_cases a <;> fin_cases b
    · obtain ⟨z, he⟩ := hGS k 0
      simp [he, Matrix.one_apply_ne hij]
    · exact hDiag i j hij
    · have he := congrArg star (hDiag j i hij.symm)
      simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using he
    · obtain ⟨z, he⟩ := hGS k 1
      simp [he, Matrix.one_apply_ne hij]
  · rintro ⟨z, hz⟩
    let ξ : ℂ := (r : ℂ) * (s : ℂ)
    have hξ : ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')
    have hR0 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = ξ • (V * Q * Vᴴ) := by
      rw [hA, hB]
      simp only [ξ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, mul_comm]
    have hR1 : gBlk g 1 0 * (gBlk g 1 1)ᴴ = (-ξ) • ((V * U) * Q * (V * U)ᴴ) := by
      rw [hC, hD]
      simp only [ξ, Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, mul_comm, mul_neg]
    have hExtract (A : CMatrix M M) (hA' : Aᴴ * A = 1) (s : ℂ) (hs : s ≠ 0)
        (he : s • (A * Q * Aᴴ) = z • 1) : Q = (s⁻¹ * z) • 1 := by
      have h := congrArg (fun X : CMatrix M M => s⁻¹ • (Aᴴ * X * A)) he
      simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
        hA', one_mul, mul_one, smul_smul, inv_mul_cancel₀ hs, one_smul] using h
    obtain ⟨q, hq⟩ : ∃ q : ℂ, Q = q • 1 := by
      fin_cases k
      · exact ⟨_, hExtract V hV ξ hξ (hR0.symm.trans hz)⟩
      · exact ⟨_, hExtract (V * U) hVU (-ξ) (neg_ne_zero.mpr hξ) (hR1.symm.trans hz)⟩
    have hQcomm : Q * U = U * Q := by rw [hq, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    have hCol0 : (gBlk g 0 0)ᴴ * gBlk g 1 0 = ξ • U := by
      rw [hA, hC]
      simp only [ξ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_comm]
    have hCol1 : (gBlk g 0 1)ᴴ * gBlk g 1 1 = (-ξ) • U := by
      rw [hB, hD]
      simp only [ξ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, neg_mul]
      rw [← Matrix.mul_assoc Q U Qᴴ, hQcomm, Matrix.mul_assoc U Q Qᴴ, hQr, mul_one]
    have hZero (i j : M) (hij : i ≠ j) : ((gBlk g 0 0)ᴴ * gBlk g 1 0) i j = 0 := by
      have hP (k : Qubit) : (F.Wᴴ * invSectorP G k * F.W) i j = 0 := by
        fin_cases k <;>
          simp [invSectorP, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
            F.hW_l, Matrix.one_apply_ne hij, hWdiag i j hij]
      have he := congrFun (congrFun (activeSliceFormGen_col_grams G hG hGsq g F 1 0).2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, hP, smul_zero, add_zero] at he
      rw [hCol1, Matrix.smul_apply, smul_eq_mul] at he
      rw [hCol0, Matrix.smul_apply, (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hξ), smul_zero]
    apply hActive
    intro a b i j hij
    fin_cases a <;> fin_cases b
    · change ((gBlk g 0 0)ᴴ * gBlk g 0 0) i j = 0
      rw [hA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV]
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    · exact hZero i j hij
    · have he := congrArg star (hZero j i hij.symm)
      simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using he
    · change ((gBlk g 1 0)ᴴ * gBlk g 1 0) i j = 0
      rw [hC, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hVU]
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- An active alpha gate in the signed involution normal form. -/
def IsShiftedAlphaWitness
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ¬ IsPassiveColSlice g 0 ∧ ∃ F : ActiveSliceFormGen G g,
    ‖vecIP F.u0p F.u0m‖ < 1 ∧
    F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 ∧
    (F.V0 * G * F.V0ᴴ = G ∨ F.V0 * G * F.V0ᴴ = -G) ∧
    (∀ i, F.Wᴴ * invSectorP G i = invSectorP G i * F.Wᴴ)

/-- With a shifted alpha witness at site B, an active beta at site A
with diagonal conjugated involution has no diagonal row Gram. -/
theorem ctx_nonbipartite_activeB_alpha_betaA_diagW_no_diagonal_row
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hg : localLiftA g ∈ ctx.G)
    (hAlpha : IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h)
    (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d + γ • H) * F.W) i j = 0)
    (k : Qubit) (hRow : ∀ i j, i ≠ j → (gBlk g k 0 * (gBlk g k 1)ᴴ) i j = 0) : False := by
  obtain ⟨_, Fh, hIP', hp, hm, hV, hW⟩ := hAlpha
  obtain ⟨hPass, hNoScalar⟩ := active_beta_diagW_diagonal_row_nonscalar
    (Matrix.diagonal d + γ • H) hG hGsq g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    hActive F hIP hBeta hWdiag k hRow
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨z, hz⟩ := ctx_nonbipartite_activeB_alpha_passiveA_col_scalar ctx H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq hKern w hω hDet h gᴴ hh hg' Fh hIP' hp hm hV hW k hPass 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact hNoScalar ⟨z, hz⟩

/-- The site-B diagonal-row exclusion under a site-A alpha witness. -/
theorem ctx_nonbipartite_activeA_alpha_betaB_diagW_no_diagonal_row
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (h g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftA h ∈ ctx.G) (hg : localLiftB g ∈ ctx.G)
    (hAlpha : IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h)
    (hActive : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d + γ • H) * F.W) i j = 0)
    (k : Qubit) (hRow : ∀ i j, i ≠ j → (gBlk g k 0 * (gBlk g k 1)ᴴ) i j = 0) : False := by
  let w' : Path → ℝ := fun p => w (p.2, p.1)
  have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change ctx.ω.matrix (q, p) (s, r) = _
    rw [hω]
    simp [w', Matrix.diagonal_apply, and_comm]
  have hDet' : w' (0, 0) * w' (1, 1) - w' (0, 1) * w' (1, 0) ≠ 0 := by
    change w (0, 0) * w (1, 1) - w (1, 0) * w (0, 1) ≠ 0
    rwa [mul_comm (w (1, 0)) (w (0, 1))]
  have hh' : localLiftB h ∈ ctx.swap.G := hh
  have hg' : localLiftA g ∈ ctx.swap.G := hg
  exact ctx_nonbipartite_activeB_alpha_betaA_diagW_no_diagonal_row ctx.swap H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq (ctx_swap_strict_kernel ctx H hKern) w' hω' hDet'
    h g hh' hg' hAlpha hActive F hIP hBeta hWdiag k hRow

/-- The native shifted-involution PPT conclusion when both sites contain
an active alpha witness. -/
theorem ctx_nonbipartite_shifted_involution_ppt_of_two_alpha
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d0 i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (g₀ h₀ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg₀ : localLiftA g₀ ∈ ctx.G) (hh₀ : localLiftB h₀ ∈ ctx.G)
    (hAlphaA : IsShiftedAlphaWitness (Matrix.diagonal d0 + γ0 • H) g₀)
    (hAlphaB : IsShiftedAlphaWitness (Matrix.diagonal d0 + γ0 • H) h₀) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨hDet, hIndepB, hωB, _, _, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A₀ := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A₁ := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  have hab' : a ≠ b := fun e => hab (e ▸ hDiag b)
  have hbc' : b ≠ c := fun e => hbc (e ▸ hDiag c)
  have hca' : c ≠ a := fun e => hca (e ▸ hDiag a)
  have hCard : 3 ≤ Fintype.card (Qubit × B) := by
    have hc : ({a, b, c} : Finset (Qubit × B)).card = 3 := by simp [hab', hbc', hca'.symm]
    calc
      3 = ({a, b, c} : Finset (Qubit × B)).card := hc.symm
      _ ≤ _ := Finset.card_le_univ _
  apply ctx_nonbipartite_shifted_involution_literal_ppt_v8 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
  · intro hpass
    exact (hAlphaA.1 (hpass g₀ hg₀)).elim
  · intro hpass
    exact (hAlphaB.1 (hpass h₀ hh₀)).elim
  · intro _ _ _ g hg hPass hPassAdj hNotZ hNotProduct _ _
    obtain ⟨F, hIP, hp, hm, hV, hW⟩ := hAlphaB.2
    exact ((ctx_nonbipartite_activeB_alpha_passiveA_product_or_preservesZ ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern w hω_diag hDet h₀ g hh₀ hg
      F hIP hp hm hV hW hPass hPassAdj).elim hNotZ hNotProduct).elim
  · intro _ _ _ g hg hPass hPassAdj hNotZ hNotProduct _ _
    obtain ⟨F, hIP, hp, hm, hV, hW⟩ := hAlphaA.2
    exact ((ctx_nonbipartite_activeA_alpha_passiveB_product_or_preservesZ ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern w hω_diag hDet g₀ g hg₀ hg
      F hIP hp hm hV hW hPass hPassAdj).elim hNotZ hNotProduct).elim
  · intro g hg hAct F hIP hBeta hW hRows
    have hNo := ctx_nonbipartite_activeB_alpha_betaA_diagW_no_diagonal_row ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern w hω_diag hDet h₀ g hh₀ hg hAlphaB
      hAct F hIP hBeta hW
    exact hRows.elim (fun h => hNo 0 h.1) (fun h => hNo 1 h.2)
  · intro g hg hAct F hIP hBeta hW hRows
    have hNo := ctx_nonbipartite_activeA_alpha_betaB_diagW_no_diagonal_row ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern w hω_diag hDet g₀ g hg₀ hg hAlphaA
      hAct F hIP hBeta hW
    exact hRows.elim (fun h => hNo 0 h.1) (fun h => hNo 1 h.2)
  · intro g hg hAct F hIP hBeta _ _ hW hR0 hR1 _
    exact ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_A ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern B0 B1 hIndep hω_r2 g hg hAct
      F hIP hBeta hW hR0 hR1
  · intro g hg hAct F hIP hBeta _ _ hW hR0 hR1 _
    exact ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_B ctx H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hKern A₀ A₁ hIndepB hωB g hg hAct
      F hIP hBeta hW hR0 hR1
  · intro g hg _ F hIP hBeta hAnti hR0 hR1
    exact (ctx_connected_beta_both_row_diagonal_antipodal_false_A ctx hCard H hDiag hConn a b hab
      d0 γ0 hγ0 hG0_herm hG0_sq hH hKern g hg F hIP hBeta hAnti hR0 hR1
      p0 p1 hp0 hp1 hpSum hMargA).elim

/-- Native GIE exclusion on the same shifted two-alpha domain. -/
theorem ctx_nonbipartite_shifted_involution_not_gie_of_two_alpha
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d0 i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (g₀ h₀ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg₀ : localLiftA g₀ ∈ ctx.G) (hh₀ : localLiftB h₀ ∈ ctx.G)
    (hAlphaA : IsShiftedAlphaWitness (Matrix.diagonal d0 + γ0 • H) g₀)
    (hAlphaB : IsShiftedAlphaWitness (Matrix.diagonal d0 + γ0 • H) h₀) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_ppt_of_two_alpha ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift hKern w hw hω_diag
    B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM.matrix ρM.positive
    g₀ h₀ hg₀ hh₀ hAlphaA hAlphaB

/-- Exact shadow-kernel equality forces one population effect of the
defining operator to retain every off-diagonal graph edge. -/
theorem ctx_strictB2_defining_population_hits_all_edges
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b : Qubit × B) (hab : H a b ≠ 0) :
    ∃ k, ∀ i j, H i j ≠ 0 → compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
  have hab' : a ≠ b := fun h => hab (h ▸ hDiag b)
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  have hk : ∃ k, compressedEffect ctx.ω.matrix ctx.T k a b ≠ 0 := by
    by_contra! h
    let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single b a 1
    have hX : ∀ i, X i i = 0 := by
      intro i
      have he : ¬ (b = i ∧ a = i) := fun ⟨hb, ha⟩ => hab' (ha.trans hb.symm)
      simp [X, he]
    have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨fun k => ?_, fun c => ?_⟩
      · simpa [X, Matrix.trace_mul_single] using h k
      · simp [X, Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply_ne _ hab']
    have h0 := ((hKern X).mp hIn).2
    exact hab (by simpa [X, Matrix.trace_mul_single] using h0)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨δ, c, hForm⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern ctx.T ctx.hT_mem k
  have hc : (c : ℂ) ≠ 0 := by
    intro h
    apply hk
    simp [hForm, h, Matrix.diagonal_apply_ne _ hab']
  refine ⟨k, fun i j hij => ?_⟩
  have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
  simpa [hForm, Matrix.diagonal_apply_ne _ hne] using mul_ne_zero hc hij

/-- On a graph with edges in two components, the defining population
effects cannot each be supported in a single component. -/
theorem ctx_strictB2_defining_population_not_single_component
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b c d : Qubit × B) (hab : H a b ≠ 0) (hcd : H c d ≠ 0)
    (hSep : compOf H hH a ≠ compOf H hH c) :
    ∃ k, ∀ r : GraphComp H hH, ∃ i j,
      compOf H hH i ≠ r ∧ compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
  obtain ⟨k, hk⟩ := ctx_strictB2_defining_population_hits_all_edges ctx H hH hDiag hKern a b hab
  refine ⟨k, fun r => ?_⟩
  by_cases h : compOf H hH a = r
  · exact ⟨c, d, fun hc => hSep (h.trans hc.symm), hk c d hcd⟩
  · exact ⟨a, b, h, hk a b hab⟩


private theorem compressedEffect_product_apply
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (V : CMatrix (Qubit × B) (Qubit × B)) (k i j : Qubit × B) :
    compressedEffect ctx.ω.matrix (U ⊗ₖ V) k i j = star (V k i) * V k j := by
  let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single j i 1
  have hTrace := compressedEffect_trace_eq_diag_sum ctx.ω.matrix (U ⊗ₖ V) k X
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul] at hTrace
  have hTraceU : Matrix.trace (U * ctx.ω.matrix * Uᴴ) = 1 := by
    rw [Matrix.trace_mul_comm (U * ctx.ω.matrix) Uᴴ, ← Matrix.mul_assoc, hU, one_mul]
    exact ctx.ω.trace_one
  simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at hTrace
  change Matrix.trace (compressedEffect ctx.ω.matrix (U ⊗ₖ V) k * X) =
    Matrix.trace (U * ctx.ω.matrix * Uᴴ) * (V * X * Vᴴ) k k at hTrace
  rw [hTraceU, one_mul] at hTrace
  have hTerm : (V * X * Vᴴ) k k = V k j * star (V k i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [X, Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro m _ hm
      rw [show X = Matrix.single j i (1 : ℂ) from rfl,
        Matrix.mul_single_apply_of_ne (c := (1 : ℂ)) j i k m hm V, zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  rw [hTerm, mul_comm] at hTrace
  simpa [X, Matrix.trace_mul_single] using hTrace

/-- A two-edge path forces every mediator row of a product word to have at
most one nonzero entry. The conclusion holds for an arbitrary matter state. -/
theorem ctx_strictB2_product_mediator_row_singleton_of_path
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b c : Qubit × B) (hac : a ≠ c) (hab : H a b ≠ 0) (hbc : H b c ≠ 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (V : CMatrix (Qubit × B) (Qubit × B)) (hV : Vᴴ * V = 1) (hW : U ⊗ₖ V ∈ ctx.G)
    (k i j : Qubit × B) (hi : V k i ≠ 0) (hj : V k j ≠ 0) :
    i = j := by
  have hab' : a ≠ b := fun h => hab (h ▸ hDiag b)
  have hbc' : b ≠ c := fun h => hbc (h ▸ hDiag c)
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  choose d z hL using compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hW
  have hOff (l x y : Qubit × B) (hxy : x ≠ y) :
      star (V l x) * V l y = (z l : ℂ) * H x y := by
    have he := congrFun (congrFun (hL l) x) y
    simpa only [compressedEffect_product_apply ctx U hU V, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hxy, zero_add, Matrix.smul_apply, smul_eq_mul] using he
  have hSum : ∑ l, (z l : ℂ) = 0 := by
    have he : ∑ l, (z l : ℂ) * H a b = 0 := by
      simp_rw [← hOff _ a b hab']
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hab'] using
        congrFun (congrFun hV a) b
    exact (mul_eq_zero.mp (by rwa [Finset.sum_mul] : (∑ l, (z l : ℂ)) * H a b = 0)).resolve_right hab
  have hMinor (l : Qubit × B) :
      ((z l : ℂ) * H a b) * ((z l : ℂ) * H b c) =
        ((z l : ℂ) * H a c) * star (V l b) * V l b := by
    rw [← hOff l a b hab', ← hOff l b c hbc', ← hOff l a c hac]
    ring
  let S := Finset.univ.filter (fun l : Qubit × B => z l ≠ 0)
  have hZero (l : Qubit × B) : z l = 0 := by
    by_cases hEdge : H a c = 0
    · by_contra hz
      have hz' := Complex.ofReal_ne_zero.mpr hz
      have hm := hMinor l
      rw [hEdge, mul_zero, zero_mul, zero_mul] at hm
      exact (mul_ne_zero (mul_ne_zero hz' hab) (mul_ne_zero hz' hbc)) hm
    · by_contra hz
      have hMem : l ∈ S := by simp [S, hz]
      have hScale (m : Qubit × B) (hm : m ∈ S) :
          (z m : ℂ) * (H a b * H b c) = H a c * ((‖V m b‖ ^ 2 : ℝ) : ℂ) := by
        have hmz : (z m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa [S] using hm)
        apply mul_left_cancel₀ hmz
        have hNorm : star (V m b) * V m b = ((‖V m b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [← hNorm]
        linear_combination hMinor m
      have hSumS : ∑ m ∈ S, (z m : ℂ) = 0 := by
        rw [← hSum]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => by
          have hz0 : z m = 0 := by simpa [S] using hm
          simp [hz0]
      have hN : (∑ m ∈ S, ‖V m b‖ ^ 2) = 0 := by
        have he := Finset.sum_congr (s₁ := S) rfl (fun m hm => hScale m hm)
        rw [← Finset.sum_mul, hSumS, zero_mul, ← Finset.mul_sum, ← Complex.ofReal_sum] at he
        exact_mod_cast (mul_eq_zero.mp he.symm).resolve_left hEdge
      have hLe : ‖V l b‖ ^ 2 ≤ ∑ m ∈ S, ‖V m b‖ ^ 2 :=
        Finset.single_le_sum (f := fun m => ‖V m b‖ ^ 2) (fun m _ => sq_nonneg _) hMem
      rw [hN] at hLe
      have hzNorm : ‖V l b‖ ^ 2 = 0 := le_antisymm hLe (sq_nonneg _)
      have he := hScale l hMem
      rw [hzNorm, Complex.ofReal_zero, mul_zero] at he
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) (mul_ne_zero hab hbc)) he
  by_contra hij
  exact (mul_ne_zero (star_ne_zero.mpr hi) hj) (by simpa [hZero k] using hOff k i j hij)

/-- Two independent matter readouts isolate the conjugate of the active axis
through either input column of an arbitrary scaled-unitary block row. -/
theorem twoSite_active_conj_of_independent_readouts
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g : Qubit → CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : ∀ t, localLiftA (g t) ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (G V₀ V₁ : CMatrix (Qubit × B) (Qubit × B))
    (hV₀ : V₀ᴴ * V₀ = 1) (hV₁ : V₁ᴴ * V₁ = 1)
    (b : Qubit) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hB₀ : gBlk h b 0 = u • V₀) (hB₁ : gBlk h b 1 = v • V₁)
    (r s : Qubit → Qubit) (α β : Qubit → Qubit → ℂ)
    (hReadout : ∀ t j : Qubit,
      (w (0, j) : ℂ) • ((gBlk (g t) (s t) 0)ᴴ * gBlk (g t) (r t) 0) +
        (w (1, j) : ℂ) • ((gBlk (g t) (s t) 1)ᴴ * gBlk (g t) (r t) 1) =
      α t j • 1 + β t j • G)
    (hDet : β 0 0 * β 1 1 - β 1 0 * β 0 1 ≠ 0) :
    InStrictB2L H (V₀ᴴ * G * V₀) ∧ InStrictB2L H (V₁ᴴ * G * V₁) := by
  let β₀ (t : Qubit) := (star u * u) * β t 0
  let β₁ (t : Qubit) := (star v * v) * β t 1
  let K₀ := V₀ᴴ * G * V₀
  let K₁ := V₁ᴴ * G * V₁
  have hD (t : ℂ) : InStrictB2L H (t • 1) := by
    refine ⟨fun _ => t, 0, ?_⟩
    ext i j
    by_cases e : i = j <;> simp [e]
  have hRow (t : Qubit) : InStrictB2L H (β₀ t • K₀ + β₁ t • K₁) := by
    have hL := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω (g t) h (hg t) hh (r t) (s t) b b
    rw [hB₀, hB₁, hReadout t 0, hReadout t 1] at hL
    simp only [Matrix.conjTranspose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, hV₀, hV₁] at hL
    have hL' : InStrictB2L H
        (((star u * u) * α t 0 + (star v * v) * α t 1) • 1 +
          (β₀ t • K₀ + β₁ t • K₁)) := by
      convert hL using 1
      dsimp only [β₀, β₁, K₀, K₁]
      module
    let μ := (star u * u) * α t 0 + (star v * v) * α t 1
    have hL'' := inStrictB2L_add (hD (-μ)) hL'
    rwa [neg_smul, ← add_assoc, neg_add_cancel, zero_add] at hL''
  let Δ := β₀ 0 * β₁ 1 - β₀ 1 * β₁ 0
  have hΔ : Δ ≠ 0 := by
    have he : Δ = (star u * u) * (star v * v) * (β 0 0 * β 1 1 - β 1 0 * β 0 1) := by
      dsimp only [Δ, β₀, β₁]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hu) hu)
      (mul_ne_zero (star_ne_zero.mpr hv) hv)) hDet
  have h0 : Δ • K₀ =
      β₁ 1 • (β₀ 0 • K₀ + β₁ 0 • K₁) + (-β₁ 0) • (β₀ 1 • K₀ + β₁ 1 • K₁) := by
    dsimp only [Δ]
    module
  have h1 : Δ • K₁ =
      (-β₀ 1) • (β₀ 0 • K₀ + β₁ 0 • K₁) + β₀ 0 • (β₀ 1 • K₀ + β₁ 1 • K₁) := by
    dsimp only [Δ]
    module
  constructor
  · have hl : InStrictB2L H (Δ • K₀) := h0 ▸ inStrictB2L_add
      (inStrictB2L_smul _ (hRow 0)) (inStrictB2L_smul _ (hRow 1))
    simpa only [smul_smul, inv_mul_cancel₀ hΔ, one_smul] using inStrictB2L_smul Δ⁻¹ hl
  · have hl : InStrictB2L H (Δ • K₁) := h1 ▸ inStrictB2L_add
      (inStrictB2L_smul _ (hRow 0)) (inStrictB2L_smul _ (hRow 1))
    simpa only [smul_smul, inv_mul_cancel₀ hΔ, one_smul] using inStrictB2L_smul Δ⁻¹ hl


private theorem productLocal_unitary_kronecker
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hG : gᴴ * g = 1) (hProd : IsProductLocalA g) :
    ∃ (A : CMatrix Qubit Qubit) (V : CMatrix M M),
      Aᴴ * A = 1 ∧ Vᴴ * V = 1 ∧ g = A ⊗ₖ V := by
  obtain ⟨A, V, rfl⟩ := hProd
  obtain ⟨c, hc, hA, hV⟩ := productLocal_unitary_factors A V hG
  let t : ℝ := ∑ a : Qubit, ‖A a 0‖ ^ 2
  have ht : (t : ℂ) = c := by
    have he := congrFun (congrFun hA 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum] at he
    exact he
  have ht_pos : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun h => hc (by rw [← ht, ← h, Complex.ofReal_zero]))
  let r := Real.sqrt t
  let z : ℂ := (r : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne'
  have hzstar : star z = z := by simp [z]
  have hzc : z * z = c := by
    rw [← ht, ← Complex.ofReal_mul, Real.mul_self_sqrt ht_pos.le]
  refine ⟨z⁻¹ • A, z • V, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_smul, star_inv₀, hzstar, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hA]
    rw [← hzc]
    have he : z⁻¹ * (z⁻¹ * (z * z)) = 1 := by field_simp
    rw [he, one_smul]
  · simp only [Matrix.conjTranspose_smul, hzstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hV, ← mul_assoc, hzc, mul_inv_cancel₀ hc, one_smul]
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ = (z⁻¹ * z) * (A a b * V i j) := by rw [inv_mul_cancel₀ hz, one_mul]
      _ = _ := by ring

private theorem unitary_basis_permutation
    {M : Type*} [Fintype M] [DecidableEq M]
    (V : CMatrix M M) (hV : Vᴴ * V = 1)
    (hRow : ∀ k i j, V k i ≠ 0 → V k j ≠ 0 → i = j) :
    ∃ σ : Equiv.Perm M, ∀ k i, V k i = if k = σ i then V (σ i) i else 0 := by
  have hVr := mul_eq_one_comm.mp hV
  have hNonempty (k : M) : ∃ i, V k i ≠ 0 := by
    by_contra! he
    have h := congrFun (congrFun hVr k) k
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, he] at h
  choose f hf using hNonempty
  have hOff {k i : M} (hi : i ≠ f k) : V k i = 0 := by
    by_contra h
    exact hi (hRow k i (f k) h (hf k))
  have hinj : Function.Injective f := by
    intro k l hkl
    by_contra he
    have h := congrFun (congrFun hVr k) l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne he] at h
    rw [Finset.sum_eq_single (f k)] at h
    · rw [hkl] at h
      exact (mul_ne_zero (hkl ▸ hf k) (star_ne_zero.mpr (hf l))) h
    · intro i _ hi
      simp [hOff hi]
    · simp
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, fun k i => ?_⟩
  by_cases he : k = e.symm i
  · simp [he]
  · rw [if_neg he]
    apply hOff
    intro hi
    apply he
    exact (e.symm_apply_eq.mpr hi).symm

private theorem coordinate_sector_entry
    {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (σ : Equiv.Perm M)
    (A B : M → CMatrix Qubit Qubit) (z : M → ℂ)
    (hW : ∀ (a' b' : Qubit) (k : M) (a b : Qubit) (i : M),
      W ((a', b'), k) ((a, b), i) =
        if k = σ i then A i a' a * B i b' b * z i else 0) :
    IsMediatorSectorMonomial (HeadlineShadowGQuantumB2R3.componentProj (id : M → M)) W := by
  refine ⟨σ, A, B, fun i => Matrix.of fun _ _ => z i, fun a' b' k a b i => ?_⟩
  rw [hW]
  simp only [HeadlineShadowGQuantumB2R3.componentProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
    id_eq, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · by_cases he : k = σ i <;> simp [he]
  · intro s _ hsi
    simp [Ne.symm hsi]
  · simp

private theorem localLift_product_or_mediatorDiag_coordinate_sector
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b c : Qubit × B) (hac : a ≠ c) (hab : H a b ≠ 0) (hbc : H b c ≠ 0)
    (isA : Bool)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : (if isA then localLiftA g else localLiftB g) ∈ ctx.G)
    (hClass : IsProductLocalA g ∨ IsMediatorDiag g) :
    IsMediatorSectorMonomial
      (HeadlineShadowGQuantumB2R3.componentProj (id : Qubit × B → Qubit × B))
      (if isA then localLiftA g else localLiftB g) := by
  obtain hProd | ⟨A, hA⟩ := hClass
  · have hUnit : gᴴ * g = 1 := by
      cases isA
      · exact localLiftB_unitary_left _ (ctx.hG_unit _ hg).1
      · exact localLiftA_unitary_left _ (ctx.hG_unit _ hg).1
    obtain ⟨A, V, hA, hV, rfl⟩ := productLocal_unitary_kronecker g hUnit hProd
    let P := if isA then A ⊗ₖ (1 : CMatrix Qubit Qubit) else (1 : CMatrix Qubit Qubit) ⊗ₖ A
    have hP : Pᴴ * P = 1 := by
      cases isA <;>
        simp [P, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA]
    have hEq : (if isA then localLiftA (A ⊗ₖ V) else localLiftB (A ⊗ₖ V)) = P ⊗ₖ V := by
      ext ⟨⟨r₁, r₂⟩, k⟩ ⟨⟨s₁, s₂⟩, i⟩
      cases isA <;> simp [P, localLiftA_apply, localLiftB_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hEq] at hg ⊢
    obtain ⟨σ, hσ⟩ := unitary_basis_permutation V hV fun k i j =>
      ctx_strictB2_product_mediator_row_singleton_of_path ctx H hH hDiag hKern
        a b c hac hab hbc P hP V hV hg k i j
    apply coordinate_sector_entry _ σ
      (fun _ => if isA then A else 1) (fun _ => if isA then 1 else A) (fun i => V (σ i) i)
    intro r₁ r₂ k s₁ s₂ i
    simp only [Matrix.kroneckerMap_apply, hσ k i]
    cases isA <;> simp [P, Matrix.kroneckerMap_apply, mul_ite]
  · apply coordinate_sector_entry _ (Equiv.refl _)
      (fun i => if isA then A i else 1) (fun i => if isA then 1 else A i) (fun _ => 1)
    intro r₁ r₂ k s₁ s₂ i
    cases isA <;> simp [localLiftA_apply, localLiftB_apply, hA, Matrix.one_apply]


private theorem coordinate_projector_partition
    {M : Type*} [Fintype M] [DecidableEq M] :
    let P := HeadlineShadowGQuantumB2R3.componentProj (id : M → M)
    (∀ s, (P s)ᴴ = P s) ∧ (∀ s, P s * P s = P s) ∧
      (∀ s t, s ≠ t → P s * P t = 0) ∧ (∑ s, P s = 1) := by
  intro P
  refine ⟨fun s => HeadlineShadowGQuantumB2R3.componentProj_conjTranspose _ s, ?_, ?_, ?_⟩
  · intro s
    simp only [P, HeadlineShadowGQuantumB2R3.componentProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases he : i = s <;> simp [he]
  · intro s t hst
    simp only [P, HeadlineShadowGQuantumB2R3.componentProj, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases he : i = s
    · subst i
      simp [hst]
    · simp [he]
  · ext i j
    simp only [P, HeadlineShadowGQuantumB2R3.componentProj, Matrix.sum_apply, Matrix.diagonal_apply,
      Matrix.one_apply, id_eq]
    by_cases he : i = j
    · subst j
      simp only [if_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    · simp [he]

private theorem localCircuit_product_or_mediatorDiag_coordinate_sector
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b c : Qubit × B) (hac : a ≠ c) (hab : H a b ≠ 0) (hbc : H b c ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hClass : ∀ l ∈ word, match l with
      | .siteA g | .siteB g => IsProductLocalA g ∨ IsMediatorDiag g) :
    IsMediatorSectorMonomial
      (HeadlineShadowGQuantumB2R3.componentProj (id : Qubit × B → Qubit × B))
      (localCircuit word) := by
  obtain ⟨_, hPi, hPo, hPs⟩ := coordinate_projector_partition (M := Qubit × B)
  rw [localCircuit_eq_reverse_prod]
  apply isMediatorSectorMonomial_list_prod _ hPi hPo hPs
  intro W hW
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hW
  have hIn := List.mem_reverse.mp hl
  have hcL := hClass l hIn
  have hWL := hMem l hIn
  cases l with
  | siteA g =>
      exact localLift_product_or_mediatorDiag_coordinate_sector ctx H hH hDiag hKern
        a b c hac hab hbc true g hWL hcL
  | siteB g =>
      exact localLift_product_or_mediatorDiag_coordinate_sector ctx H hH hDiag hKern
        a b c hac hab hbc false g hWL hcL

/-- Product and coordinate-controlled letters share a single coordinate
partition on any strict shadow graph containing a two-edge path. -/
theorem ctx_strictB2_product_or_mediatorDiag_sep_of_path
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b c : Qubit × B) (hac : a ≠ c) (hab : H a b ≠ 0) (hbc : H b c ≠ 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hClass : ∀ l ∈ word, match l with
      | .siteA g | .siteB g => IsProductLocalA g ∨ IsMediatorDiag g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  obtain ⟨hPh, _, hPo, _⟩ := coordinate_projector_partition (M := Qubit × B)
  rw [hω]
  exact isMediatorSectorMonomial_sep _ hPh hPo _ (localCircuit_product_or_mediatorDiag_coordinate_sector
    ctx H hH hDiag hKern a b c hac hab hbc word hMem hClass) w hw ρM hρM

private theorem graph_component_contains_two_edge_path
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : M // compOf H hH i = r}) :
    ∃ a b c : M, a ≠ c ∧ H a b ≠ 0 ∧ H b c ≠ 0 := by
  obtain ⟨a, b, hab_ne, hab⟩ := restrictH_exists_offdiag_ne_zero H hH r (by omega)
  have hAB : graphAdj H a.1 b.1 := ⟨fun he => hab_ne (Subtype.ext he), hab⟩
  have hBA := graphAdj_symm H hH hAB
  by_contra! hNo
  have hA (i : M) (hi : graphAdj H a.1 i) : i = b.1 := by
    by_contra h
    exact hi.2 (hNo b.1 a.1 i (Ne.symm h) hBA.2)
  have hB (i : M) (hi : graphAdj H b.1 i) : i = a.1 := by
    by_contra h
    exact hi.2 (hNo a.1 b.1 i (Ne.symm h) hAB.2)
  have hReach (i : M) (hi : graphReach H a.1 i) : i = a.1 ∨ i = b.1 := by
    induction hi with
    | refl => exact Or.inl rfl
    | @tail y z _ hz ih =>
      rcases ih with h | h
      · exact Or.inr (hA z (h ▸ hz))
      · exact Or.inl (hB z (h ▸ hz))
  let f : Qubit → {i : M // compOf H hH i = r} := fun q => if q = 0 then a else b
  have hf : Function.Surjective f := by
    intro x
    have hx := (compOf_eq_iff H hH a.1 x.1).mp (a.2.trans x.2.symm)
    rcases hReach x.1 hx with he | he
    · exact ⟨0, by simpa [f] using (Subtype.ext he).symm⟩
    · exact ⟨1, by simpa [f] using (Subtype.ext he).symm⟩
  have hLe := Fintype.card_le_of_surjective f hf
  simp at hLe
  omega

private theorem coordinate_sector_localize
    {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) (W : CMatrix (Whole M) (Whole M))
    (hW : IsMediatorSectorMonomial (HeadlineShadowGQuantumB2R3.componentProj (id : M → M)) W) :
    ∃ (P_in P_out : M → CMatrix M M),
      (∑ s, P_in s = HeadlineShadowGQuantumB2R3.componentProj comp r) ∧
      (∀ s, (P_out s)ᴴ = P_out s) ∧
      (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
      IsCompLocalizedSectorMonomial P_in P_out W := by
  let P := HeadlineShadowGQuantumB2R3.componentProj (id : M → M)
  let C := HeadlineShadowGQuantumB2R3.componentProj comp r
  obtain ⟨hPh, _, hPo, hPsum⟩ := coordinate_projector_partition (M := M)
  have hSum : ∑ s, P s * C = C := by rw [← Finset.sum_mul, hPsum, Matrix.one_mul]
  obtain ⟨σ, A, B, V, hW⟩ := hW
  refine ⟨fun s => P s * C, P, hSum, hPh, hPo, σ, A, B, V, ?_⟩
  intro a' b' k a b i
  rw [hSum, show (1 : CMatrix Path Path) ⊗ₖ C =
     Matrix.diagonal (fun p : Whole M => if comp p.2 = r then (1 : ℂ) else 0) from ?_,
     Matrix.mul_diagonal, hW, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [← Matrix.mul_assoc]
    rw [show C = Matrix.diagonal (fun x : M => if comp x = r then (1 : ℂ) else 0) from rfl]
    rw [Matrix.mul_diagonal, mul_assoc]
  · ext ⟨p, m⟩ ⟨q, n⟩
    by_cases hp : p = q <;> by_cases hm : m = n <;>
      simp [C, HeadlineShadowGQuantumB2R3.componentProj, Matrix.kroneckerMap_apply, hp, hm]

/-- On a large input component, a circuit of product and coordinate-controlled
letters supplies the localized-sector alternative of the mixed-component master.
The output sectors are indexed by the transported coordinates. -/
theorem ctx_strictB2_product_or_mediatorDiag_component_localized
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hClass : ∀ l ∈ word, match l with
      | .siteA g | .siteB g => IsProductLocalA g ∨ IsMediatorDiag g) :
    ∃ (P_in P_out : (Qubit × B) → CMatrix (Qubit × B) (Qubit × B)),
      (∑ s, P_in s = HeadlineShadowGQuantumB2R3.componentProj (compOf H hH) r) ∧
      (∀ s, (P_out s)ᴴ = P_out s) ∧
      (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
      IsCompLocalizedSectorMonomial P_in P_out (localCircuit word) := by
  obtain ⟨a, b, c, hac, hab, hbc⟩ := graph_component_contains_two_edge_path H hH r hCard
  exact coordinate_sector_localize (compOf H hH) r _
    (localCircuit_product_or_mediatorDiag_coordinate_sector ctx H hH hDiag hKern
      a b c hac hab hbc word hMem hClass)

private def fractionalOrbitGate : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
  fun (a, i) (b, j) =>
    match a.val, b.val, i.val, j.val with
    | 0, 0, 1, 1 | 0, 1, 1, 0 | 1, 0, 0, 1
    | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 => -(1 / 2 : ℂ)
    | _, _, 0, 0 | _, _, 0, 1 | _, _, 1, 0 | _, _, 1, 1 => (1 / 2 : ℂ)
    | 0, 0, 2, 2 | 0, 0, 3, 3 | 1, 1, 2, 2 | 1, 1, 3, 3 => 1
    | _, _, _, _ => 0

set_option maxHeartbeats 3600000 in
private theorem fractionalOrbitGate_sq : fractionalOrbitGate * fractionalOrbitGate = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [fractionalOrbitGate, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.one_apply, Fin.val_eq_val]

set_option maxHeartbeats 1200000 in
private theorem fractionalOrbitGate_passive (a : Qubit) :
    IsPassiveColSlice fractionalOrbitGate a := by
  intro r s i j hij
  fin_cases a <;> fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [fractionalOrbitGate, gBlk, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val]

set_option maxHeartbeats 1200000 in
private theorem fractionalOrbitGate_pop (a : Qubit) (k i j : Fin 4) (hij : i ≠ j) :
    (∑ r : Qubit, star (gBlk fractionalOrbitGate r a k i) * gBlk fractionalOrbitGate r a k j) = 0 := by
  fin_cases a <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [fractionalOrbitGate, gBlk, Fin.sum_univ_two, Complex.star_def, map_ofNat, Fin.val_eq_val]

private def fractionalOrbitPairReadout
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (w : Path → ℝ) :
    CMatrix (Fin 4) (Fin 4) :=
  ∑ b : Qubit, (gBlk g 0 b)ᴴ *
    (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g 1 a)ᴴ * gBlk g 0 a)) * gBlk g 0 b

set_option maxHeartbeats 1200000 in
private theorem fractionalOrbitGate_two_site_readout (w : Path → ℝ) :
    fractionalOrbitPairReadout fractionalOrbitGate w =
      ((∑ p : Path, (w p : ℂ)) / 4) •
        (Matrix.single 0 1 1 + Matrix.single 1 0 1 : CMatrix (Fin 4) (Fin 4)) := by
  let Z : CMatrix (Fin 4) (Fin 4) :=
    Matrix.diagonal (fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0)
  let X : CMatrix (Fin 4) (Fin 4) := Matrix.single 0 1 1 + Matrix.single 1 0 1
  have hCol (a : Qubit) :
      (gBlk fractionalOrbitGate 1 a)ᴴ * gBlk fractionalOrbitGate 0 a = (1 / 2 : ℂ) • Z := by
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [fractionalOrbitGate, gBlk, Z, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val]
  have hConj (b : Qubit) :
      (gBlk fractionalOrbitGate 0 b)ᴴ * Z * gBlk fractionalOrbitGate 0 b = (1 / 2 : ℂ) • X := by
    ext i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [fractionalOrbitGate, gBlk, Z, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.single_apply, Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val] <;> decide
  have hAt (b : Qubit) :
      (gBlk fractionalOrbitGate 0 b)ᴴ *
        (∑ a : Qubit, (w (a, b) : ℂ) •
          ((gBlk fractionalOrbitGate 1 a)ᴴ * gBlk fractionalOrbitGate 0 a)) *
          gBlk fractionalOrbitGate 0 b = ∑ a : Qubit, ((w (a, b) : ℂ) / 4) • X := by
    simp only [hCol, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hConj]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ring
  unfold fractionalOrbitPairReadout
  simp_rw [hAt]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  module

private theorem fractionalOrbitGate_pair_not_in_shadow (w : Path → ℝ) (hW : ∑ p, w p = 1)
    (H : CMatrix (Fin 4) (Fin 4))
    (i j : Fin 4) (hij : i ≠ j) (h01 : (i, j) ≠ (0, 1)) (h10 : (i, j) ≠ (1, 0))
    (hH : H i j ≠ 0) : ¬ InStrictB2L H (fractionalOrbitPairReadout fractionalOrbitGate w) := by
  rintro ⟨d, z, he⟩
  rw [fractionalOrbitGate_two_site_readout, ← Complex.ofReal_sum, hW, Complex.ofReal_one] at he
  have he0 := congrFun (congrFun he i) j
  have h01' : ¬ (0 = i ∧ 1 = j) := fun h => h01 (Prod.ext h.1.symm h.2.symm)
  have h10' : ¬ (1 = i ∧ 0 = j) := fun h => h10 (Prod.ext h.1.symm h.2.symm)
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, h01', h10', if_false,
    add_zero, Matrix.diagonal_apply_ne _ hij, zero_add, smul_eq_mul, mul_zero] at he0
  have hz : z = 0 := (mul_eq_zero.mp he0.symm).resolve_right hH
  have he1 := congrFun (congrFun he 0) 1
  norm_num [Matrix.single_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 1),
    hz, Fin.val_eq_val] at he1

set_option maxHeartbeats 1000000 in
/-- A two-coordinate mixing block can have fractional column norms even
for a passive involution whose separate column populations are diagonal.
Using the same gate at both sites, the mixed matter readout is supported
on that pair and fails the shadow law as soon as the graph has another edge. -/
theorem passive_fractional_orbit_counterexample :
    ∃ g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4),
      gᴴ = g ∧ g * g = 1 ∧ IsPassiveLocalA g ∧
      (∀ (a : Qubit) (k i j : Fin 4), i ≠ j →
        (∑ r : Qubit, star (gBlk g r a k i) * gBlk g r a k j) = 0) ∧
      ((gBlk g 0 0)ᴴ * gBlk g 0 0) 0 0 = (1 / 2 : ℂ) ∧
      ((gBlk g 0 0)ᴴ * gBlk g 0 0) 1 1 = (1 / 2 : ℂ) ∧
      (∀ (V : CMatrix (Fin 4) (Fin 4)) (u : Fin 4 → ℂ),
        gBlk g 0 0 = V * Matrix.diagonal u → V 0 0 ≠ 0 ∧ V 0 1 ≠ 0) ∧
      (∀ (w : Path → ℝ), (∑ p, w p = 1) → ∀ H : CMatrix (Fin 4) (Fin 4),
        ∀ i j, i ≠ j → (i, j) ≠ (0, 1) → (i, j) ≠ (1, 0) → H i j ≠ 0 →
          ¬ InStrictB2L H (fractionalOrbitPairReadout g w)) := by
  let g := fractionalOrbitGate
  have hgH : gᴴ = g := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [g, fractionalOrbitGate, Matrix.conjTranspose_apply, Complex.star_def, map_ofNat, Fin.val_eq_val]
  refine ⟨g, hgH, fractionalOrbitGate_sq, ⟨fractionalOrbitGate_passive 0,
    fractionalOrbitGate_passive 1⟩, fractionalOrbitGate_pop, ?_, ?_, ?_,
    fractionalOrbitGate_pair_not_in_shadow⟩
  · norm_num [g, fractionalOrbitGate, gBlk, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val]
  · norm_num [g, fractionalOrbitGate, gBlk, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Complex.star_def, map_ofNat, Fin.val_eq_val]
  · intro V u h
    constructor
    · intro hz
      have he := congrFun (congrFun h 0) 0
      norm_num [g, fractionalOrbitGate, gBlk, Matrix.mul_diagonal, hz] at he
    · intro hz
      have he := congrFun (congrFun h 0) 1
      norm_num [g, fractionalOrbitGate, gBlk, Matrix.mul_diagonal, hz] at he

private theorem unit_phase_re_lt_one (z : ℂ) (hu : z * star z = 1) (hne : z ≠ 1) :
    z.re < 1 := by
  have hNorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg Complex.re hu
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re] at h
    nlinarith
  have hLe : z.re ≤ 1 := by
    by_contra! h
    nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  apply lt_of_le_of_ne hLe
  intro h
  apply hne
  have hi : z.im = 0 := by
    have h0 : z.im ^ 2 = 0 := by rw [h] at hNorm; linarith
    exact sq_eq_zero_iff.mp h0
  exact Complex.ext (by simpa using h) (by simpa using hi)

/-- The two population cross-entries between distinct nonextremal
spectral levels cannot have the same coefficient in the mixed beta form. -/
theorem mixed_beta_cross_spectral_coefficients_ne
    (x y μ : ℂ) (hy : y ≠ 0) (hxy : y * star x = -(x * star y))
    (hμ : μ * star μ = 1) (hμne : μ ≠ 1)
    (ε s t : ℝ) (hε : ε ≠ 0) (hst : s ≠ t) :
    let z (d v : ℝ) := x + y * star μ * (d : ℂ) + (ε : ℂ) * y * (1 - star μ) * (v : ℂ)
    z 1 s * star (z (-1) t) ≠ z 1 t * star (z (-1) s) := by
  let A := y * star μ
  let B := (ε : ℂ) * y * (1 - star μ)
  intro z
  have hStar (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  have hDifference : z 1 s * star (z (-1) t) - z 1 t * star (z (-1) s) =
      ((s : ℂ) - (t : ℂ)) * (B * star (x - A) - (x + A) * star B) := by
    dsimp only [z, A, B]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg,
      star_add, star_sub, star_neg, star_mul', star_one, star_star, hStar]
    ring
  have hFactor : B * star (x - A) - (x + A) * star B =
      (ε : ℂ) * (2 - μ - star μ) * ((y - x) * star y) := by
    dsimp only [A, B]
    simp only [star_sub, star_mul', star_one, star_star, hStar]
    linear_combination (ε : ℂ) * (1 - star μ) * hxy +
      2 * (ε : ℂ) * y * star y * hμ
  have hD : 2 - μ - star μ ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    have hlt := unit_phase_re_lt_one μ hμ hμne
    norm_num [Complex.sub_re, Complex.star_def, Complex.conj_re] at h
    linarith
  have hyx : y - x ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have h0 : (2 : ℂ) * x * star x = 0 := by
      rw [he] at hxy
      linear_combination hxy
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (he ▸ hy)) (star_ne_zero.mpr (he ▸ hy))) h0
  rw [← sub_ne_zero, hDifference, hFactor]
  exact mul_ne_zero (sub_ne_zero.mpr (fun h => hst (Complex.ofReal_injective h)))
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) hD)
      (mul_ne_zero hyx (star_ne_zero.mpr hy)))

/-- A population cross-entry between an extremal and an interior spectral
level cannot vanish when the common-row weight is at least one half. -/
theorem mixed_beta_extreme_cross_coefficient_ne
    (α κ b t : ℝ) (hSum : α + κ = 1) (hα : 1 / 2 ≤ α) (hb : 0 < b) (ht : 0 < t)
    (L μ : ℂ) (hLunit : L * star L = 1) (hL : L ≠ 1)
    (hμunit : μ * star μ = 1) (hμ : μ ≠ 1) :
    (α : ℂ) + (κ : ℂ) * L + ((b * t : ℝ) : ℂ) * (1 - L) * (1 - μ) ≠ 0 := by
  intro he
  have hFirst : (1 - star L) * ((α : ℂ) + (κ : ℂ) * L) =
      (α : ℂ) * (1 - star L) + (κ : ℂ) * (L - 1) := by
    have h := congrArg (fun z : ℂ => (κ : ℂ) * z) hLunit
    dsimp only at h
    linear_combination -h
  have hSecond : (1 - star L) * (((b * t : ℝ) : ℂ) * (1 - L) * (1 - μ)) =
      ((2 * (1 - L.re) * b * t : ℝ) : ℂ) * (1 - μ) := by
    have hNorm : (1 - star L) * (1 - L) = ((2 * (1 - L.re) : ℝ) : ℂ) := by
      have hSumL : L + star L = ((2 * L.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [two_mul]
        · simp
      push_cast at hSumL ⊢
      linear_combination hLunit - hSumL
    rw [show (1 - star L) * (((b * t : ℝ) : ℂ) * (1 - L) * (1 - μ)) =
        ((1 - star L) * (1 - L)) * ((b * t : ℝ) : ℂ) * (1 - μ) by ring, hNorm]
    push_cast
    ring
  have h := congrArg (fun z : ℂ => (1 - star L) * z) he
  dsimp only at h
  rw [mul_add, hFirst, hSecond, mul_zero] at h
  have hRe := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re,
    Complex.star_def, Complex.conj_re, Complex.zero_re] at hRe
  have hLlt := unit_phase_re_lt_one L hLunit hL
  have hμlt := unit_phase_re_lt_one μ hμunit hμ
  have hPos : 0 < (1 - L.re) * (α - κ + 2 * b * t * (1 - μ.re)) := by
    refine mul_pos (sub_pos.mpr hLlt) (add_pos_of_nonneg_of_pos (by linarith) ?_)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hb) ht) (sub_pos.mpr hμlt)
  have hZero : (1 - L.re) * (α - κ + 2 * b * t * (1 - μ.re)) = 0 := by
    linear_combination hRe
  linarith

/-- Concentration at one squared spectral level forces a scalar
anticommutator with the diagonal conjugate. A triangle rules this out. -/
private theorem triangle_mixed_beta_scalar_anticommutator_square_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G K Q : CMatrix M M) (hG : G * G = 1) (hK : K * K = 1) (hKh : Kᴴ = K)
    (hQl : Qᴴ * Q = 1) (hQr : Q * Qᴴ = 1)
    (a b z : ℂ) (hQ : Q = a • 1 + b • K)
    (hPhase : a * star b + b * star a = 0)
    (hDiag : ∀ i j, i ≠ j → (Q * G * Qᴴ) i j = 0)
    (hS : (((1 / 2 : ℂ) • (G * K + K * G)) *
          ((1 / 2 : ℂ) • (G * K + K * G))) = z • 1)
    (i j k : M) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hGij : G i j ≠ 0) (hGjk : G j k ≠ 0) (hGki : G k i ≠ 0) : False := by
  let T := G * K + K * G
  have hTsq : T * T = (4 * z) • 1 := by
    have h := congrArg (fun X : CMatrix M M => (4 : ℂ) • X) hS
    change (4 : ℂ) • (((1 / 2 : ℂ) • T) * ((1 / 2 : ℂ) • T)) = _ at h
    simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (4 : ℂ) * (1 / 2 * (1 / 2)) = 1 by
      norm_num, one_smul] using h
  have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hG, one_mul]
  have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hK, one_mul]
  have hAlt : G * (K * (G * K)) + K * (G * (K * G)) = (4 * z - 2) • 1 := by
    have hEq : T * T = (G * (K * (G * K)) + K * (G * (K * G))) +
        (2 : ℂ) • 1 := by
      simp only [T, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hGG, hKK, hG, hK]
      module
    rw [hEq] at hTsq
    rw [sub_smul, ← hTsq, add_sub_cancel_right]
  let D := Q * G * Qᴴ
  have hD : D = (a * star a) • G + (a * star b) • (G * K) +
      (b * star a) • (K * G) + (b * star b) • (K * (G * K)) := by
    simp only [D, hQ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hKh, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_one, one_mul]
    module
  have hAnti : G * D + D * G = (2 * (a * star a) + (b * star b) * (4 * z - 2)) • 1 := by
    rw [hD]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hGG, hG, Matrix.mul_one]
    calc
      _ = (2 * (a * star a)) • (1 : CMatrix M M) +
          (a * star b + b * star a) • (K + G * (K * G)) +
          (b * star b) • (G * (K * (G * K)) + K * (G * (K * G))) := by module
      _ = _ := by rw [hPhase, zero_smul, add_zero, hAlt, smul_smul, ← add_smul]
  exact diagonal_involution_scalar_anticomm_false G D hDiag
    (unitary_conj_sq Q G hQl hQr hG) i j k hij hjk hki hGij hGjk hGki _ hAnti

/-- If the rows of the normalized mediator factor concentrate on squared
spectral levels, the shifted mixed beta form is impossible on a triangle. -/
theorem triangle_mixed_beta_diagonal_spectral_square_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G K Q U V : CMatrix M M) (hG : G * G = 1) (hGh : Gᴴ = G)
    (hConn : IsConnectedGraph G) (hK : K * K = 1) (hKh : Kᴴ = K)
    (hQl : Qᴴ * Q = 1) (hQr : Q * Qᴴ = 1) (hV : Vᴴ * V = 1)
    (a b x y ε : ℂ) (hQ : Q = a • 1 + b • K) (hU : U = x • 1 + y • G)
    (hPhase : a * star b + b * star a = 0) (hε : ε ≠ 0)
    (hRow : V * (U * K * Uᴴ) * Vᴴ = ε • G)
    (hDiag : ∀ i j, i ≠ j → (Q * G * Qᴴ) i j = 0)
    (hRows : let S := (1 / 2 : ℂ) • (G * K + K * G)
      ∀ i j, i ≠ j → (V * (S * S) * Vᴴ) i j = 0)
    (i j k : M) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hGij : G i j ≠ 0) (hGjk : G j k ≠ 0) (hGki : G k i ≠ 0) : False := by
  letI : Nonempty M := ⟨i⟩
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  let L := V * (S * S) * Vᴴ
  have hSG : Commute S G := by
    show S * G = G * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc G G K, Matrix.mul_assoc K G G, hG, one_mul, mul_one, add_comm,
      Matrix.mul_assoc G K G]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc G K K, ← Matrix.mul_assoc K K G, hK, one_mul, mul_one, add_comm,
      Matrix.mul_assoc K G K]
  have hSU : Commute S U := by
    show S * U = U * S
    simp only [hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hSG.eq]
  have hSU' : Commute S Uᴴ := by
    show S * Uᴴ = Uᴴ * S
    simp only [hU, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hGh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hSG.eq]
  have hComm := (hSU.mul_right hSK).mul_right hSU'
  have hSComm : (S * S) * (U * K * Uᴴ) = (U * K * Uᴴ) * (S * S) :=
    (hComm.mul_left hComm).eq
  have hConj : L * (V * (U * K * Uᴴ) * Vᴴ) = (V * (U * K * Uᴴ) * Vᴴ) * L := by
    calc
      _ = V * ((S * S) * (U * K * Uᴴ)) * Vᴴ := by
        simp only [L, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul]
      _ = V * ((U * K * Uᴴ) * (S * S)) * Vᴴ := by rw [hSComm]
      _ = _ := by simp only [L, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul]
  rw [hRow, Matrix.mul_smul, Matrix.smul_mul] at hConj
  have hLG : L * G = G * L := by
    ext m n
    have h := congrFun (congrFun hConj m) n
    exact mul_left_cancel₀ hε h
  have hL : L = Matrix.diagonal (fun m => L m m) := by
    ext m n
    by_cases e : m = n
    · subst n
      simp
    · rw [Matrix.diagonal_apply_ne _ e]
      exact hRows m n e
  obtain ⟨z, hz⟩ := strictB2_diagonal_normal_scalar_on_connected G hConn (fun _ => 0) 1
    one_ne_zero (fun m => L m m) (by simpa only [Matrix.diagonal_zero, one_smul, zero_add, ← hL] using hLG)
  have hLz : L = z • 1 := by
    rw [hL]
    ext m n
    by_cases e : m = n <;> simp [e, hz]
  have hS : S * S = z • 1 := by
    have h := congrArg (fun A : CMatrix M M => Vᴴ * A * V) hLz
    change Vᴴ * (V * (S * S) * Vᴴ) * V = _ at h
    simpa only [← Matrix.mul_assoc Vᴴ V, Matrix.mul_assoc, hV, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul] using h
  exact triangle_mixed_beta_scalar_anticommutator_square_false
    G K Q hG hK hKh hQl hQr a b z hQ hPhase hDiag hS i j k hij hjk hki hGij hGjk hGki

private def betaCounterV (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (6 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 1
    | 0, 2 => -t
    | 0, 3 => t
    | 1, 0 => 1
    | 1, 1 => 5
    | 1, 2 => t
    | 1, 3 => -t
    | 2, 0 => t
    | 2, 1 => -t
    | 2, 2 => 5
    | 2, 3 => 1
    | 3, 0 => -t
    | 3, 1 => t
    | 3, 2 => 1
    | _, _ => 5)

private def betaCounterG (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (81 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 80
    | 0, 2 => 4*t
    | 0, 3 => -4*t
    | 1, 0 => 80
    | 1, 1 => 1
    | 1, 2 => -4*t
    | 1, 3 => 4*t
    | 2, 0 => 4*t
    | 2, 1 => -4*t
    | 2, 2 => -1
    | 2, 3 => -80
    | 3, 0 => -4*t
    | 3, 1 => 4*t
    | 3, 2 => -80
    | _, _ => -1)

private def betaCounterA (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (54 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 49
    | 0, 2 => -7*t
    | 0, 3 => 7*t
    | 1, 0 => 49
    | 1, 1 => 5
    | 1, 2 => 7*t
    | 1, 3 => -7*t
    | 2, 0 => -7*t
    | 2, 1 => 7*t
    | 2, 2 => -5
    | 2, 3 => -49
    | 3, 0 => 7*t
    | 3, 1 => -7*t
    | 3, 2 => -49
    | _, _ => -5)

private def betaCounterT : CMatrix (Fin 4) (Fin 4) :=
  Matrix.diagonal fun i => if i.val < 2 then 1 else -1

set_option maxHeartbeats 1800000 in
private theorem betaCounter_matrices (t : ℂ) (ht : t ^ 2 = 5) (hstar : star t = t) :
    let V := betaCounterV t
    let G := betaCounterG t
    let A := betaCounterA t
    let T := betaCounterT
    Vᴴ * V = 1 ∧ Gᴴ = G ∧ G * G = 1 ∧ Aᴴ = A ∧ A = V * G ∧
      Vᴴ = T * V * T ∧ A * Vᴴ = Vᴴ * (T * V) := by
  intro V G A T
  have hstar' : (starRingEnd ℂ) t = t := hstar
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [V, G, A, T, betaCounterV, betaCounterG, betaCounterA, betaCounterT,
      Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.smul_apply, Complex.star_def,
      map_ofNat, hstar', Fin.sum_univ_four, Fin.val_eq_val] <;>
    ring_nf <;> norm_num [ht]

set_option maxHeartbeats 1500000 in
private theorem betaCounter_population (t : ℂ) (ht : t ^ 2 = 5) (hstar : star t = t)
    (k : Fin 4) :
    InStrictB2L (betaCounterG t)
      (((7 / 16 : ℂ)) • popRowProjector (betaCounterV t) k +
        (9 / 128 : ℂ) • popRowProjector (betaCounterA t) k +
        (63 / 128 : ℂ) • popRowProjector (betaCounterV t)ᴴ k) := by
  let E := (7 / 16 : ℂ) • popRowProjector (betaCounterV t) k +
    (9 / 128 : ℂ) • popRowProjector (betaCounterA t) k +
    (63 / 128 : ℂ) • popRowProjector (betaCounterV t)ᴴ k
  let c : ℂ := if k.val < 2 then 35 / 256 else -(35 / 256)
  have hstar' : (starRingEnd ℂ) t = t := hstar
  refine ⟨fun i => E i i - c * betaCounterG t i i, c, ?_⟩
  ext i j
  by_cases he : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      sub_add_cancel]
    rfl
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ he, zero_add,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num at he <;>
      norm_num [betaCounterV, betaCounterA, betaCounterG, c, popRowProjector, popRow, ketBra,
        Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.star_def, map_ofNat, hstar'] <;>
      ring_nf <;> norm_num [ht]

private theorem betaCounter_parameters :
    ∃ p r s : ℝ, 0 < p ∧ p < 1 ∧ 0 < r ∧ 0 < s ∧ r * r + s * s = 1 ∧
      p * (r * r) + (1 - p) * (s * s) = 7 / 16 ∧
      p * (s * s) = 9 / 128 ∧ (1 - p) * (r * r) = 63 / 128 := by
  let d := Real.sqrt 217
  have hd : d ^ 2 = 217 := Real.sq_sqrt (by norm_num)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd20 : d < 20 := by nlinarith [sq_nonneg (d - 20)]
  let p := (37 - d) / 128
  let t := (91 - d) / 128
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : 0 < 1 - t := by dsimp [t]; linarith
  let r := Real.sqrt t
  let s := Real.sqrt (1 - t)
  have hr : r * r = t := Real.mul_self_sqrt ht.le
  have hs : s * s = 1 - t := Real.mul_self_sqrt ht'.le
  refine ⟨p, r, s, by dsimp [p]; linarith, by dsimp [p]; linarith,
    Real.sqrt_pos.mpr ht, Real.sqrt_pos.mpr ht', ?_, ?_, ?_, ?_⟩
  · rw [hr, hs]; ring
  · rw [hr, hs]
    dsimp [p, t]
    nlinarith
  · rw [hs]
    dsimp [p, t]
    nlinarith
  · rw [hr]
    dsimp [p, t]
    nlinarith

private theorem betaCounterT_properties :
    betaCounterTᴴ = betaCounterT ∧ betaCounterT * betaCounterT = 1 := by
  constructor
  · rw [betaCounterT, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i.val < 2 <;> simp [hi]
  · rw [betaCounterT, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem real_scaled_unitary_gram
    {M : Type*} [Fintype M] [DecidableEq M] (A : CMatrix M M) (hA : Aᴴ * A = 1) (s : ℝ) :
    ((s : ℂ) • A)ᴴ * ((s : ℂ) • A) = ((s * s : ℝ) : ℂ) • 1 := by
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hA, Complex.ofReal_mul]

/-- A shifted connected involution with a triangle admits a mixed-row beta
involution at the level of the single-site laws. The four blocks below
certify a self-adjoint unitary, scalar column norms, a non-diagonal first
column Gram, a diagonal second column Gram, and full population membership.
The two-element group therefore also passes the adjoint and power probes. -/
theorem shifted_mixed_beta_single_site_counterexample :
    ∃ (p r s : ℝ), 0 < p ∧ p < 1 ∧ 0 < r ∧ 0 < s ∧ r * r + s * s = 1 ∧
      ∃ (G T A B C E : CMatrix (Fin 4) (Fin 4)),
        Gᴴ = G ∧ G * G = 1 ∧ IsConnectedGraph G ∧ G 0 0 ≠ 0 ∧
        G 0 1 ≠ 0 ∧ G 1 2 ≠ 0 ∧ G 2 0 ≠ 0 ∧
        (∀ i j, i ≠ j → T i j = 0) ∧ T * T = 1 ∧
        Aᴴ = A ∧ B = Cᴴ ∧ Eᴴ = E ∧
        Aᴴ * A = ((s * s : ℝ) : ℂ) • 1 ∧ Bᴴ * B = ((r * r : ℝ) : ℂ) • 1 ∧
        Cᴴ * C = ((r * r : ℝ) : ℂ) • 1 ∧ Eᴴ * E = ((s * s : ℝ) : ℂ) • 1 ∧
        Aᴴ * B + Cᴴ * E = 0 ∧ Aᴴ * C = (-(r * s : ℝ) : ℂ) • G ∧
        Bᴴ * E = ((r * s : ℝ) : ℂ) • T ∧
        (∀ k, InStrictB2L G
          ((p : ℂ) • (popRowProjector A k + popRowProjector C k) +
           ((1 - p : ℝ) : ℂ) • (popRowProjector B k + popRowProjector E k))) := by
  obtain ⟨p, r, s, hp, hp1, hr, hs, hrs, hα, hb, hc⟩ := betaCounter_parameters
  let t : ℂ := (Real.sqrt 5 : ℝ)
  have ht : t ^ 2 = 5 := by
    change ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have htne : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hstar : star t = t := by simp [t]
  let V := betaCounterV t
  let G := betaCounterG t
  let F := betaCounterA t
  let T := betaCounterT
  obtain ⟨hV, hGh, hGsq, hFh, hF, hVT, hFV⟩ := betaCounter_matrices t ht hstar
  obtain ⟨hTh, hTsq⟩ := betaCounterT_properties
  change Fᴴ = F at hFh
  change Vᴴ * V = 1 at hV
  change Vᴴ = T * V * T at hVT
  change F * Vᴴ = Vᴴ * (T * V) at hFV
  have hVr := mul_eq_one_comm.mp hV
  have hTunit : Tᴴ * T = 1 := by rw [hTh, hTsq]
  have hTV : Vᴴ * T = T * V := by rw [hVT, Matrix.mul_assoc, hTsq, Matrix.mul_one]
  have hTVh : (T * V)ᴴ = T * V := by rw [Matrix.conjTranspose_mul, hTh, hTV]
  have hVDV : V * (T * V) = T := by rw [← hTV, ← Matrix.mul_assoc, hVr, Matrix.one_mul]
  have hFunit : Fᴴ * F = 1 := by
    change F = V * G at hF
    change Gᴴ = G at hGh
    rw [hF]
    exact unitary_product_left V G hV (by rw [hGh, hGsq])
  have hTVunit : (T * V)ᴴ * (T * V) = 1 := unitary_product_left T V hTunit hV
  have hFC : Fᴴ * V = G := by
    change F = V * G at hF
    change Gᴴ = G at hGh
    rw [hF, Matrix.conjTranspose_mul, hGh, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hSupport (i j : Fin 4) (hij : i ≠ j) : G i j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [G, betaCounterG, Matrix.smul_apply, smul_eq_mul, htne]
  have hConn : IsConnectedGraph G := by
    intro i j
    by_cases h : i = j
    · subst j
      exact .refl
    · exact Relation.ReflTransGen.single ⟨h, hSupport i j h⟩
  have hTdiag (i j : Fin 4) (hij : i ≠ j) : T i j = 0 := Matrix.diagonal_apply_ne _ hij
  let A := (s : ℂ) • F
  let B := ((-r : ℝ) : ℂ) • Vᴴ
  let C := ((-r : ℝ) : ℂ) • V
  let E := ((-s : ℝ) : ℂ) • (T * V)
  have hAr : Aᴴ = A := by simp [A, Matrix.conjTranspose_smul, hFh]
  have hBr : B = Cᴴ := by simp [B, C, Matrix.conjTranspose_smul]
  have hEr : Eᴴ = E := by simp [E, Matrix.conjTranspose_smul, hTVh]
  have hGramA : Aᴴ * A = ((s * s : ℝ) : ℂ) • 1 := real_scaled_unitary_gram F hFunit s
  have hGramB : Bᴴ * B = ((r * r : ℝ) : ℂ) • 1 := by
    have hUnit : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hVr
    simpa only [neg_mul_neg] using real_scaled_unitary_gram Vᴴ hUnit (-r)
  have hGramC : Cᴴ * C = ((r * r : ℝ) : ℂ) • 1 := by
    simpa only [neg_mul_neg] using real_scaled_unitary_gram V hV (-r)
  have hGramE : Eᴴ * E = ((s * s : ℝ) : ℂ) • 1 := by
    simpa only [neg_mul_neg] using real_scaled_unitary_gram (T * V) hTVunit (-s)
  have hCross : Aᴴ * B + Cᴴ * E = 0 := by
    simp only [A, B, C, E, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hFh, hFV]
    push_cast
    module
  have hAC : Aᴴ * C = (-(r * s : ℝ) : ℂ) • G := by
    simp only [A, C, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hFC]
    push_cast
    module
  have hBE : Bᴴ * E = ((r * s : ℝ) : ℂ) • T := by
    simp only [B, E, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVDV]
    push_cast
    module
  have hPV (k : Fin 4) : popRowProjector (T * V) k = popRowProjector V k := by
    ext i j
    simp only [T, betaCounterT, Matrix.diagonal_mul, popRowProjector, popRow,
      ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star, star_mul']
    split_ifs <;> simp
  have hPop (k : Fin 4) : InStrictB2L G
        ((p : ℂ) • (popRowProjector A k + popRowProjector C k) +
         ((1 - p : ℝ) : ℂ) • (popRowProjector B k + popRowProjector E k)) := by
    simp only [A, B, C, E, popRowProjector_smul, Complex.star_def, Complex.conj_ofReal, hPV]
    have hW0 : (p : ℂ) * ((r : ℂ) * (r : ℂ)) +
        ((1 - p : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ)) = 7 / 16 := by
      have h := congrArg (fun z : ℝ => (z : ℂ)) hα
      push_cast at h ⊢
      exact h
    have hW1 : (p : ℂ) * ((s : ℂ) * (s : ℂ)) = 9 / 128 := by
      have h := congrArg (fun z : ℝ => (z : ℂ)) hb
      push_cast at h ⊢
      exact h
    have hW2 : ((1 - p : ℝ) : ℂ) * ((r : ℂ) * (r : ℂ)) = 63 / 128 := by
      have h := congrArg (fun z : ℝ => (z : ℂ)) hc
      push_cast at h ⊢
      exact h
    have hEq :
        (p : ℂ) • (((s : ℂ) * (s : ℂ)) • popRowProjector F k +
          (((-r : ℝ) : ℂ) * ((-r : ℝ) : ℂ)) • popRowProjector V k) +
        ((1 - p : ℝ) : ℂ) • ((((-r : ℝ) : ℂ) * ((-r : ℝ) : ℂ)) • popRowProjector Vᴴ k +
          (((-s : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) • popRowProjector V k) =
        (7 / 16 : ℂ) • popRowProjector V k + (9 / 128 : ℂ) • popRowProjector F k +
          (63 / 128 : ℂ) • popRowProjector Vᴴ k := by
      simp only [Complex.ofReal_neg, neg_mul_neg, smul_add, smul_smul]
      rw [hW1, hW2, ← hW0, add_smul]
      abel
    rw [hEq]
    exact betaCounter_population t ht hstar k
  exact ⟨p, r, s, hp, hp1, hr, hs, hrs, G, T, A, B, C, E, hGh, hGsq, hConn,
    by norm_num [G, betaCounterG, Matrix.smul_apply, smul_eq_mul],
    hSupport 0 1 (by decide), hSupport 1 2 (by decide), hSupport 2 0 (by decide), hTdiag,
    hTsq, hAr, hBr, hEr, hGramA, hGramB, hGramC, hGramE, hCross, hAC, hBE, hPop⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose
