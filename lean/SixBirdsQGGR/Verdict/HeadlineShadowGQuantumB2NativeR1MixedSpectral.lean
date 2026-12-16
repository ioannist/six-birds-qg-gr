import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan

/-! A closed semicircle for a label-twisted terminal excludes the strict
two-bus phase, uniformly in the reached matter reflection. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSpectral

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose

open private outputOrderSign_hermitian outputOrderSign_sq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private reached_comparison_unweighted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private commute_labelProjection_tensor labelProjection from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
open private orderSign_sum from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan

private theorem compression_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A P : CMatrix n n} (hA : A.PosSemidef) (hP : P.IsHermitian) (hz : P * A * P = 0) :
    A * P = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change Bᴴ * B * P = 0
  have hGram : (B * P)ᴴ * (B * P) = 0 := by
    rw [Matrix.conjTranspose_mul, hP.eq]
    simpa only [Matrix.mul_assoc] using hz
  rw [Matrix.mul_assoc, Matrix.conjTranspose_mul_self_eq_zero.mp hGram, mul_zero]

private theorem switched_compression {n : Type*} [Fintype n] [DecidableEq n]
    (U J R P : CMatrix n n) (hP : P.IsHermitian)
    (hJ : J.IsHermitian) (h : J * U = U * R)
    (a : ℂ) (ha : a ≠ 0) (hJP : J * P = a • P) (hRP : R * P = -(a • P))
    (haReal : star a = a) (hA : (U + Uᴴ).PosSemidef) : (U + Uᴴ) * P = 0 := by
  have hPJ : P * J = a • P := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, hJ.eq, Matrix.conjTranspose_smul, haReal]
      using congrArg Matrix.conjTranspose hJP
  have hInter : P * J * U * P = P * (U * R) * P := by
    rw [Matrix.mul_assoc P J U, h]
  have hRHS : P * (U * R) * P = (P * U) * (R * P) := by simp only [mul_assoc]
  rw [hPJ, Matrix.smul_mul, Matrix.smul_mul, hRHS, hRP, mul_neg, Matrix.mul_smul] at hInter
  have hZero : P * U * P = 0 := by
    have hAdd := eq_neg_iff_add_eq_zero.mp hInter
    rw [← two_smul ℂ, smul_smul] at hAdd
    exact (smul_eq_zero.mp hAdd).resolve_left (mul_ne_zero (by norm_num) ha)
  have hAdj : P * Uᴴ * P = 0 := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hZero
  apply compression_zero hA hP
  rw [Matrix.mul_add, Matrix.add_mul, hZero, hAdj, add_zero]

private theorem square_commutes_of_positive_hermitian_part
    {n : Type*} [Fintype n] [DecidableEq n] (U J : CMatrix n n)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hJ : J.IsHermitian) (hJJ : J * J = 1)
    (hJR : Commute J (Uᴴ * J * U)) (hA : (U + Uᴴ).PosSemidef) :
    Commute J (U * U) := by
  let R := Uᴴ * J * U
  let A := U + Uᴴ
  have hR : R.IsHermitian := by
    show Rᴴ = R
    simp only [R, Matrix.conjTranspose_mul, hJ.eq, Matrix.conjTranspose_conjTranspose, mul_assoc]
  have hRR : R * R = 1 := by
    calc
      _ = Uᴴ * (J * (U * Uᴴ) * J) * U := by simp only [R, mul_assoc]
      _ = 1 := by rw [hU.2, mul_one, hJJ, mul_one, hU.1]
  have hMove : J * U = U * R := by
    rw [show R = Uᴴ * J * U from rfl, ← mul_assoc, ← mul_assoc U Uᴴ J, hU.2, one_mul]
  have hMoveAdj : R * Uᴴ = Uᴴ * J := by
    rw [show R = Uᴴ * J * U from rfl, mul_assoc (Uᴴ * J), hU.2, mul_one]
  let P := (1 + J) * (1 - R)
  let Q := (1 - J) * (1 + R)
  have hP : P.IsHermitian := by
    show Pᴴ = P
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hJ.eq, hR.eq]
    simpa only using ((Commute.one_left _).add_left ((Commute.one_right J).sub_right hJR)).eq.symm
  have hQ : Q.IsHermitian := by
    show Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hJ.eq, hR.eq]
    simpa only using ((Commute.one_left _).sub_left ((Commute.one_right J).add_right hJR)).eq.symm
  have hJP : J * P = P := by
    rw [show P = (1 + J) * (1 - R) from rfl, ← mul_assoc, mul_add, mul_one, hJJ, add_comm J 1]
  have hJQ : J * Q = -Q := by
    rw [show Q = (1 - J) * (1 + R) from rfl, ← mul_assoc, mul_sub, mul_one, hJJ,
      ← neg_sub, neg_mul]
  have hRP : R * P = -P := by
    have hRJ : Commute R (1 + J) := (Commute.one_right R).add_right hJR.symm
    rw [show P = (1 + J) * (1 - R) from rfl, ← mul_assoc, hRJ.eq, mul_assoc,
      mul_sub, mul_one, hRR, ← neg_sub, mul_neg]
  have hRQ : R * Q = Q := by
    have hRJ : Commute R (1 - J) := (Commute.one_right R).sub_right hJR.symm
    rw [show Q = (1 - J) * (1 + R) from rfl, ← mul_assoc, hRJ.eq, mul_assoc,
      mul_add, mul_one, hRR, add_comm R 1]
  have hAP : A * P = 0 := switched_compression U J R P hP hJ hMove 1 one_ne_zero
    (by simpa only [one_smul] using hJP) (by simpa only [one_smul] using hRP)
    (star_one ℂ) hA
  have hAQ : A * Q = 0 := switched_compression U J R Q hQ hJ hMove (-1) (by norm_num)
    (by simpa only [neg_one_smul] using hJQ) (by simpa only [neg_one_smul, neg_neg] using hRQ)
    (by simp) hA
  have hDiff : P - Q = (2 : ℂ) • (J - R) := by
    dsimp only [P, Q]
    rw [two_smul]
    noncomm_ring
  have hAJR : A * J = A * R := by
    apply sub_eq_zero.mp
    have h := calc
      (2 : ℂ) • (A * (J - R)) = A * (P - Q) := by rw [hDiff, Matrix.mul_smul]
      _ = 0 := by rw [mul_sub, hAP, hAQ, sub_self]
    rw [mul_sub] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hAdjA : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hJRA : J * A = R * A := by
    simpa only [Matrix.conjTranspose_mul, hAdjA, hJ.eq, hR.eq]
      using congrArg Matrix.conjTranspose hAJR
  let E := (1 / 2 : ℂ) • (1 + J * R)
  have hHalf (X : CMatrix n n) : (1 / 2 : ℂ) • (X + X) = X := by
    rw [← two_smul ℂ X, smul_smul]
    norm_num
  have hEA : E * A = A := by
    rw [show E = _ from rfl, Matrix.smul_mul, add_mul, one_mul, mul_assoc,
      ← hJRA, ← mul_assoc, hJJ, one_mul, hHalf]
  have hAE : A * E = A := by
    rw [show E = _ from rfl, Matrix.mul_smul, mul_add, mul_one, ← mul_assoc,
      hAJR, mul_assoc, hRR, mul_one, hHalf]
  have hEJ : E * J = E * R := by
    simp only [E, Matrix.smul_mul, add_mul, one_mul]
    rw [mul_assoc J R J, ← hJR.eq, ← mul_assoc J J R, hJJ, one_mul,
      mul_assoc J R R, hRR, mul_one, add_comm J R]
  have hJE : J * E = R * E := by
    simp only [E, Matrix.mul_smul, mul_add, mul_one]
    rw [← mul_assoc J J R, hJJ, one_mul, ← mul_assoc R J R,
      ← hJR.eq, mul_assoc J R R, hRR, mul_one, add_comm J R]
  have hEComm : E * J = J * E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one]
    rw [mul_assoc J R J, ← hJR.eq, ← mul_assoc J J R]
  have hEAJ : E * (J * A) * E = E * (A * J) * E := by
    show E * (J * (U + Uᴴ)) * E = E * ((U + Uᴴ) * J) * E
    rw [mul_add J, add_mul (a := U) (b := Uᴴ), mul_add, mul_add, add_mul, add_mul]
    congr 1
    · rw [hMove]
      calc
        _ = (E * U) * (R * E) := by simp only [mul_assoc]
        _ = (E * U) * (J * E) := by rw [← hJE]
        _ = _ := by simp only [mul_assoc]
    · rw [← mul_assoc E J Uᴴ, hEJ, mul_assoc E R Uᴴ, hMoveAdj]
  have hJA : J * A = A * J := by
    have hLeft : E * (J * A) * E = J * A := by
      rw [← mul_assoc E J, hEComm, mul_assoc J E A, hEA, mul_assoc J A E, hAE]
    have hRight : E * (A * J) * E = A * J := by
      rw [← mul_assoc E A, hEA, mul_assoc A J E, ← hEComm, ← mul_assoc A E J, hAE]
    rwa [hLeft, hRight] at hEAJ
  have hSquare : U * U = U * A - 1 := by
    simp only [A, mul_add, hU.2, add_sub_cancel_right]
  show J * (U * U) = U * U * J
  rw [hSquare, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc J U A, hMove,
    mul_assoc U R A, ← hJRA, hJA, ← mul_assoc]

private abbrev Label := Qubit × Fin 2
private abbrev Probe := CMatrix Label Label
private abbrev Gate := CMatrix (Whole Label) (Whole Label)
private abbrev Matter := CMatrix Path Path

/-- All reached matter multiplicities share this spectral exclusion. The
identity twist covers a terminal whose spectrum lies in a closed semicircle. -/
theorem quantum_model_two_bus_no_strict_phase_of_label_twisted_semicircle
    (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hInv : IsUnit ctx.ω.matrix)
    (C : Gate) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hLabels : ∀ k : Label, Commute C ((1 : Matter) ⊗ₖ Matrix.single k k 1))
    (z : ℂ) (hz : z * star z = 1)
    (hSpec : (z • (C * ctx.T) + (z • (C * ctx.T))ᴴ).PosSemidef)
    (H : Probe) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  let J : Gate := outputOrderSign Prod.fst
  let U := z • (C * ctx.T)
  have hTC := ctx.hG_unit _ ctx.hT_mem
  have hzc : star z * z = 1 := by rwa [mul_comm]
  have hUnit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hz, hzc, one_smul]
    constructor
    · rw [mul_assoc ctx.Tᴴ, ← mul_assoc Cᴴ, hC.1, one_mul, hTC.1]
    · rw [mul_assoc C, ← mul_assoc ctx.T, hTC.2, one_mul, hC.2]
  have hWithJ (W : Gate) (hW : ∀ k : Label, Commute W (labelProjection k)) :
      Commute W J := by
    show W * J = J * W
    dsimp only [J]
    rw [orderSign_sum, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun M : Gate => (if k.1 = 0 then (1 : ℂ) else -1) • M) (hW k).eq
  have hCJ : Commute C J := hWithJ C hLabels
  have hReach : Uᴴ * J * U = reachedOrderReflection ctx := by
    change Uᴴ * J * U = ctx.Tᴴ * J * ctx.T
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hz, one_smul]
    calc
      _ = ctx.Tᴴ * (Cᴴ * (J * C)) * ctx.T := by simp only [mul_assoc]
      _ = _ := by rw [← hCJ.eq, ← mul_assoc Cᴴ, hC.1, one_mul]
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hR : Commute (Uᴴ * J * U) J := by
    rw [hReach, reached_comparison_unweighted ctx hInv K f hCompare]
    exact hWithJ _ (commute_labelProjection_tensor K f)
  have hSquare := square_commutes_of_positive_hermitian_part U J hUnit
    (outputOrderSign_hermitian Prod.fst) (outputOrderSign_sq Prod.fst) hR.symm hSpec
  have hCB : Commute J (C * ctx.T * (C * ctx.T)) := by
    have he := hSquare.eq
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at he
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    ext i j
    apply mul_left_cancel₀ (mul_ne_zero hz0 hz0)
    simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun he i) j
  let W := ctx.T * C * ctx.T
  have hCW : Commute J (C * W) := by
    simpa only [W, mul_assoc] using hCB
  have hWJ : Commute J W := by
    have he : C * (J * W) = C * (W * J) := by
      rw [← mul_assoc, hCJ.eq, mul_assoc, hCW.eq, mul_assoc]
    have he' := congrArg (fun M : Gate => Cᴴ * M) he
    simpa only [← mul_assoc Cᴴ, hC.1, one_mul] using he'
  have hWunit : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul]
    calc
      _ = ctx.Tᴴ * (Cᴴ * (ctx.Tᴴ * ctx.T) * C) * ctx.T := by simp only [mul_assoc]
      _ = 1 := by rw [hTC.1, mul_one, hC.1, mul_one, hTC.1]
  have hNorm : Wᴴ * J * W = J := by
    rw [mul_assoc, hWJ.eq, ← mul_assoc, hWunit, one_mul]
  exact quantum_model_two_bus_no_strict_phase_of_order_normalizing_composite
    kappa m hB hG hBg e hOrder ctx hω hT hInv C hC hLabels 1 one_ne_zero
    (by simpa only [one_smul] using hNorm) H hH hDiag hNe hKer

/-- The excluded spectral sub-branch has no native GIE-positive model. -/
theorem quantum_strict_b2_r1_1c_two_bus_not_gie_of_label_twisted_semicircle
    (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (σ τ : Density Qubit) (hσ : σ.matrix.PosDef) (hτ : τ.matrix.PosDef)
    (hProd : ctx.ω.matrix = σ.matrix ⊗ₖ τ.matrix)
    (C : Gate) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hLabels : ∀ k : Label, Commute C ((1 : Matter) ⊗ₖ Matrix.single k k 1))
    (z : ℂ) (hz : z * star z = 1)
    (hSpec : (z • (C * ctx.T) + (z • (C * ctx.T))ᴴ).PosSemidef)
    (H : Probe) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hInv : IsUnit ctx.ω.matrix := hProd ▸ Matrix.IsUnit.kronecker hσ.isUnit hτ.isUnit
  exact (quantum_model_two_bus_no_strict_phase_of_label_twisted_semicircle
    kappa m hB hG hBg e hOrder ctx hω hT hInv C hC hLabels z hz hSpec H hH hDiag hNe hKer).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSpectral
