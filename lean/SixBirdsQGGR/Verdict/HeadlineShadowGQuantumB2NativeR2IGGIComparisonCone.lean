import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinal

/-!
# Comparison-Support Projector, Cross-Order Arm Orthogonality, and PPT-Cone Dual Returns

This module mechanizes the comparison-support projector `P`, cross-order arm orthogonality
`A_r * A_sᴴ = 0` (for arbitrary finite nonempty bus `B` and arbitrary-rank/singular preparation
`ctx.ω`), the 4-dimensional comparison PPT cone `𝒞 = comparisonPPTCone`, and BOTH unified
returns of `ROUTE-B2-R2-IGGI-COMPARISON-SUPPORT-PPT-MARGIN`:
1. **Zero / Commutant Return:** feeds directly into Module #85
   (`ctx_false_of_relativeClock_commutant_A/B`),
2. **Dual `11/1000` PPT-Margin Return:** lifts pure-input dual certificates
   `(11/1000) • 1 + V_ηᴴ Tᴴ (Q^Γ ⊗ 1) T V_η ∈ L⊥ + PSD + Γ(PSD)` via spectral decomposition of
   the mediator density `ρ` directly into `HeadlineShadowGDecision.not_gie_of_posSemidef_add_margin`.

The uniform all-`|B|` elimination proving that arbitrary native words force `𝒞` into one of
these two exits remains an explicit open premise (`Child-Elim`) — no circular wrappers are used.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal

open private matterBlock matterBlock_mul outputOrderSign_hermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_adjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private trace_partialTrace_pairing from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private physicalSign from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Section 1: Spectral Involution Extension `K_tilde` of the Comparison Matter Sign -/

/-- Extend a Hermitian matrix `K : Matter` to an exact Hermitian involution `K_tilde`
(`K_tildeᴴ = K_tilde`, `K_tilde^2 = 1`) that agrees with `K` on the `±1` eigenspaces
(and hence satisfies `K_tilde * ω = K * ω` whenever `K * K * ω = ω`). -/
def involutionExt (K : Matter) (hK : K.IsHermitian) : Matter :=
  let U : Matter := hK.eigenvectorUnitary
  let d : Path → ℂ := fun p => if hK.eigenvalues p = -1 then -1 else 1
  U * Matrix.diagonal d * Uᴴ

theorem involutionExt_isHermitian (K : Matter) (hK : K.IsHermitian) :
    (involutionExt K hK).IsHermitian := by
  let U : Matter := hK.eigenvectorUnitary
  let d : Path → ℂ := fun p => if hK.eigenvalues p = -1 then -1 else 1
  have hD : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext p
    by_cases hp : hK.eigenvalues p = -1 <;> simp [d, hp]
  rw [Matrix.IsHermitian, involutionExt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

theorem involutionExt_sq (K : Matter) (hK : K.IsHermitian) :
    involutionExt K hK * involutionExt K hK = 1 := by
  let U : Matter := hK.eigenvectorUnitary
  let d : Path → ℂ := fun p => if hK.eigenvalues p = -1 then -1 else 1
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have hD2 : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp : hK.eigenvalues p = -1 <;> simp [d, hp]
    · simp [hpq]
  calc
    involutionExt K hK * involutionExt K hK
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
            simp only [involutionExt, U, d, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by rw [hUl, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hD2, Matrix.mul_one]
    _ = 1 := hUr

theorem involutionExt_mul_eq (K : Matter) (hK : K.IsHermitian) (ω : Matter)
    (hSq : K * K * ω = ω) :
    involutionExt K hK * ω = K * ω := by
  let U : Matter := hK.eigenvectorUnitary
  let ev : Path → ℂ := fun p => (hK.eigenvalues p : ℂ)
  let d : Path → ℂ := fun p => if hK.eigenvalues p = -1 then -1 else 1
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hSpec : K = U * Matrix.diagonal ev * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hK.spectral_theorem
  have hDiagSq : Matrix.diagonal ev * Matrix.diagonal ev * (Uᴴ * ω) = Uᴴ * ω := by
    calc
      Matrix.diagonal ev * Matrix.diagonal ev * (Uᴴ * ω)
          = (Uᴴ * U) * Matrix.diagonal ev * (Uᴴ * U) * Matrix.diagonal ev * (Uᴴ * ω) := by
              rw [hUl, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * ((U * Matrix.diagonal ev * Uᴴ) * (U * Matrix.diagonal ev * Uᴴ) * ω) := by
              simp only [Matrix.mul_assoc]
      _ = Uᴴ * (K * K * ω) := by rw [← hSpec]
      _ = Uᴴ * ω := by rw [hSq]
  have hRow : Matrix.diagonal d * (Uᴴ * ω) = Matrix.diagonal ev * (Uᴴ * ω) := by
    ext p q
    simp only [Matrix.diagonal_mul]
    have hEntry := congrFun (congrFun hDiagSq p) q
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul] at hEntry
    have hFac : (ev p * ev p - 1) * (Uᴴ * ω) p q = 0 := by linear_combination hEntry
    rcases mul_eq_zero.mp hFac with hEv | hZ
    · have hEvR : hK.eigenvalues p * hK.eigenvalues p = 1 := by
        have h1 : ((hK.eigenvalues p * hK.eigenvalues p : ℝ) : ℂ) = 1 := by
          simpa [ev] using sub_eq_zero.mp hEv
        exact_mod_cast h1
      have hPm : hK.eigenvalues p = 1 ∨ hK.eigenvalues p = -1 := by
        have hsq : (hK.eigenvalues p - 1) * (hK.eigenvalues p + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hsq with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      rcases hPm with h1 | h2
      · simp [d, ev, h1]; norm_num
      · simp [d, ev, h2]
    · simp [hZ]
  calc
    involutionExt K hK * ω = U * (Matrix.diagonal d * (Uᴴ * ω)) := by
        simp only [involutionExt, U, d, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal ev * (Uᴴ * ω)) := by rw [hRow]
    _ = K * ω := by rw [hSpec]; simp only [Matrix.mul_assoc]

theorem involutionExt_commute (K : Matter) (hK : K.IsHermitian) (ω : Matter)
    (hω : ω.IsHermitian) (hComm : Commute K ω) (hSq : K * K * ω = ω) :
    Commute (involutionExt K hK) ω := by
  change involutionExt K hK * ω = ω * involutionExt K hK
  have hMul := involutionExt_mul_eq K hK ω hSq
  have hAdj := congrArg Matrix.conjTranspose hMul
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (involutionExt_isHermitian K hK).eq,
    hK.eq, hω.eq] at hAdj
  exact hMul.trans (hComm.eq.trans hAdj.symm)

/-! ### Section 2: Comparison-Support Projector `P` -/

/-- Blockwise comparison defect operator `B_{r, i} = J_{r, i} - δ_{r, i} f_i Ktilde`. -/
def comparisonDefectBlock (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter)
    (r i : Label B) : Matter :=
  matterBlock (reachedOrderReflection ctx) r i - if r = i then f i • Ktilde else 0

/-- Positive-semidefinite energy operator `M_cmp = ∑_{i, r} B_{r, i}ᴴ * B_{r, i}` whose kernel
is exactly `⋂_i ker(J ι_i - f_i ι_i Ktilde)`. -/
def comparisonSupportEnergy (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter) :
    Matter :=
  ∑ i : Label B, ∑ r : Label B,
    (comparisonDefectBlock ctx f Ktilde r i)ᴴ * comparisonDefectBlock ctx f Ktilde r i

theorem comparisonSupportEnergy_isHermitian (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde : Matter) :
    (comparisonSupportEnergy ctx f Ktilde).IsHermitian := by
  rw [Matrix.IsHermitian, comparisonSupportEnergy, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Orthogonal projection `P` onto the comparison-support subspace
`⋂_i ker(J ι_i - f_i ι_i Ktilde)`, constructed via the zero eigenspace of
`comparisonSupportEnergy`. -/
def comparisonSupportProj (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter) :
    Matter :=
  let hM := comparisonSupportEnergy_isHermitian ctx f Ktilde
  let U : Matter := hM.eigenvectorUnitary
  let d : Path → ℂ := fun p => if hM.eigenvalues p = 0 then 1 else 0
  U * Matrix.diagonal d * Uᴴ

theorem comparisonSupportProj_isHermitian (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde : Matter) :
    (comparisonSupportProj ctx f Ktilde).IsHermitian := by
  let hM := comparisonSupportEnergy_isHermitian ctx f Ktilde
  let d : Path → ℂ := fun p => if hM.eigenvalues p = 0 then 1 else 0
  have hD : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext p
    by_cases hp : hM.eigenvalues p = 0 <;> simp [d, hp]
  rw [Matrix.IsHermitian, comparisonSupportProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

theorem comparisonSupportProj_idem (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde : Matter) :
    comparisonSupportProj ctx f Ktilde * comparisonSupportProj ctx f Ktilde =
      comparisonSupportProj ctx f Ktilde := by
  let hM := comparisonSupportEnergy_isHermitian ctx f Ktilde
  let U : Matter := hM.eigenvectorUnitary
  let d : Path → ℂ := fun p => if hM.eigenvalues p = 0 then 1 else 0
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hD2 : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext p
    by_cases hp : hM.eigenvalues p = 0 <;> simp [d, hp]
  calc
    comparisonSupportProj ctx f Ktilde * comparisonSupportProj ctx f Ktilde
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
            simp only [comparisonSupportProj, U, d, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by rw [hUl, Matrix.mul_one]
    _ = comparisonSupportProj ctx f Ktilde := by rw [hD2]; rfl

private theorem trace_conjTranspose_mul_eq_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) :
    (Aᴴ * A).trace = ∑ p : ι, ∑ q : ι, ((‖A p q‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem eq_zero_of_trace_conjTranspose_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (h : (Aᴴ * A).trace = 0) : A = 0 := by
  have hRe : (∑ p : ι, ∑ q : ι, ‖A p q‖ ^ 2) = 0 := by
    have h1 := congrArg Complex.re h
    rw [trace_conjTranspose_mul_eq_sum_normSq] at h1
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using h1
  ext p q
  have hRow0 : (∑ q' : ι, ‖A p q'‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
      Finset.sum_nonneg fun q' _ => sq_nonneg ‖A p' q'‖).mp hRe p (Finset.mem_univ p)
  have hEnt0 : ‖A p q‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => sq_nonneg ‖A p q'‖).mp hRow0 q (Finset.mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEnt0)

theorem comparisonSupportProj_defect_zero (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde : Matter) (r i : Label B) :
    comparisonDefectBlock ctx f Ktilde r i * comparisonSupportProj ctx f Ktilde = 0 := by
  let M := comparisonSupportEnergy ctx f Ktilde
  let hM := comparisonSupportEnergy_isHermitian ctx f Ktilde
  let U : Matter := hM.eigenvectorUnitary
  let ev : Path → ℂ := fun p => (hM.eigenvalues p : ℂ)
  let d : Path → ℂ := fun p => if hM.eigenvalues p = 0 then 1 else 0
  let P := comparisonSupportProj ctx f Ktilde
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hSpec : M = U * Matrix.diagonal ev * Uᴴ := by
    simpa only [M, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hMP : M * P = 0 := by
    have hProd : Matrix.diagonal ev * Matrix.diagonal d = 0 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases hp : hM.eigenvalues p = 0 <;> simp [ev, d, hp]
      · simp [hpq]
    calc
      M * P = U * (Matrix.diagonal ev * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
          rw [hSpec]; simp only [P, comparisonSupportProj, U, d, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal d) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = 0 := by rw [hProd, Matrix.mul_zero, Matrix.zero_mul]
  have hTr0 : (Pᴴ * M * P).trace = 0 := by
    rw [Matrix.mul_assoc, hMP, Matrix.mul_zero, Matrix.trace_zero]
  have hTrSum :
      (∑ i' : Label B, ∑ r' : Label B,
        ((comparisonDefectBlock ctx f Ktilde r' i' * P)ᴴ *
          (comparisonDefectBlock ctx f Ktilde r' i' * P)).trace) = 0 := by
    have hEq :
        Pᴴ * M * P = ∑ i' : Label B, ∑ r' : Label B,
          (comparisonDefectBlock ctx f Ktilde r' i' * P)ᴴ *
            (comparisonDefectBlock ctx f Ktilde r' i' * P) := by
      simp only [M, comparisonSupportEnergy, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun r' _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hTr0, hEq, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i' _ => (Matrix.trace_sum _ _).symm
  have hTrRe :
      (∑ i' : Label B, ∑ r' : Label B,
        ((comparisonDefectBlock ctx f Ktilde r' i' * P)ᴴ *
          (comparisonDefectBlock ctx f Ktilde r' i' * P)).trace.re) = 0 := by
    have h1 := congrArg Complex.re hTrSum
    simpa [Complex.re_sum] using h1
  have hTermNN (i' r' : Label B) :
      0 ≤ ((comparisonDefectBlock ctx f Ktilde r' i' * P)ᴴ *
        (comparisonDefectBlock ctx f Ktilde r' i' * P)).trace.re := by
    rw [trace_conjTranspose_mul_eq_sum_normSq]
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun q _ => sq_nonneg ‖(comparisonDefectBlock ctx f Ktilde r' i' * P) p q‖
  have hRow0 :
      (∑ r' : Label B, ((comparisonDefectBlock ctx f Ktilde r' i * P)ᴴ *
        (comparisonDefectBlock ctx f Ktilde r' i * P)).trace.re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun r' _ => hTermNN i' r').mp hTrRe i (Finset.mem_univ i)
  have hRe0 :
      ((comparisonDefectBlock ctx f Ktilde r i * P)ᴴ *
        (comparisonDefectBlock ctx f Ktilde r i * P)).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hTermNN i r').mp hRow0 r (Finset.mem_univ r)
  have hTraceZero :
      ((comparisonDefectBlock ctx f Ktilde r i * P)ᴴ *
        (comparisonDefectBlock ctx f Ktilde r i * P)).trace = 0 := by
    rw [trace_conjTranspose_mul_eq_sum_normSq] at hRe0 ⊢
    apply Complex.ext
    · simpa [Complex.re_sum] using hRe0
    · rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun q _ => Complex.ofReal_im _
  exact eq_zero_of_trace_conjTranspose_mul_eq_zero _ hTraceZero

theorem comparisonSupportProj_mul_eq_of_defect_zero (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde X : Matter)
    (hDef : ∀ r i : Label B, comparisonDefectBlock ctx f Ktilde r i * X = 0) :
    comparisonSupportProj ctx f Ktilde * X = X := by
  let M := comparisonSupportEnergy ctx f Ktilde
  let hM := comparisonSupportEnergy_isHermitian ctx f Ktilde
  let U : Matter := hM.eigenvectorUnitary
  let ev : Path → ℂ := fun p => (hM.eigenvalues p : ℂ)
  let d : Path → ℂ := fun p => if hM.eigenvalues p = 0 then 1 else 0
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hSpec : M = U * Matrix.diagonal ev * Uᴴ := by
    simpa only [M, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hMX : M * X = 0 := by
    simp only [M, comparisonSupportEnergy, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.mul_assoc, hDef r i, Matrix.mul_zero]
  have hEvX : Matrix.diagonal ev * (Uᴴ * X) = 0 := by
    calc
      Matrix.diagonal ev * (Uᴴ * X)
          = (Uᴴ * U) * Matrix.diagonal ev * (Uᴴ * X) := by rw [hUl, Matrix.one_mul]
      _ = Uᴴ * (M * X) := by rw [hSpec]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hMX, Matrix.mul_zero]
  have hDX : Matrix.diagonal d * (Uᴴ * X) = Uᴴ * X := by
    ext p q
    simp only [Matrix.diagonal_mul]
    by_cases hp : hM.eigenvalues p = 0
    · simp [d, hp]
    · have hEntry := congrFun (congrFun hEvX p) q
      simp only [Matrix.diagonal_mul, Matrix.zero_apply] at hEntry
      have hevNe : ev p ≠ 0 := Complex.ofReal_ne_zero.mpr hp
      have hz : (Uᴴ * X) p q = 0 := (mul_eq_zero.mp hEntry).resolve_left hevNe
      simp [d, hp, hz]
  calc
    comparisonSupportProj ctx f Ktilde * X
        = U * (Matrix.diagonal d * (Uᴴ * X)) := by
            simp only [comparisonSupportProj, U, d, Matrix.mul_assoc]
    _ = U * (Uᴴ * X) := by rw [hDX]
    _ = X := by rw [← Matrix.mul_assoc, hUr, Matrix.one_mul]

/-- The weighted reached comparison equation forces `P * ctx.ω.matrix = ctx.ω.matrix` and
`ctx.ω.matrix * P = ctx.ω.matrix` (for arbitrary singular or full-rank `ctx.ω`). -/
theorem ctx_comparisonSupportProj_mul_omega (ctx : QuantumContext B) (f : Label B → ℂ)
    (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    comparisonSupportProj ctx f Ktilde * ctx.ω.matrix = ctx.ω.matrix ∧
    ctx.ω.matrix * comparisonSupportProj ctx f Ktilde = ctx.ω.matrix := by
  have hDef (r i : Label B) :
      comparisonDefectBlock ctx f Ktilde r i * ctx.ω.matrix = 0 := by
    have hBlk := congrArg (fun W => matterBlock W r i) hCompare
    dsimp only at hBlk
    have hL : matterBlock (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) r i =
        matterBlock (reachedOrderReflection ctx) r i * ctx.ω.matrix := by
      ext p q
      simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun s _ => ?_
        simp [Matrix.kroneckerMap_apply]
      · intro k _ hki
        refine Finset.sum_eq_zero fun s _ => ?_
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hki]
      · simp
    have hR : matterBlock ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) r i =
        (if r = i then f i • Ktilde else 0) * ctx.ω.matrix := by
      ext p q
      by_cases hri : r = i
      · subst hri
        simp [matterBlock, Matrix.kroneckerMap_apply, mul_comm]
      · simp [matterBlock, Matrix.kroneckerMap_apply, hri]
    rw [hL, hR] at hBlk
    rw [comparisonDefectBlock, Matrix.sub_mul, hBlk, sub_self]
  have hLeft := comparisonSupportProj_mul_eq_of_defect_zero ctx f Ktilde ctx.ω.matrix hDef
  have hRight : ctx.ω.matrix * comparisonSupportProj ctx f Ktilde = ctx.ω.matrix := by
    have hAdj := congrArg Matrix.conjTranspose hLeft
    rwa [Matrix.conjTranspose_mul, (comparisonSupportProj_isHermitian ctx f Ktilde).eq,
      ctx.ω.positive.isHermitian.eq] at hAdj
  exact ⟨hLeft, hRight⟩

/-- Because `J^2 = 1`, `Ktilde^2 = 1`, and `f i = ±1`, the comparison-support projector `P`
is `Ktilde`-invariant (`Commute Ktilde P`). -/
theorem ctx_comparisonSupportProj_commute_involution (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1) :
    Commute Ktilde (comparisonSupportProj ctx f Ktilde) := by
  let P := comparisonSupportProj ctx f Ktilde
  let J := reachedOrderReflection ctx
  have hJsq : J * J = 1 := by
    have hTu := ctx.hG_unit _ ctx.hT_mem
    have hZsq : outputOrderSign (M := Label B) Prod.fst *
        outputOrderSign (M := Label B) Prod.fst = 1 := by
      ext x y
      by_cases h : x = y
      · subst h
        rcases x with ⟨p, ⟨ia, ib⟩⟩
        simp only [outputOrderSign, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq]
        fin_cases ia <;> simp
      · simp [outputOrderSign, Matrix.one_apply_ne h, h]
    calc
      J * J = ctx.Tᴴ * (outputOrderSign (M := Label B) Prod.fst * (ctx.T * ctx.Tᴴ) *
          outputOrderSign (M := Label B) Prod.fst) * ctx.T := by
            simp only [J, reachedOrderReflection, Matrix.mul_assoc]
      _ = ctx.Tᴴ * (1 : Gate B) * ctx.T := by rw [hTu.2, Matrix.mul_one, hZsq]
      _ = 1 := by rw [Matrix.mul_one, hTu.1]
  have hJP (r i : Label B) :
      matterBlock J r i * P = if r = i then f i • (Ktilde * P) else 0 := by
    have h0 := comparisonSupportProj_defect_zero ctx f Ktilde r i
    rw [comparisonDefectBlock, Matrix.sub_mul] at h0
    have h1 := sub_eq_zero.mp h0
    by_cases hri : r = i
    · subst hri; simpa [Matrix.smul_mul] using h1
    · simpa [hri] using h1
  have hDef (r i : Label B) : comparisonDefectBlock ctx f Ktilde r i * (Ktilde * P) = 0 := by
    have hfsq : f i * f i = 1 := by rcases hf i with h | h <;> simp [h]
    have hMul : matterBlock J r i * (Ktilde * P) =
        f i • (matterBlock (J * J) r i * P) := by
      rw [matterBlock_mul, Matrix.sum_mul, Finset.smul_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_assoc, hJP i i, if_pos rfl, Matrix.mul_smul, smul_smul, hfsq, one_smul]
      · intro k _ hki
        rw [Matrix.mul_assoc, hJP k i, if_neg hki, Matrix.mul_zero, smul_zero]
      · simp
    rw [hJsq] at hMul
    have hId : matterBlock (1 : Gate B) r i = if r = i then (1 : Matter) else 0 := by
      ext p q
      by_cases hri : r = i
      · subst hri; simp [matterBlock, Matrix.one_apply]
      · simp [matterBlock, hri]
    rw [hId] at hMul
    rw [comparisonDefectBlock, Matrix.sub_mul, hMul]
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_assoc, hKsq,
        Matrix.one_mul, sub_self]
    · simp [hri]
  have hPKP : P * (Ktilde * P) = Ktilde * P :=
    comparisonSupportProj_mul_eq_of_defect_zero ctx f Ktilde (Ktilde * P) hDef
  have hAdj := congrArg Matrix.conjTranspose hPKP
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (comparisonSupportProj_isHermitian ctx f Ktilde).eq, hKh.eq, Matrix.mul_assoc] at hAdj
  change Ktilde * P = P * Ktilde
  exact hPKP.symm.trans hAdj

private theorem posSemidef_mul_zero_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q A : CMatrix ι ι) (hQ : Q.IsHermitian) (hA : A.PosSemidef)
    (hTr : (Q * A * Q).trace = 0) : Q * A = 0 := by
  let hAh := hA.isHermitian
  let U : CMatrix ι ι := hAh.eigenvectorUnitary
  let s : ι → ℂ := fun p => ((Real.sqrt (hAh.eigenvalues p) : ℝ) : ℂ)
  let R : CMatrix ι ι := U * Matrix.diagonal s * Uᴴ
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hSpec : A = U * Matrix.diagonal (fun p => (hAh.eigenvalues p : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hAh.spectral_theorem
  have hRh : Rᴴ = R := by
    have hD : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext p; simp [s]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD, ← Matrix.mul_assoc]
  have hRR : R * R = A := by
    have hS2 : Matrix.diagonal s * Matrix.diagonal s =
        Matrix.diagonal (fun p => (hAh.eigenvalues p : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext p
      have hnn : 0 ≤ hAh.eigenvalues p := hA.eigenvalues_nonneg p
      simp only [s]
      norm_cast
      exact Real.mul_self_sqrt hnn
    calc
      R * R = U * (Matrix.diagonal s * (Uᴴ * U) * Matrix.diagonal s) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = A := by rw [hS2, ← hSpec]
  have hQR0 : ((R * Q)ᴴ * (R * Q)).trace = 0 := by
    calc
      ((R * Q)ᴴ * (R * Q)).trace = (Q * (R * R) * Q).trace := by
          rw [Matrix.conjTranspose_mul, hQ.eq, hRh]
          simp only [Matrix.mul_assoc]
      _ = (Q * A * Q).trace := by rw [hRR]
      _ = 0 := hTr
  have hRQ : R * Q = 0 := eq_zero_of_trace_conjTranspose_mul_eq_zero (R * Q) hQR0
  have hQR : Q * R = 0 := by
    have h := congrArg Matrix.conjTranspose hRQ
    rwa [Matrix.conjTranspose_mul, hQ.eq, hRh, Matrix.conjTranspose_zero] at h
  calc
    Q * A = Q * (R * R) := by rw [hRR]
    _ = (Q * R) * R := by rw [← Matrix.mul_assoc]
    _ = 0 := by rw [hQR, Matrix.zero_mul]

/-- Consuming `ctx.hSep`: every positively weighted product term in any separable ensemble of
`ctx.ω.matrix` is supported inside `ran (comparisonSupportProj ctx f Ktilde)`. -/
theorem ctx_comparisonSupportProj_separable_terms (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {n : ℕ} (p : Fin n → ℝ) (A D : Fin n → QMat)
    (hp : ∀ m, 0 ≤ p m)
    (hA : ∀ m, (A m).PosSemidef) (hD : ∀ m, (D m).PosSemidef)
    (hω : ctx.ω.matrix = ∑ m : Fin n, (p m : ℂ) • (A m ⊗ₖ D m))
    (m : Fin n) (hpm : 0 < p m) :
    comparisonSupportProj ctx f Ktilde * (A m ⊗ₖ D m) * comparisonSupportProj ctx f Ktilde =
      A m ⊗ₖ D m := by
  let P := comparisonSupportProj ctx f Ktilde
  let Q := (1 : Matter) - P
  have hPh : P.IsHermitian := comparisonSupportProj_isHermitian ctx f Ktilde
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  have hQω : Q * ctx.ω.matrix * Q = 0 := by
    have hPω : P * ctx.ω.matrix = ctx.ω.matrix :=
      (ctx_comparisonSupportProj_mul_omega ctx f Ktilde hCompare).1
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPω, sub_self, Matrix.zero_mul]
  have hTr0 : (Q * ctx.ω.matrix * Q).trace = 0 := by rw [hQω, Matrix.trace_zero]
  have hTrRe :
      (∑ k : Fin n, p k * (Q * (A k ⊗ₖ D k) * Q).trace.re) = 0 := by
    have h1 := congrArg Complex.re hTr0
    rw [hω, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum] at h1
    have h2 :
        (∑ k : Fin n, (Q * ((p k : ℂ) • (A k ⊗ₖ D k)) * Q).trace).re =
          ∑ k : Fin n, p k * (Q * (A k ⊗ₖ D k) * Q).trace.re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact h2.symm.trans h1
  have hTermNN (k : Fin n) : 0 ≤ (Q * (A k ⊗ₖ D k) * Q).trace.re := by
    have hPos : (Q * (A k ⊗ₖ D k) * Q).PosSemidef := by
      have hProd : (A k ⊗ₖ D k).PosSemidef := (hA k).kronecker (hD k)
      simpa only [hQh.eq] using hProd.conjTranspose_mul_mul_same Q
    have hEv := hPos.isHermitian.trace_eq_sum_eigenvalues
    rw [hEv, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using hPos.eigenvalues_nonneg i
  have hMul0 : p m * (Q * (A m ⊗ₖ D m) * Q).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k) (hTermNN k)).mp
      hTrRe m (Finset.mem_univ m)
  have hRe0 : (Q * (A m ⊗ₖ D m) * Q).trace.re = 0 :=
    (mul_eq_zero.mp hMul0).resolve_left (ne_of_gt hpm)
  have hPosM : (Q * (A m ⊗ₖ D m) * Q).PosSemidef := by
    simpa only [hQh.eq] using ((hA m).kronecker (hD m)).conjTranspose_mul_mul_same Q
  have hTrM0 : (Q * (A m ⊗ₖ D m) * Q).trace = 0 := by
    apply Complex.ext
    · exact hRe0
    · rw [hPosM.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by simp
  have hQAD : Q * (A m ⊗ₖ D m) = 0 :=
    posSemidef_mul_zero_of_trace_zero Q (A m ⊗ₖ D m) hQh ((hA m).kronecker (hD m)) hTrM0
  have hPAD : P * (A m ⊗ₖ D m) = A m ⊗ₖ D m := by
    have hSub : A m ⊗ₖ D m - P * (A m ⊗ₖ D m) = 0 := by
      simpa only [Q, Matrix.sub_mul, Matrix.one_mul] using hQAD
    exact (sub_eq_zero.mp hSub).symm
  have hADP : (A m ⊗ₖ D m) * P = A m ⊗ₖ D m := by
    have hAdj := congrArg Matrix.conjTranspose hPAD
    rwa [Matrix.conjTranspose_mul, hPh.eq, ((hA m).kronecker (hD m)).isHermitian.eq] at hAdj
  rw [hPAD, hADP]

/-! ### Section 3: Cross-Order Arm Orthogonality (`A_r A_sᴴ = 0`) & Bridge to `IGGIFinal` -/

/-- Each comparison-supported terminal arm `A_r = matterBlock ctx.T r i * P` is an exact
right eigenoperator of `Ktilde` with eigenvalue `f i * physicalSign r.1`. -/
theorem ctx_comparison_support_arm_eigen (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (r i : Label B) :
    (matterBlock ctx.T r i * comparisonSupportProj ctx f Ktilde) * Ktilde =
      (f i * physicalSign r.1) • (matterBlock ctx.T r i * comparisonSupportProj ctx f Ktilde) := by
  let P := comparisonSupportProj ctx f Ktilde
  let J := reachedOrderReflection ctx
  have hTu := ctx.hG_unit _ ctx.hT_mem
  have hComm : Commute Ktilde P := ctx_comparisonSupportProj_commute_involution ctx f hf Ktilde hKh hKsq
  have hJP (k : Label B) :
      matterBlock J k i * P = if k = i then f i • (Ktilde * P) else 0 := by
    have h0 := comparisonSupportProj_defect_zero ctx f Ktilde k i
    rw [comparisonDefectBlock, Matrix.sub_mul] at h0
    have h1 := sub_eq_zero.mp h0
    by_cases hki : k = i
    · subst hki; simpa [Matrix.smul_mul] using h1
    · simpa [hki] using h1
  have hTJ : ctx.T * J = outputOrderSign (M := Label B) Prod.fst * ctx.T := by
    simp only [J, reachedOrderReflection, ← Matrix.mul_assoc, hTu.2, Matrix.one_mul]
  have hBlk := congrArg (fun W => matterBlock W r i * P) hTJ
  dsimp only at hBlk
  have hL : matterBlock (ctx.T * J) r i * P = f i • ((matterBlock ctx.T r i * P) * Ktilde) := by
    rw [matterBlock_mul, Matrix.sum_mul, Finset.sum_eq_single i]
    · rw [Matrix.mul_assoc, hJP i, if_pos rfl, Matrix.mul_smul, hComm.eq, Matrix.mul_assoc]
    · intro k _ hki
      rw [Matrix.mul_assoc, hJP k, if_neg hki, Matrix.mul_zero]
    · simp
  have hR : matterBlock (outputOrderSign (M := Label B) Prod.fst * ctx.T) r i * P =
      physicalSign r.1 • (matterBlock ctx.T r i * P) := by
    have hM : matterBlock (outputOrderSign (M := Label B) Prod.fst * ctx.T) r i =
        physicalSign r.1 • matterBlock ctx.T r i := by
      rcases r with ⟨ra, rb⟩
      ext p q
      simp only [matterBlock, outputOrderSign, Matrix.smul_apply, smul_eq_mul, physicalSign]
      fin_cases ra <;> simp
    rw [hM, Matrix.smul_mul]
  rw [hL, hR] at hBlk
  have hfsq : f i * f i = 1 := by rcases hf i with h | h <;> simp [h]
  calc
    (matterBlock ctx.T r i * P) * Ktilde
        = (f i * f i) • ((matterBlock ctx.T r i * P) * Ktilde) := by rw [hfsq, one_smul]
    _ = f i • (f i • ((matterBlock ctx.T r i * P) * Ktilde)) := by rw [mul_smul]
    _ = f i • (physicalSign r.1 • (matterBlock ctx.T r i * P)) := by rw [hBlk]
    _ = (f i * physicalSign r.1) • (matterBlock ctx.T r i * P) := by rw [smul_smul]

/-- **Cross-Order Arm Orthogonality (All Finite Buses `B`, Arbitrary Singular `ω`):**
For any input label `i` and any two output labels `r, s` in different physical output orders
(`r.1 ≠ s.1`), the comparison-supported terminal arms `A_r = T_{r,i} P` and `A_s = T_{s,i} P`
satisfy `A_r * A_sᴴ = 0` identically. -/
theorem ctx_comparison_support_arm_cross_order_orth (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (i r s : Label B) (hrs : r.1 ≠ s.1) :
    (matterBlock ctx.T r i * comparisonSupportProj ctx f Ktilde) *
      (matterBlock ctx.T s i * comparisonSupportProj ctx f Ktilde)ᴴ = 0 := by
  rcases r with ⟨ra, rb⟩
  rcases s with ⟨sa, sb⟩
  dsimp only at hrs ⊢
  let P := comparisonSupportProj ctx f Ktilde
  let Ar := matterBlock ctx.T (ra, rb) i * P
  let As := matterBlock ctx.T (sa, sb) i * P
  have hEr : Ar * Ktilde = (f i * physicalSign ra) • Ar :=
    ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq (ra, rb) i
  have hEs : As * Ktilde = (f i * physicalSign sa) • As :=
    ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq (sa, sb) i
  have hfsq : f i * f i = 1 := by rcases hf i with h | h <;> simp [h]
  have hSignProd : (f i * physicalSign ra) * star (f i * physicalSign sa) = -1 := by
    have hStarF : star (f i) = f i := by rcases hf i with h | h <;> simp [h]
    have hStarS : star (physicalSign sa) = physicalSign sa := by
      fin_cases sa <;> simp [physicalSign]
    have hOpp : physicalSign ra * physicalSign sa = -1 := by
      fin_cases ra <;> fin_cases sa <;> simp_all [physicalSign]
    rw [star_mul', hStarF, hStarS]
    calc
      (f i * physicalSign ra) * (f i * physicalSign sa)
          = (f i * f i) * (physicalSign ra * physicalSign sa) := by ring
      _ = -1 := by rw [hfsq, hOpp, one_mul]
  have hNeg : Ar * Asᴴ = -(Ar * Asᴴ) := by
    have hEsAdj : Ktilde * Asᴴ = star (f i * physicalSign sa) • Asᴴ := by
      have h := congrArg Matrix.conjTranspose hEs
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hKh.eq] using h
    calc
      Ar * Asᴴ = Ar * (Ktilde * Ktilde) * Asᴴ := by rw [hKsq, Matrix.mul_one]
      _ = (Ar * Ktilde) * (Ktilde * Asᴴ) := by simp only [Matrix.mul_assoc]
      _ = ((f i * physicalSign ra) • Ar) * (star (f i * physicalSign sa) • Asᴴ) := by
            rw [hEr, hEsAdj]
      _ = ((f i * physicalSign ra) * star (f i * physicalSign sa)) • (Ar * Asᴴ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = -(Ar * Asᴴ) := by rw [hSignProd, neg_one_smul]
  have hTwo : (2 : ℂ) • (Ar * Asᴴ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hNeg
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

/-- Direct connection to `IGGIFinal`: every phase-incident terminal column has two distinct
nonprojection comparison-supported arms in the SAME physical output order. -/
theorem ctx_comparison_support_phase_requires_two_same_order_arms (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ r s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      (let A := matterBlock ctx.T r i * comparisonSupportProj ctx f Ktilde
       (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) ∧
      (let A := matterBlock ctx.T s i * comparisonSupportProj ctx f Ktilde
       (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) :=
  ctx_phase_requires_two_nonprojection_prepared_arms_same_order ctx H hk (Ktilde * ctx.ω.matrix) f
    hCompare (comparisonSupportProj ctx f Ktilde)
    (comparisonSupportProj_isHermitian ctx f Ktilde)
    (comparisonSupportProj_idem ctx f Ktilde)
    (ctx_comparisonSupportProj_mul_omega ctx f Ktilde hCompare).2 i j hij he

/-! ### Section 4: Comparison Linear Space `L` & PPT Cone `𝒞` -/

/-- Real linear feasibility space `L` of Hermitian `4 × 4` matrices annihilating
`operatorKernelSpan ctx`, supported on `comparisonSupportProj ctx f Ktilde`, and commuting
with `Ktilde`. -/
def comparisonConeSpace (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter) :
    Set Matter :=
  { σ : Matter |
    σ.IsHermitian ∧
    (∀ A ∈ operatorKernelSpan ctx, (σ * A).trace = 0) ∧
    comparisonSupportProj ctx f Ktilde * σ * comparisonSupportProj ctx f Ktilde = σ ∧
    Commute Ktilde σ }

/-- Exact 4-dimensional PPT feasibility cone `𝒞 = {σ ∈ L : σ ⪰ 0, σ^Γ ⪰ 0}`. -/
def comparisonPPTCone (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter) :
    Set Matter :=
  { σ ∈ comparisonConeSpace ctx f Ktilde |
    σ.PosSemidef ∧ (Classification.partialTranspose σ).PosSemidef }

/-- The actual native preparation `ctx.ω.matrix` unconditionally belongs to
`comparisonPPTCone ctx f Ktilde` for every finite bus `B` and every singular/full-rank `ctx.ω`. -/
theorem ctx_omega_mem_comparisonPPTCone (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ctx.ω.matrix ∈ comparisonPPTCone ctx f Ktilde := by
  have hP := ctx_comparisonSupportProj_mul_omega ctx f Ktilde hCompare
  refine ⟨⟨ctx.ω.positive.isHermitian,
    fun A hA => ctx_operatorKernelSpan_trace_zero ctx hA,
    by rw [hP.1, hP.2], hComm⟩,
    ctx.ω.positive,
    Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep⟩

/-! ### Section 5: Unified Returns (Stage 1 Commutant Guard + Dual `11/1000` PPT-Margin) -/

/-- **Cone-to-Stage-1 Return (Zero / Relative-Clock Commutant Exit):**
If `comparisonPPTCone ctx f Ktilde` collapses to `{0}` (covering `EMPTY_L` and `E1`), or if every
`σ ∈ comparisonPPTCone` commutes with `relativeClockA ctx ⊗ 1` or `1 ⊗ relativeClockB ctx`,
then `False` follows immediately via Module #85's `ctx_false_of_relativeClock_commutant_A/B`. -/
theorem ctx_false_of_comparisonPPTCone_commutant_or_zero (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hCone :
      (∀ σ ∈ comparisonPPTCone ctx f Ktilde, σ = 0) ∨
      (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
        (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ = σ * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∨
      (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
        ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ = σ * ((1 : QMat) ⊗ₖ relativeClockB ctx))) :
    False := by
  have hMem := ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare
  rcases hCone with hZero | hA | hB
  · have h0 := hZero ctx.ω.matrix hMem
    have hTr := ctx.ω.trace_one
    rw [h0, Matrix.trace_zero] at hTr
    exact zero_ne_one hTr
  · have hN_ns : ∀ c : ℂ, relativeClockA ctx ≠ c • (1 : QMat) := fun c hc =>
      ctx.hTO_not_prop.1 c (by
        calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
                rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
          _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
          _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one])
    exact ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx) hN_ns rfl
      (hA ctx.ω.matrix hMem)
  · have hN_ns : ∀ c : ℂ, relativeClockB ctx ≠ c • (1 : QMat) := fun c hc =>
      ctx.hTO_not_prop.2 c (by
        calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
                rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
          _ = ctx.LB 1 * relativeClockB ctx := by simp only [relativeClockB, Matrix.mul_assoc]
          _ = c • ctx.LB 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one])
    exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx) hN_ns rfl
      (hB ctx.ω.matrix hMem)

private theorem trace_partialTranspose_mul (A D : Matter) :
    (Classification.partialTranspose A * D).trace = (A * Classification.partialTranspose D).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Classification.partialTranspose]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext a1
    rw [Finset.sum_comm]
    arg 2; ext a2
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext a1
    rw [Finset.sum_comm]
    arg 2; ext a2
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_comm]

private theorem trace_posSemidef_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D : CMatrix ι ι) (hA : A.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (A * D).trace.re := by
  let hAh := hA.isHermitian
  let U : CMatrix ι ι := hAh.eigenvectorUnitary
  let s : ι → ℂ := fun p => ((Real.sqrt (hAh.eigenvalues p) : ℝ) : ℂ)
  let R : CMatrix ι ι := U * Matrix.diagonal s * Uᴴ
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hSpec : A = U * Matrix.diagonal (fun p => (hAh.eigenvalues p : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hAh.spectral_theorem
  have hRh : Rᴴ = R := by
    have hD1 : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext p; simp [s]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD1, ← Matrix.mul_assoc]
  have hRR : R * R = A := by
    have hS2 : Matrix.diagonal s * Matrix.diagonal s =
        Matrix.diagonal (fun p => (hAh.eigenvalues p : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext p
      simp only [s]
      norm_cast
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg p)
    calc
      R * R = U * (Matrix.diagonal s * (Uᴴ * U) * Matrix.diagonal s) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = A := by rw [hS2, ← hSpec]
  have hConjPos : (R * D * R).PosSemidef := by
    simpa only [hRh] using hD.conjTranspose_mul_mul_same R
  have hTrEq : (A * D).trace = (R * D * R).trace := by
    rw [← hRR, Matrix.mul_assoc, Matrix.trace_mul_comm R, ← Matrix.mul_assoc]
  rw [hTrEq, hConjPos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hConjPos.eigenvalues_nonneg i

private theorem terminalMatter_linear_comb (ctx : QuantumContext B)
    (c : Label B → ℂ) (X : Label B → BusMat B) :
    terminalMatter ctx (∑ k : Label B, c k • X k) =
      ∑ k : Label B, c k • terminalMatter ctx (X k) := by
  ext p q
  simp only [terminalMatter, partialTraceRight, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hKron : ctx.ω.matrix ⊗ₖ (∑ k : Label B, c k • X k) =
      ∑ k : Label B, c k • (ctx.ω.matrix ⊗ₖ X k) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hKron, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- **Dual `11/1000` PPT-Margin Return (`HeadlineShadowGDecision.not_gie_of_posSemidef_add_margin`):**
If for every pure unit mediator vector `η` and every matter effect `0 ⪯ Q ⪯ 1`, the pulled-back
shifted observable `(11/1000) • 1 + Φ_η^*(Q^Γ)` lies in `L⊥ + PSD + Γ(PSD)`, then spectral
decomposition of the mediator density `ρ` bounds the negative spectral weight of `ρ_out^Γ` by
`11/1000` and excludes `GIE+` natively. -/
theorem quantum_not_gie_of_comparisonPPTCone_dual_margin
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hDual : ∀ (η : Label B → ℂ), (∑ i : Label B, star (η i) * η i = 1) →
      ∀ (Q : Matter), Q.PosSemidef → ((1 : Matter) - Q).PosSemidef →
      ∃ (A S₁ S₂ : Matter),
        (∀ σ ∈ comparisonConeSpace ctx f Ktilde, (σ * A).trace = 0) ∧
        S₁.PosSemidef ∧ S₂.PosSemidef ∧
        ((11 / 1000 : ℂ) • (1 : Matter) +
          operatorEffect ctx.T (Matrix.vecMulVec η (star η))
            (Classification.partialTranspose Q ⊗ₖ (1 : BusMat B))) =
          A + S₁ + Classification.partialTranspose S₂) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hMem := ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare
  let R_out : Matter := terminalMatter ctx ρ.matrix
  let R_pt : Matter := Classification.partialTranspose R_out
  have hR_out_herm : R_out.IsHermitian := by
    have h1 := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.positive.isHermitian
    rwa [hOut] at h1
  have hR_pt_herm : R_pt.IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hR_out_herm.eq (a1, b2)) (a2, b1)
    simpa [R_pt, Classification.partialTranspose, Matrix.conjTranspose_apply] using h
  -- Negative spectral projector `Q_-` and negative part `E_-` of `R_pt`:
  let U : Matter := hR_pt_herm.eigenvectorUnitary
  let ev : Path → ℝ := hR_pt_herm.eigenvalues
  let Q_neg : Matter := U * Matrix.diagonal (fun p => ((if ev p < 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ
  let E_neg : Matter := U * Matrix.diagonal (fun p => ((max 0 (-ev p) : ℝ) : ℂ)) * Uᴴ
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR_pt_herm.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR_pt_herm.eigenvectorUnitary
  have hSpec : R_pt = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hR_pt_herm.spectral_theorem
  have hDiagPos (d : Path → ℝ) (hd : ∀ p, 0 ≤ d p) :
      (U * Matrix.diagonal (fun p => (d p : ℂ)) * Uᴴ).PosSemidef := by
    have hD : (Matrix.diagonal (fun p => (d p : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun p => by exact_mod_cast hd p
    simpa only [Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
  have hQ_pos : Q_neg.PosSemidef :=
    hDiagPos (fun p => if ev p < 0 then 1 else 0) (fun p => by dsimp only; split <;> norm_num)
  have hQ_le : ((1 : Matter) - Q_neg).PosSemidef := by
    have hEq : (1 : Matter) - Q_neg =
        U * Matrix.diagonal (fun p => ((if ev p < 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : Matter) = U * Matrix.diagonal (fun _ : Path => (1 : ℂ)) * Uᴴ := by
        simp [hUr]
      rw [h1,
        show Q_neg = U * Matrix.diagonal (fun p => ((if ev p < 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ from rfl,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases hp : ev p < 0 <;> simp [hp]
      · simp [hpq]
    rw [hEq]
    exact hDiagPos (fun p => if ev p < 0 then 0 else 1) (fun p => by dsimp only; split <;> norm_num)
  have hE_pos : E_neg.PosSemidef :=
    hDiagPos (fun p => max 0 (-ev p)) (fun p => le_max_left 0 _)
  have hRE_pos : (R_pt + E_neg).PosSemidef := by
    have hEq : R_pt + E_neg =
        U * Matrix.diagonal (fun p => ((ev p + max 0 (-ev p) : ℝ) : ℂ)) * Uᴴ := by
      rw [hSpec, show E_neg = U * Matrix.diagonal (fun p => ((max 0 (-ev p) : ℝ) : ℂ)) * Uᴴ from rfl,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    rw [hEq]
    exact hDiagPos (fun p => ev p + max 0 (-ev p)) (fun p => by
      have h := le_max_right (0 : ℝ) (-ev p); linarith)
  have hQR_eq : (Q_neg * R_pt).trace = -(E_neg.trace) := by
    have hProd : Q_neg * R_pt = -E_neg := by
      have hD : Matrix.diagonal (fun p => ((if ev p < 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
          Matrix.diagonal (fun p => (ev p : ℂ)) =
          -Matrix.diagonal (fun p => ((max 0 (-ev p) : ℝ) : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext p q
        by_cases hpq : p = q
        · subst hpq
          by_cases hp : ev p < 0
          · have hm : max (0 : ℝ) (-ev p) = -ev p := max_eq_right (by linarith)
            simp [hp, hm]
          · have hm : max (0 : ℝ) (-ev p) = 0 := max_eq_left (by linarith)
            simp [hp, hm]
        · simp [hpq]
      calc
        Q_neg * R_pt
            = U * (Matrix.diagonal (fun p => ((if ev p < 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by
              rw [hSpec]; simp only [Q_neg, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun p => ((if ev p < 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
              Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by rw [hUl, Matrix.mul_one]
        _ = -E_neg := by rw [hD, Matrix.mul_neg, Matrix.neg_mul]
    rw [hProd, Matrix.trace_neg]
  -- Pure-state bound from `hDual`:
  have hPureBound (η : Label B → ℂ) (hη : ∑ i : Label B, star (η i) * η i = 1) :
      -(11 / 1000 : ℝ) ≤
        (Q_neg * Classification.partialTranspose
          (terminalMatter ctx (Matrix.vecMulVec η (star η)))).trace.re := by
    obtain ⟨A, S₁, S₂, hA, hS₁, hS₂, hDecomp⟩ := hDual η hη Q_neg hQ_pos hQ_le
    have hPair := congrArg (fun X : Matter => (ctx.ω.matrix * X).trace.re) hDecomp
    have hL :
        (ctx.ω.matrix * ((11 / 1000 : ℂ) • (1 : Matter) +
          operatorEffect ctx.T (Matrix.vecMulVec η (star η))
            (Classification.partialTranspose Q_neg ⊗ₖ (1 : BusMat B)))).trace.re =
          (11 / 1000 : ℝ) +
            (Q_neg * Classification.partialTranspose
              (terminalMatter ctx (Matrix.vecMulVec η (star η)))).trace.re := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        ctx.ω.trace_one, smul_eq_mul, mul_one, trace_operatorEffect, trace_partialTrace_pairing]
      change (((11 / 1000 : ℂ) +
        (Classification.partialTranspose Q_neg *
          terminalMatter ctx (Matrix.vecMulVec η (star η))).trace)).re = _
      rw [trace_partialTranspose_mul, Complex.add_re]
      norm_num
    have hR :
        0 ≤ (ctx.ω.matrix * (A + S₁ + Classification.partialTranspose S₂)).trace.re := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hA _ hMem.1,
        zero_add, Complex.add_re]
      have h1 : 0 ≤ (ctx.ω.matrix * S₁).trace.re :=
        trace_posSemidef_mul_nonneg ctx.ω.matrix S₁ hMem.2.1 hS₁
      have h2 : 0 ≤ (ctx.ω.matrix * Classification.partialTranspose S₂).trace.re := by
        rw [← trace_partialTranspose_mul]
        exact trace_posSemidef_mul_nonneg (Classification.partialTranspose ctx.ω.matrix) S₂
          hMem.2.2 hS₂
      linarith
    dsimp only at hPair
    linarith
  -- Extend from pure unit vectors `η` to arbitrary mediator density `ρ` via spectral decomposition:
  have hMixBound : -(11 / 1000 : ℝ) ≤ (Q_neg * R_pt).trace.re := by
    let hρh := ρ.positive.isHermitian
    let V : BusMat B := hρh.eigenvectorUnitary
    let lam : Label B → ℝ := hρh.eigenvalues
    let e (k : Label B) : Label B → ℂ := fun i => V i k
    have hUnit (k : Label B) : ∑ i : Label B, star (e k i) * e k i = 1 := by
      have h1 := congrFun (congrFun (Unitary.coe_star_mul_self hρh.eigenvectorUnitary) k) k
      simpa [e, Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have hρDecomp : ρ.matrix = ∑ k : Label B, (lam k : ℂ) • Matrix.vecMulVec (e k) (star (e k)) := by
      have hSpecρ : ρ.matrix = V * Matrix.diagonal (fun k => (lam k : ℂ)) * Vᴴ := by
        simpa only [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hρh.spectral_theorem
      rw [hSpecρ]
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply, e]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hLamSum : (∑ k : Label B, lam k) = 1 := by
      have h1 := congrArg Complex.re (hρh.trace_eq_sum_eigenvalues.symm.trans ρ.trace_one)
      simpa [lam, Complex.re_sum] using h1
    have hLamNN (k : Label B) : 0 ≤ lam k := ρ.positive.eigenvalues_nonneg k
    have hR_sum :
        (Q_neg * R_pt).trace.re =
          ∑ k : Label B, lam k *
            (Q_neg * Classification.partialTranspose
              (terminalMatter ctx (Matrix.vecMulVec (e k) (star (e k))))).trace.re := by
      have hPtSum :
          R_pt = ∑ k : Label B, (lam k : ℂ) •
            Classification.partialTranspose (terminalMatter ctx (Matrix.vecMulVec (e k) (star (e k)))) := by
        change Classification.partialTranspose (terminalMatter ctx ρ.matrix) = _
        rw [hρDecomp, terminalMatter_linear_comb, Classification.partialTranspose_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Classification.partialTranspose]
      rw [hPtSum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hR_sum]
    calc
      -(11 / 1000 : ℝ) = ∑ k : Label B, lam k * (-(11 / 1000 : ℝ)) := by
          rw [← Finset.sum_mul, hLamSum, one_mul]
      _ ≤ ∑ k : Label B, lam k *
            (Q_neg * Classification.partialTranspose
              (terminalMatter ctx (Matrix.vecMulVec (e k) (star (e k))))).trace.re :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hPureBound (e k) (hUnit k)) (hLamNN k)
  have hTrE_le : E_neg.trace.re ≤ 11 / 1000 := by
    have h := congrArg Complex.re hQR_eq
    rw [Complex.neg_re] at h
    linarith
  apply not_gie_of_posSemidef_add_margin m E_neg hE_pos
  · rwa [hOut]
  · exact hTrE_le

/-- **Master Conditional Return for `ROUTE-B2-R2-IGGI-COMPARISON-SUPPORT-PPT-MARGIN`:**
Given the literal reached comparison (via `ctx_reached_comparison_matter_sign_all_bus`), if the
open uniform all-`|B|` elimination step (`hExit`) places `comparisonPPTCone` into EITHER the
zero/relative-clock-commutant branch (consuming Module #85) OR the `11/1000` dual PPT-margin
branch (consuming `not_gie_of_posSemidef_add_margin`), then `GIE+` is excluded natively. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_comparison_cone_exit
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hExit : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      ((∀ σ ∈ comparisonPPTCone ctx f Ktilde, σ = 0) ∨
       (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
         (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ = σ * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∨
       (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
         ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ = σ * ((1 : QMat) ⊗ₖ relativeClockB ctx))) ∨
      (∀ (η : Qubit × Fin rest → ℂ), (∑ i : Qubit × Fin rest, star (η i) * η i = 1) →
        ∀ (Q : Matter), Q.PosSemidef → ((1 : Matter) - Q).PosSemidef →
        ∃ (A S₁ S₂ : Matter),
          (∀ σ ∈ comparisonConeSpace ctx f Ktilde, (σ * A).trace = 0) ∧
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          ((11 / 1000 : ℂ) • (1 : Matter) +
            operatorEffect ctx.T (Matrix.vecMulVec η (star η))
              (Classification.partialTranspose Q ⊗ₖ (1 : BusMat (Fin rest)))) =
            A + S₁ + Classification.partialTranspose S₂)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, _, hKh, hKcomm, hKsq, hCmp⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  let Ktilde := involutionExt K hKh
  have hKth : Ktilde.IsHermitian := involutionExt_isHermitian K hKh
  have hKtsq : Ktilde * Ktilde = 1 := involutionExt_sq K hKh
  have hKtcomm : Commute Ktilde ctx.ω.matrix :=
    involutionExt_commute K hKh ctx.ω.matrix ctx.ω.positive.isHermitian hKcomm hKsq
  have hCmp' : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    rw [involutionExt_mul_eq K hKh ctx.ω.matrix hKsq]
    exact hCmp
  rcases hExit f Ktilde hf hKth hKtsq hKtcomm hCmp' with hCommExit | hDualExit
  · exact (ctx_false_of_comparisonPPTCone_commutant_or_zero ctx f Ktilde hKtcomm hCmp' hCommExit).elim
  · exact quantum_not_gie_of_comparisonPPTCone_dual_margin m ctx f Ktilde hKtcomm hCmp' ρ hOut hDualExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
