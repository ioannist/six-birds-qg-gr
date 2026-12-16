import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT

/-!
# Sign-Sector Decoupling of `H`, Two-Qubit PT At-Most-One-Negative-Eigenvalue Theorem,
and Non-Strict Sign-Sector Margin-Pencil Return (`ROUTE-B2-R2-IGGI-SIGN-SECTOR-MARGIN-PENCIL`)

This module mechanizes the three clean, unconditional, arbitrary-finite-bus (`{B : Type}`)
uniform structural bridges of `ROUTE-B2-R2-IGGI-SIGN-SECTOR-MARGIN-PENCIL`:

1. **Sign-Sector Decoupling of `H` (`ctx_strict_H_zero_across_sign_sectors`):**
   Using Module #90's comparison-supported arm eigenoperator identity
   `(T_{r,i} P) Ktilde = (f i * physicalSign r.1) • (T_{r,i} P)`, we prove that for every
   `σ ∈ comparisonConeSpace ctx f Ktilde` and every `i, j` with `f i ≠ f j`,
   `T_{r,i} σ T_{r,j}ᴴ = 0` for all `r`, forcing `H i j = 0` across sign sectors.

2. **Two-Qubit Partial Transpose At-Most-One-Negative-Eigenvalue Theorem
   (`two_qubit_partialTranspose_at_most_one_neg_eigenvalue`, Sanpera–Tarrach–Vidal 1998):**
   Every PSD two-qubit matrix `M : CMatrix Path Path` has at most one negative eigenvalue in
   `Classification.partialTranspose M`, proved via `det(U + t V) = 0` over algebraically closed `ℂ`
   yielding a nonzero product vector in any 2-dimensional negative subspace.
   Consequently, any uniform unit-vector lower bound `-(ε : ℝ) ≤ Re(vᴴ M^Γ v)` produces a
   rank-`≤ 1` PSD slack `E` with `M^Γ + E ⪰ 0` and `Re(Tr(E)) ≤ ε`.

3. **Non-Strict Sign-Sector Shifted Mediator Pencil Return
   (`quantum_not_gie_of_shiftedMarginPencil_signSectors_posSemidef` and
   `quantum_strict_b2_r2_iggi_cross_not_gie_of_sign_sector_pencil_or_commutant`):**
   Because `H` decouples across `S_+ = {i | f i = 1}` and `S_- = {i | f i = -1}`, non-strict
   PSD of both sign-sector blocks of
   `shiftedMarginPencil ctx H v = (11/1000) • 1 + mediatorMatrix ctx H v`
   for every unit `v ∈ ℂ⁴` directly excludes `GIE+` via
   `HeadlineShadowGDecision.not_gie_of_posSemidef_add_margin` — completely bypassing the
   unclosed dual sum `L⊥ + PSD + Γ(PSD)` and working even at boundary equality.

Per Phase 0A Kill Criterion 3 (`T_cz_real` sharpness control showing single-step `T_{r,i}`
expansion cannot establish `M_{ω,v} ⪰ 0` without multi-step group products `T^2, T*D`),
the group-product elimination step remains an explicit open premise with zero circular wrappers.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Unconditional Sign-Sector Decoupling of `H` (`H_{ij} = 0` for `f_i ≠ f_j`) -/

/-- **Cross-Sign Arm Vanishing (`T_{r,i} σ T_{r,j}ᴴ = 0` when `f_i ≠ f_j`):**
For every `σ ∈ comparisonConeSpace ctx f Ktilde` (in particular `σ = ctx.ω.matrix`),
every output label `r`, and any two input labels `i, j` in opposite comparison sign sectors
(`f i ≠ f j`), the cross-sign operator `matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ`
vanishes identically. -/
theorem ctx_comparison_arm_cross_sign_zero (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    {σ : Matter} (hσ : σ ∈ comparisonConeSpace ctx f Ktilde)
    (r i j : Label B) (hneq : f i ≠ f j) :
    matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ = 0 := by
  let P := comparisonSupportProj ctx f Ktilde
  have hPh : P.IsHermitian := comparisonSupportProj_isHermitian ctx f Ktilde
  have hPσP : P * σ * P = σ := hσ.2.2.1
  have hKcomm : Ktilde * σ = σ * Ktilde := hσ.2.2.2.eq
  let Ai := matterBlock ctx.T r i * P
  let Aj := matterBlock ctx.T r j * P
  have hEi : Ai * Ktilde = (f i * physicalSign r.1) • Ai :=
    ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq r i
  have hEj : Aj * Ktilde = (f j * physicalSign r.1) • Aj :=
    ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq r j
  have hEjAdj : Ktilde * Ajᴴ = star (f j * physicalSign r.1) • Ajᴴ := by
    have h := congrArg Matrix.conjTranspose hEj
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hKh.eq] using h
  have hSignProd : (f i * physicalSign r.1) * star (f j * physicalSign r.1) = -1 := by
    have hStarFj : star (f j) = f j := by rcases hf j with h | h <;> simp [h]
    have hStarS : star (physicalSign r.1) = physicalSign r.1 := by
      rcases r with ⟨ra, rb⟩
      fin_cases ra <;> simp [physicalSign]
    have hSsq : physicalSign r.1 * physicalSign r.1 = 1 := by
      rcases r with ⟨ra, rb⟩
      fin_cases ra <;> simp [physicalSign]
    have hOpp : f i * f j = -1 := by
      rcases hf i with hi | hi <;> rcases hf j with hj | hj
      · exact (hneq (hi.trans hj.symm)).elim
      · simp [hi, hj]
      · simp [hi, hj]
      · exact (hneq (hi.trans hj.symm)).elim
    rw [star_mul', hStarFj, hStarS]
    calc
      (f i * physicalSign r.1) * (f j * physicalSign r.1)
          = (f i * f j) * (physicalSign r.1 * physicalSign r.1) := by ring
      _ = -1 := by rw [hOpp, hSsq, mul_one]
  have hRewrite : matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ = Ai * σ * Ajᴴ := by
    calc
      matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ
          = matterBlock ctx.T r i * (P * σ * P) * (matterBlock ctx.T r j)ᴴ := by rw [hPσP]
      _ = (matterBlock ctx.T r i * P) * σ * (Pᴴ * (matterBlock ctx.T r j)ᴴ) := by
            rw [hPh.eq]; simp only [Matrix.mul_assoc]
      _ = Ai * σ * Ajᴴ := by simp only [Ai, Aj, Matrix.conjTranspose_mul]
  rw [hRewrite]
  have hNeg : Ai * σ * Ajᴴ = -(Ai * σ * Ajᴴ) := by
    calc
      Ai * σ * Ajᴴ = Ai * ((Ktilde * Ktilde) * σ) * Ajᴴ := by rw [hKsq, Matrix.one_mul]
      _ = (Ai * Ktilde) * (Ktilde * σ) * Ajᴴ := by simp only [Matrix.mul_assoc]
      _ = (Ai * Ktilde) * (σ * Ktilde) * Ajᴴ := by rw [hKcomm]
      _ = (Ai * Ktilde) * σ * (Ktilde * Ajᴴ) := by simp only [Matrix.mul_assoc]
      _ = ((f i * physicalSign r.1) • Ai) * σ * (star (f j * physicalSign r.1) • Ajᴴ) := by
            rw [hEi, hEjAdj]
      _ = ((f i * physicalSign r.1) * star (f j * physicalSign r.1)) • (Ai * σ * Ajᴴ) := by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = -(Ai * σ * Ajᴴ) := by rw [hSignProd, neg_one_smul]
  have hTwo : (2 : ℂ) • (Ai * σ * Ajᴴ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hNeg
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

/-- **Unconditional Sign-Sector Decoupling of `H` (All Finite Nonempty Buses `B`):**
In any Strict B2 `QuantumContext B` with weighted comparison `hCompare` (`f i ∈ {±1}`),
the shadow phase generator `H` vanishes identically across sign sectors: `f i ≠ f j → H i j = 0`. -/
theorem ctx_strict_H_zero_across_sign_sectors (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hneq : f i ≠ f j) :
    H i j = 0 := by
  have hij : i ≠ j := fun hEq => hneq (congrArg f hEq)
  have hωMem : ctx.ω.matrix ∈ comparisonConeSpace ctx f Ktilde :=
    (ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare).1
  let X : BusMat B := Matrix.single i j (1 : ℂ)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · -- Trace of `compressedEffect ctx.ω.matrix ctx.T r * E_{i,j}` equals `Tr(T_{r,i} ω T_{r,j}ᴴ) = 0`:
      have hZero : matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ = 0 :=
        ctx_comparison_arm_cross_sign_zero ctx f hf Ktilde hKh hKsq hωMem r i j hneq
      have hTrEq : (compressedEffect ctx.ω.matrix ctx.T r * X).trace =
          (matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ).trace := by
        rw [show X = Matrix.single i j (1 : ℂ) from rfl, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul]
        have hEntry (p q : Path) :
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
              ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i) q p := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          have hMid (s : Path) (k : Label B) :
              (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))) (q, j) (s, k) =
                if k = r then (matterBlock ctx.T r j)ᴴ q s else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_eq_single r]
              · by_cases hkr : k = r
                · subst hkr
                  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, matterBlock]
                · simp [Matrix.kroneckerMap_apply, Ne.symm hkr, hkr]
              · intro l _ hlr
                simp [Matrix.kroneckerMap_apply, Ne.symm hlr]
              · simp
            · intro t _ hts
              refine Finset.sum_eq_zero fun l _ => ?_
              simp [Matrix.kroneckerMap_apply, hts]
            · simp
          simp_rw [hMid]
          have hSum (s : Path) :
              (∑ k : Label B, (if k = r then (matterBlock ctx.T r j)ᴴ q s else 0) *
                ctx.T (s, k) (p, i)) =
              (matterBlock ctx.T r j)ᴴ q s * matterBlock ctx.T r i s p := by
            rw [Finset.sum_eq_single r]
            · simp [matterBlock]
            · intro k _ hkr; simp [hkr]
            · simp
          simp_rw [hSum]
          rfl
        have hLHS : compressedEffect ctx.ω.matrix ctx.T r j i =
            (ctx.ω.matrix * ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i)).trace := by
          change ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
              (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = _
          simp_rw [hEntry]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [hLHS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      rw [hTrEq, hZero, Matrix.trace_zero]
    · -- Trace of `orderProj c * E_{i,j}` vanishes since `i ≠ j` and `orderProj c` is diagonal:
      rw [show X = Matrix.single i j (1 : ℂ) from rfl, Matrix.trace_mul_single,
        MulOpposite.op_one, one_smul]
      simp [orderProj, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hTr0 : (H * X).trace = 0 := ((hk X).mp hKer).2
  rw [show X = Matrix.single i j (1 : ℂ) from rfl, Matrix.trace_mul_single,
    MulOpposite.op_one, one_smul] at hTr0
  have hSym : H i j = star (H j i) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
  rw [hSym, hTr0, star_zero]

/-! ## Section 2: Two-Qubit Partial Transpose At-Most-One-Negative-Eigenvalue Theorem
(Sanpera–Tarrach–Vidal 1998) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For any positive semidefinite two-qubit matrix `M : Matter` and any product vector
`w = α ⊗ β`, the partial-transpose expectation `wᴴ M^Γ w` is real and nonnegative. -/
theorem two_qubit_partialTranspose_product_quadForm_nonneg (M : Matter) (hM : M.PosSemidef)
    (α β : Qubit → ℂ) :
    0 ≤ (star (fun p : Path => α p.1 * β p.2) ⬝ᵥ
      (Classification.partialTranspose M *ᵥ (fun p : Path => α p.1 * β p.2))).re := by
  let w : Path → ℂ := fun p => α p.1 * β p.2
  let w' : Path → ℂ := fun p => α p.1 * star (β p.2)
  have hEq : star w ⬝ᵥ (Classification.partialTranspose M *ᵥ w) = star w' ⬝ᵥ (M *ᵥ w') := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, w', Classification.partialTranspose,
      Fintype.sum_prod_type, Finset.mul_sum, star_mul', star_star]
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
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  rw [hEq]
  have hNN : (0 : ℂ) ≤ star w' ⬝ᵥ (M *ᵥ w') :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w'
  exact (Complex.nonneg_iff.mp hNN).1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every linear span of two vectors in `ℂ² ⊗ ℂ²` contains a nonzero linear combination
that is a product vector `w = α ⊗ β`. -/
theorem two_qubit_exists_nonzero_product_in_span (u v : Path → ℂ) :
    ∃ (c₁ c₂ : ℂ) (α β : Qubit → ℂ),
      (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      (fun p : Path => c₁ * u p + c₂ * v p) = (fun p : Path => α p.1 * β p.2) := by
  have hRank1 (w : Path → ℂ) (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0) :
      ∃ α β : Qubit → ℂ, w = fun p : Path => α p.1 * β p.2 := by
    by_cases h00 : w (0, 0) ≠ 0
    · refine ⟨![1, w (1, 0) / w (0, 0)], ![w (0, 0), w (0, 1)], ?_⟩
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · simp
      · simp
      · simp [div_mul_cancel₀ _ h00]
      · have hEq : w (0, 0) * w (1, 1) = w (0, 1) * w (1, 0) := sub_eq_zero.mp hDet
        change w (1, 1) = (w (1, 0) / w (0, 0)) * w (0, 1)
        field_simp [h00]
        linear_combination hEq
    · push_neg at h00
      rw [h00, zero_mul, zero_sub, neg_eq_zero] at hDet
      rcases mul_eq_zero.mp hDet with h01 | h10
      · refine ⟨![0, 1], ![w (1, 0), w (1, 1)], ?_⟩
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [h00, h01]
      · refine ⟨![w (0, 1), w (1, 1)], ![0, 1], ?_⟩
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [h00, h10]
  -- Quadratic coefficients of `det(u + t • v) = a2 * t^2 + a1 * t + a0`:
  let a2 : ℂ := v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)
  let a1 : ℂ := u (0, 0) * v (1, 1) + v (0, 0) * u (1, 1) - u (0, 1) * v (1, 0) - v (0, 1) * u (1, 0)
  let a0 : ℂ := u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0)
  by_cases ha2 : a2 = 0
  · obtain ⟨α, β, hFact⟩ := hRank1 v ha2
    refine ⟨0, 1, α, β, Or.inr one_ne_zero, ?_⟩
    ext p; simp [hFact]
  · let p : Polynomial ℂ :=
      Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0
    have hpDeg : p.degree ≠ 0 := by
      have hT2 : (Polynomial.C a2 * Polynomial.X ^ 2 : Polynomial ℂ).degree = 2 := by
        simpa using Polynomial.degree_C_mul_X_pow 2 ha2
      have hT1 : (Polynomial.C a1 * Polynomial.X : Polynomial ℂ).degree < (2 : WithBot ℕ) := by
        have h1 : (Polynomial.C a1 * Polynomial.X : Polynomial ℂ).degree ≤
            (Polynomial.C a1).degree + (Polynomial.X : Polynomial ℂ).degree :=
          Polynomial.degree_mul_le _ _
        have h2 : (Polynomial.C a1).degree + (Polynomial.X : Polynomial ℂ).degree ≤ (0 : WithBot ℕ) + 1 := by
          rw [Polynomial.degree_X]
          exact add_le_add (Polynomial.degree_C_le : (Polynomial.C a1).degree ≤ (0 : WithBot ℕ)) le_rfl
        exact (h1.trans h2).trans_lt (by decide)
      have h12 : (Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X : Polynomial ℂ).degree = 2 := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact hT2
        · rw [hT2]; exact hT1
      have hFull : p.degree = 2 := by
        dsimp only [p]
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact h12
        · rw [h12]; exact Polynomial.degree_C_le.trans_lt (by decide)
      rw [hFull]; decide
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hpDeg
    have hDet :
        (1 * u (0, 0) + t * v (0, 0)) * (1 * u (1, 1) + t * v (1, 1)) -
          (1 * u (0, 1) + t * v (0, 1)) * (1 * u (1, 0) + t * v (1, 0)) = 0 := by
      simp only [Polynomial.IsRoot.def, p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, a2, a1, a0] at ht
      linear_combination ht
    obtain ⟨α, β, hFact⟩ := hRank1 (fun q : Path => 1 * u q + t * v q) hDet
    exact ⟨1, t, α, β, Or.inl one_ne_zero, hFact⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Sanpera–Tarrach–Vidal (1998) Two-Qubit Partial Transpose At-Most-One-Negative-Eigenvalue Theorem:**
For EVERY positive semidefinite two-qubit matrix `M : CMatrix Path Path`, its partial transpose
`Classification.partialTranspose M` has at most one negative eigenvalue. -/
theorem two_qubit_partialTranspose_at_most_one_neg_eigenvalue (M : Matter) (hM : M.PosSemidef)
    (hPt : (Classification.partialTranspose M).IsHermitian)
    (p q : Path) (hp : hPt.eigenvalues p < 0) (hq : hPt.eigenvalues q < 0) :
    p = q := by
  by_contra hpq
  let U : Matter := hPt.eigenvectorUnitary
  let ev : Path → ℝ := hPt.eigenvalues
  let u : Path → ℂ := fun i => U i p
  let v : Path → ℂ := fun i => U i q
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hPt.eigenvectorUnitary
  have hSpec : Classification.partialTranspose M = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hPt.spectral_theorem
  have huNorm : ∑ i : Path, star (u i) * u i = 1 := by
    have h := congrFun (congrFun hUl p) p
    simpa [u, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hvNorm : ∑ i : Path, star (v i) * v i = 1 := by
    have h := congrFun (congrFun hUl q) q
    simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have huvOrth : ∑ i : Path, star (u i) * v i = 0 := by
    have h := congrFun (congrFun hUl p) q
    simpa [u, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hpq] using h
  have hvuOrth : ∑ i : Path, star (v i) * u i = 0 := by
    have h := congrFun (congrFun hUl q) p
    simpa [u, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hpq] using h
  have hEigVec (k : Path) :
      Classification.partialTranspose M *ᵥ (fun i => U i k) = (ev k : ℂ) • (fun i => U i k) := by
    ext i
    rw [hSpec]
    have hMul : (U * Matrix.diagonal (fun r => (ev r : ℂ)) * Uᴴ) *ᵥ (fun j => U j k) =
        U *ᵥ (Matrix.diagonal (fun r => (ev r : ℂ)) *ᵥ (Uᴴ *ᵥ (fun j => U j k))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hMul]
    have hUk : Uᴴ *ᵥ (fun j => U j k) = fun r => if r = k then 1 else 0 := by
      ext r
      have h := congrFun (congrFun hUl r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] using h
    rw [hUk]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro r _ hrk; simp [hrk]
    · simp
  obtain ⟨c₁, c₂, α, β, hcNe, hProd⟩ :=
    two_qubit_exists_nonzero_product_in_span u v
  let w : Path → ℂ := fun i => c₁ * u i + c₂ * v i
  have hNonneg : 0 ≤ (star w ⬝ᵥ (Classification.partialTranspose M *ᵥ w)).re := by
    have hEqW : w = fun r : Path => α r.1 * β r.2 := hProd
    rw [hEqW]
    exact two_qubit_partialTranspose_product_quadForm_nonneg M hM α β
  have hMw : Classification.partialTranspose M *ᵥ w =
      fun i => (c₁ * (ev p : ℂ)) * u i + (c₂ * (ev q : ℂ)) * v i := by
    have hWvec : w = c₁ • u + c₂ • v := by ext i; simp [w]
    rw [hWvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hEigVec p, hEigVec q]
    ext i
    simp [u, v, mul_assoc]
  have hQuadVal :
      (star w ⬝ᵥ (Classification.partialTranspose M *ᵥ w)).re =
        Complex.normSq c₁ * ev p + Complex.normSq c₂ * ev q := by
    have hVal : star w ⬝ᵥ (Classification.partialTranspose M *ᵥ w) =
        (Complex.normSq c₁ : ℂ) * (ev p : ℂ) + (Complex.normSq c₂ : ℂ) * (ev q : ℂ) := by
      rw [hMw]
      have hNorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj z
      have hExpand :
          star w ⬝ᵥ (fun i => (c₁ * (ev p : ℂ)) * u i + (c₂ * (ev q : ℂ)) * v i) =
            (star c₁ * c₁ * (ev p : ℂ)) * (∑ i : Path, star (u i) * u i) +
            (star c₁ * c₂ * (ev q : ℂ)) * (∑ i : Path, star (u i) * v i) +
            (star c₂ * c₁ * (ev p : ℂ)) * (∑ i : Path, star (v i) * u i) +
            (star c₂ * c₂ * (ev q : ℂ)) * (∑ i : Path, star (v i) * v i) := by
        simp only [dotProduct, Pi.star_apply, w, star_add, star_mul', Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hExpand, huNorm, hvNorm, huvOrth, hvuOrth, hNorm c₁, hNorm c₂]
      ring
    rw [hVal]
    norm_cast
  rw [hQuadVal] at hNonneg
  have hStrictNeg : Complex.normSq c₁ * ev p + Complex.normSq c₂ * ev q < 0 := by
    rcases hcNe with h1 | h2
    · have h1p : Complex.normSq c₁ * ev p < 0 :=
        mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h1) hp
      have h2le : Complex.normSq c₂ * ev q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg c₂) hq.le
      linarith
    · have h2p : Complex.normSq c₂ * ev q < 0 :=
        mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr h2) hq
      have h1le : Complex.normSq c₁ * ev p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg c₁) hp.le
      linarith
  linarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Rank-`≤ 1` Negative-Part Slack Lemma:**
Because a PSD two-qubit matrix `M` has at most one negative eigenvalue in `M^Γ`, any uniform
unit-vector lower bound `-(ε : ℝ) ≤ Re(vᴴ M^Γ v)` (`0 ≤ ε`) yields an explicit PSD slack
`E` with `M^Γ + E ⪰ 0` and `Re(Tr(E)) ≤ ε`. -/
theorem two_qubit_partialTranspose_neg_part_le_of_quadForm_bound (M : Matter) (hM : M.PosSemidef)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hBound : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      -ε ≤ (star v ⬝ᵥ (Classification.partialTranspose M *ᵥ v)).re) :
    ∃ E : Matter, E.PosSemidef ∧ (Classification.partialTranspose M + E).PosSemidef ∧
      E.trace.re ≤ ε := by
  have hPt : (Classification.partialTranspose M).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hM.isHermitian.eq (a1, b2)) (a2, b1)
    simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h
  let U : Matter := hPt.eigenvectorUnitary
  let ev : Path → ℝ := hPt.eigenvalues
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hPt.eigenvectorUnitary
  have hSpec : Classification.partialTranspose M = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hPt.spectral_theorem
  have hDiagPos (d : Path → ℝ) (hd : ∀ k, 0 ≤ d k) :
      (U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ).PosSemidef := by
    have hD : (Matrix.diagonal (fun k => (d k : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast hd k
    simpa only [Matrix.conjTranspose_conjTranspose] using hD.mul_mul_conjTranspose_same U
  by_cases hAllNN : ∀ p : Path, 0 ≤ ev p
  · refine ⟨0, Matrix.PosSemidef.zero, ?_, by simpa using hε⟩
    rw [add_zero, hSpec]
    exact hDiagPos ev hAllNN
  · push_neg at hAllNN
    obtain ⟨p₀, hp₀⟩ := hAllNN
    have hUnique : ∀ q : Path, q ≠ p₀ → 0 ≤ ev q := by
      intro q hqp
      by_contra hlt
      push_neg at hlt
      exact hqp (two_qubit_partialTranspose_at_most_one_neg_eigenvalue M hM hPt q p₀ hlt hp₀)
    let dE : Path → ℝ := fun k => if k = p₀ then -ev p₀ else 0
    let E : Matter := U * Matrix.diagonal (fun k => (dE k : ℂ)) * Uᴴ
    have hE_pos : E.PosSemidef :=
      hDiagPos dE fun k => by
        dsimp only [dE]
        split_ifs
        · linarith
        · exact le_rfl
    have hME_pos : (Classification.partialTranspose M + E).PosSemidef := by
      have hEq : Classification.partialTranspose M + E =
          U * Matrix.diagonal (fun k => ((ev k + dE k : ℝ) : ℂ)) * Uᴴ := by
        rw [hSpec]
        dsimp only [E]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hEq]
      exact hDiagPos (fun k => ev k + dE k) fun k => by
        dsimp only [dE]
        split_ifs with hk
        · subst hk; linarith
        · rw [add_zero]; exact hUnique k hk
    -- Compute `E.trace.re = -ev p₀ = -(star v₀ ⬝ᵥ (M^Γ *ᵥ v₀)).re ≤ ε`:
    let v₀ : Path → ℂ := fun i => U i p₀
    have hv₀Unit : ∑ i : Path, star (v₀ i) * v₀ i = 1 := by
      have h := congrFun (congrFun hUl p₀) p₀
      simpa [v₀, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hv₀Quad : (star v₀ ⬝ᵥ (Classification.partialTranspose M *ᵥ v₀)).re = ev p₀ := by
      have hEig : Classification.partialTranspose M *ᵥ v₀ = (ev p₀ : ℂ) • v₀ := by
        ext i
        rw [hSpec]
        have hMul : (U * Matrix.diagonal (fun r => (ev r : ℂ)) * Uᴴ) *ᵥ v₀ =
            U *ᵥ (Matrix.diagonal (fun r => (ev r : ℂ)) *ᵥ (Uᴴ *ᵥ v₀)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [hMul]
        have hUk : Uᴴ *ᵥ v₀ = fun r => if r = p₀ then 1 else 0 := by
          ext r
          have h := congrFun (congrFun hUl r) p₀
          simpa [v₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] using h
        rw [hUk]
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single p₀]
        · simp; ring
        · intro r _ hrp; simp [hrp]
        · simp
      rw [hEig, dotProduct_smul, smul_eq_mul]
      have hDot : star v₀ ⬝ᵥ v₀ = 1 := by simpa [dotProduct] using hv₀Unit
      rw [hDot, mul_one]
      exact Complex.ofReal_re (ev p₀)
    have hTrE : E.trace.re = -ev p₀ := by
      have hTrC : E.trace = ((-ev p₀ : ℝ) : ℂ) := by
        calc
          E.trace = (Uᴴ * U * Matrix.diagonal (fun k => (dE k : ℂ))).trace := by
            dsimp only [E]
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => (dE k : ℂ))).trace := by rw [hUl, Matrix.one_mul]
          _ = ∑ k : Path, (dE k : ℂ) := by simp [Matrix.trace, Matrix.diag_apply]
          _ = ((-ev p₀ : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single p₀]
            · simp [dE]
            · intro k _ hkp; simp [dE, hkp]
            · simp
      rw [hTrC]
      exact Complex.ofReal_re (-ev p₀)
    have hLow := hBound v₀ hv₀Unit
    rw [hv₀Quad] at hLow
    refine ⟨E, hE_pos, hME_pos, ?_⟩
    rw [hTrE]
    linarith

/-! ## Section 3: Sign-Sector-Decoupled Shifted Mediator Pencil `M_{ω, v}` & Non-Strict Return -/

/-- The shifted mediator margin pencil at the native `11/1000` slack:
`M_{ω, v} = (11/1000) • 1 + mediatorMatrix ctx H v`
`= diag_i (11/1000 + vᴴ C_i^Γ v) + (vᴴ Y^Γ v) • H`. -/
def shiftedMarginPencil (ctx : QuantumContext B) (H : BusMat B) (v : Path → ℂ) : BusMat B :=
  (11 / 1000 : ℂ) • (1 : BusMat B) + mediatorMatrix ctx H v

/-- Restriction of `shiftedMarginPencil ctx H v` to the comparison sign sector `{i | f i = s}`. -/
def shiftedMarginPencilSector (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    CMatrix {i : Label B // f i = s} {i : Label B // f i = s} :=
  (shiftedMarginPencil ctx H v).submatrix Subtype.val Subtype.val

/-- `shiftedMarginPencil ctx H v` is Hermitian whenever `H` is Hermitian. -/
theorem shiftedMarginPencil_isHermitian (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (v : Path → ℂ) :
    (shiftedMarginPencil ctx H v).IsHermitian := by
  have h1 : ((11 / 1000 : ℂ) • (1 : BusMat B)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hStar : star (11 / 1000 : ℂ) = (11 / 1000 : ℂ) := by norm_num
    rw [hStar]
  rw [shiftedMarginPencil]
  exact h1.add (mediatorMatrix_isHermitian ctx H hH v)

/-- **Reconciliation with Codex's Anchor-Edge Formula (`Y = Φ(E_{yx}) / H_{xy}`):**
For any anchor edge `(x, y)` with `x ≠ y` and `H x y ≠ 0`,
`terminalPT ctx (((H * H).trace)⁻¹ • H) = (H x y)⁻¹ • terminalPT ctx (Matrix.single y x 1)`. -/
theorem terminalPT_H_norm_eq_anchor_edge (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) (hHxy : H x y ≠ 0) :
    terminalPT ctx (((H * H).trace)⁻¹ • H) =
      (H x y)⁻¹ • terminalPT ctx (Matrix.single y x 1) := by
  have hDecomp := ctx_strict_terminalPT_decomp ctx H hH hd hn hk (Matrix.single y x 1)
  have hDiag0 : ∀ i : Label B, (Matrix.single y x (1 : ℂ) : BusMat B) i i = 0 := by
    intro i
    simp only [Matrix.single_apply]
    have hNot : ¬ (y = i ∧ x = i) := fun ⟨h1, h2⟩ => hxy (h2.trans h1.symm)
    simp [hNot]
  have hSum0 :
      (∑ i : Label B, (Matrix.single y x (1 : ℂ) : BusMat B) i i •
        terminalPT ctx (Matrix.single i i 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hDiag0 i, zero_smul]
  have hTr : (H * Matrix.single y x (1 : ℂ)).trace = H x y := by
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  rw [hSum0, zero_add, hTr] at hDecomp
  rw [hDecomp, smul_smul, inv_mul_cancel₀ hHxy, one_smul]

/-- **Sign-Sector Block-Diagonal Decoupling of the Shifted Margin Pencil:**
Whenever `H i j = 0` across sign sectors (`f i ≠ f j`), `shiftedMarginPencil ctx H v` is PSD
if and only if BOTH sign-sector restrictions (`s = 1` and `s = -1`) are PSD. -/
theorem shiftedMarginPencil_posSemidef_iff_signSectors (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hDecouple : ∀ i j : Label B, f i ≠ f j → H i j = 0)
    (v : Path → ℂ) :
    (shiftedMarginPencil ctx H v).PosSemidef ↔
      (shiftedMarginPencilSector ctx H f 1 v).PosSemidef ∧
      (shiftedMarginPencilSector ctx H f (-1) v).PosSemidef := by
  let M := shiftedMarginPencil ctx H v
  have hMH : M.IsHermitian := shiftedMarginPencil_isHermitian ctx H hH v
  have hBlockZero (i j : Label B) (hne : f i ≠ f j) : M i j = 0 := by
    have hij : i ≠ j := fun h => hne (congrArg f h)
    have hHij : H i j = 0 := hDecouple i j hne
    simp [M, shiftedMarginPencil, mediatorMatrix, Matrix.one_apply_ne hij,
      Matrix.diagonal_apply_ne _ hij, hHij]
  constructor
  · intro hPos
    exact ⟨hPos.submatrix Subtype.val, hPos.submatrix Subtype.val⟩
  · rintro ⟨hP1, hPm1⟩
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hMH, fun x => ?_⟩
    let x1 : {i : Label B // f i = 1} → ℂ := fun i => x i.1
    let xm1 : {i : Label B // f i = -1} → ℂ := fun i => x i.1
    have hSplit :
        star x ⬝ᵥ (M *ᵥ x) =
          star x1 ⬝ᵥ (shiftedMarginPencilSector ctx H f 1 v *ᵥ x1) +
          star xm1 ⬝ᵥ (shiftedMarginPencilSector ctx H f (-1) v *ᵥ xm1) := by
      have hSub (s : ℂ) (g : Label B → ℂ) :
          (∑ i : {k : Label B // f k = s}, g i.1) =
            ∑ i ∈ Finset.univ.filter (fun k : Label B => f k = s), g i := by
        exact (Finset.sum_subtype (Finset.univ.filter (fun k : Label B => f k = s))
          (fun _ => by simp) g).symm
      have hExpand (s : ℂ) :
          star (fun i : {i : Label B // f i = s} => x i.1) ⬝ᵥ
            (shiftedMarginPencilSector ctx H f s v *ᵥ (fun i : {i : Label B // f i = s} => x i.1)) =
          ∑ i ∈ Finset.univ.filter (fun k : Label B => f k = s),
            ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = s),
              star (x i) * M i j * x j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, shiftedMarginPencilSector,
          Matrix.submatrix_apply, Finset.mul_sum]
        have hInner (i : Label B) :
            (∑ j : {k : Label B // f k = s}, star (x i) * (M i j.1 * x j.1)) =
              ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = s), star (x i) * M i j * x j := by
          rw [hSub s (fun j => star (x i) * (M i j * x j))]
          refine Finset.sum_congr rfl fun j _ => by ring
        calc
          (∑ i : {k : Label B // f k = s}, ∑ j : {k : Label B // f k = s},
              star (x i.1) * (M i.1 j.1 * x j.1))
              = ∑ i : {k : Label B // f k = s},
                  ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = s),
                    star (x i.1) * M i.1 j * x j :=
                Finset.sum_congr rfl fun i _ => hInner i.1
          _ = ∑ i ∈ Finset.univ.filter (fun k : Label B => f k = s),
                ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = s),
                  star (x i) * M i j * x j :=
                hSub s (fun i => ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = s),
                  star (x i) * M i j * x j)
      rw [hExpand 1, hExpand (-1)]
      have hOuter :
          star x ⬝ᵥ (M *ᵥ x) =
            ∑ i : Label B, ∑ j : Label B, star (x i) * M i j * x j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hOuter]
      have hDisj :
          Disjoint (Finset.univ.filter (fun k : Label B => f k = 1))
            (Finset.univ.filter (fun k : Label B => f k = -1)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 hm1
        rw [h1] at hm1
        norm_num at hm1
      have hUnion :
          Finset.univ.filter (fun k : Label B => f k = 1) ∪
            Finset.univ.filter (fun k : Label B => f k = -1) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hf k
      have hSplitSum (g : Label B → ℂ) :
          (∑ k : Label B, g k) =
            (∑ k ∈ Finset.univ.filter (fun k : Label B => f k = 1), g k) +
            (∑ k ∈ Finset.univ.filter (fun k : Label B => f k = -1), g k) := by
        rw [← Finset.sum_union hDisj, hUnion]
      rw [hSplitSum (fun i => ∑ j : Label B, star (x i) * M i j * x j)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hfi : f i = 1 := (Finset.mem_filter.mp hi).2
        rw [hSplitSum (fun j => star (x i) * M i j * x j)]
        have hZero :
            ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = -1),
              star (x i) * M i j * x j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hfj : f j = -1 := (Finset.mem_filter.mp hj).2
            have hne : f i ≠ f j := by rw [hfi, hfj]; norm_num
            rw [hBlockZero i j hne, mul_zero, zero_mul]
        rw [hZero, add_zero]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hfi : f i = -1 := (Finset.mem_filter.mp hi).2
        rw [hSplitSum (fun j => star (x i) * M i j * x j)]
        have hZero :
            ∑ j ∈ Finset.univ.filter (fun k : Label B => f k = 1),
              star (x i) * M i j * x j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hfj : f j = 1 := (Finset.mem_filter.mp hj).2
            have hne : f i ≠ f j := by rw [hfi, hfj]; norm_num
            rw [hBlockZero i j hne, mul_zero, zero_mul]
        rw [hZero, zero_add]
    rw [hSplit]
    exact add_nonneg
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP1).2 x1)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPm1).2 xm1)

/-- **Exact Shifted Quadratic-Form / Pencil Pairing for Arbitrary Mediator Densities `ρ`:**
For every density `ρ : Density (Label B)` and every vector `v : Path → ℂ`,
`11/1000 + vᴴ (terminalMatter ctx ρ)^Γ v = Tr(shiftedMarginPencil ctx H v * ρ)`. -/
theorem ctx_shifted_quadForm_eq_trace_pencil (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B)) (v : Path → ℂ) :
    (11 / 1000 : ℂ) + star v ⬝ᵥ (terminalPT ctx ρ.matrix *ᵥ v) =
      (shiftedMarginPencil ctx H v * ρ.matrix).trace := by
  let hρh := ρ.positive.isHermitian
  let V : BusMat B := hρh.eigenvectorUnitary
  let lam : Label B → ℝ := hρh.eigenvalues
  let e (k : Label B) : Label B → ℂ := fun i => V i k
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
  have hLinPT :
      terminalPT ctx ρ.matrix =
        ∑ k : Label B, (lam k : ℂ) • terminalPT ctx (Matrix.vecMulVec (e k) (star (e k))) := by
    have hMat :
        terminalMatter ctx ρ.matrix =
          ∑ k : Label B, (lam k : ℂ) • terminalMatter ctx (Matrix.vecMulVec (e k) (star (e k))) := by
      rw [hρDecomp]
      ext p q
      simp only [terminalMatter, partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hKron :
          ctx.ω.matrix ⊗ₖ (∑ k : Label B, (lam k : ℂ) • Matrix.vecMulVec (e k) (star (e k))) =
            ∑ k : Label B, (lam k : ℂ) • (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec (e k) (star (e k))) := by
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
    rw [terminalPT, hMat, Classification.partialTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rfl
  have hTermQuad :
      star v ⬝ᵥ (terminalPT ctx ρ.matrix *ᵥ v) = (mediatorMatrix ctx H v * ρ.matrix).trace := by
    rw [hLinPT, Matrix.sum_mulVec, dotProduct_sum]
    have hL :
        (∑ k : Label B, star v ⬝ᵥ (((lam k : ℂ) • terminalPT ctx (Matrix.vecMulVec (e k) (star (e k)))) *ᵥ v)) =
          ∑ k : Label B, (lam k : ℂ) * (star (e k) ⬝ᵥ (mediatorMatrix ctx H v *ᵥ e k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ctx_strict_quadForm_terminalPT_rankOne ctx H hH hd hn hk (e k) v]
    rw [hL]
    conv_rhs => rw [hρDecomp]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [shiftedMarginPencil, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one, hTermQuad]

/-- **Non-Strict Sign-Sector Shifted Mediator Pencil Return (`M_{ω, v} ⪰ 0 → ¬ GIE+`):**
If for every unit vector `v : Path → ℂ`, both the `+1` and `-1` sign-sector blocks of
`shiftedMarginPencil ctx H v` are non-strictly PSD (`PosSemidef`), then for EVERY native
mediator density `ρ : Density (Label B)`, `GIE+` is excluded directly via
`HeadlineShadowGDecision.not_gie_of_posSemidef_add_margin` (no unclosed dual sum,
no compactness approximation, valid even at boundary equality `min_eig = 0`). -/
theorem quantum_not_gie_of_shiftedMarginPencil_signSectors_posSemidef
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hPencil : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      (shiftedMarginPencilSector ctx H f 1 v).PosSemidef ∧
      (shiftedMarginPencilSector ctx H f (-1) v).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hDecouple : ∀ i j : Label B, f i ≠ f j → H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare
  have hRoutPos : (terminalMatter ctx ρ.matrix).PosSemidef := by
    have h1 := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.positive
    rwa [hOut] at h1
  have hQuadBound : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      -(11 / 1000 : ℝ) ≤
        (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re := by
    intro v hvUnit
    have hMPos : (shiftedMarginPencil ctx H v).PosSemidef :=
      (shiftedMarginPencil_posSemidef_iff_signSectors ctx H hH f hf hDecouple v).mpr (hPencil v hvUnit)
    have hTrNonneg : 0 ≤ (shiftedMarginPencil ctx H v * ρ.matrix).trace.re := by
      have hρNonneg : (0 : BusMat B) ≤ ρ.matrix := Matrix.nonneg_iff_posSemidef.mpr ρ.positive
      have hSq : CFC.sqrt ρ.matrix * CFC.sqrt ρ.matrix = ρ.matrix :=
        CFC.sqrt_mul_sqrt_self ρ.matrix hρNonneg
      have hSqrtPos : (CFC.sqrt ρ.matrix).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)
      have hConj : (CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix).PosSemidef := by
        have hEq : CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix =
            CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * (CFC.sqrt ρ.matrix)ᴴ := by
          rw [hSqrtPos.isHermitian.eq]
        rw [hEq]
        exact hMPos.mul_mul_conjTranspose_same (CFC.sqrt ρ.matrix)
      have hTrEq : (shiftedMarginPencil ctx H v * ρ.matrix).trace =
          (CFC.sqrt ρ.matrix * shiftedMarginPencil ctx H v * CFC.sqrt ρ.matrix).trace := by
        conv_lhs => rw [← hSq, ← Matrix.mul_assoc]
        rw [Matrix.trace_mul_cycle]
      rw [hTrEq]
      exact (Complex.nonneg_iff.mp hConj.trace_nonneg).1
    have hPair := congrArg Complex.re (ctx_shifted_quadForm_eq_trace_pencil ctx H hH hd hn hk ρ v)
    rw [Complex.add_re] at hPair
    have hRe11 : ((11 / 1000 : ℂ)).re = (11 / 1000 : ℝ) := by norm_num
    rw [hRe11] at hPair
    change (11 / 1000 : ℝ) +
      (star v ⬝ᵥ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) *ᵥ v)).re =
      (shiftedMarginPencil ctx H v * ρ.matrix).trace.re at hPair
    linarith
  obtain ⟨E, hEPos, hAEPos, hTrE⟩ :=
    two_qubit_partialTranspose_neg_part_le_of_quadForm_bound
      (terminalMatter ctx ρ.matrix) hRoutPos (11 / 1000 : ℝ) (by norm_num) hQuadBound
  apply not_gie_of_posSemidef_add_margin m E hEPos
  · rwa [hOut]
  · exact hTrE

/-! ## Section 4: Unified Sign-Sector Margin-Pencil / Commutant Master Return -/

/-- **Unified Master Return for `ROUTE-B2-R2-IGGI-SIGN-SECTOR-MARGIN-PENCIL`:**
Replaces Module #90's unclosed dual-sum exit with the direct **non-strict** sign-sector
shifted mediator pencil exit (`shiftedMarginPencilSector ... 1 v ⪰ 0 ∧ ... (-1) v ⪰ 0`),
while retaining Module #85's zero/relative-clock-commutant exit and proving sign-sector
decoupling `H i j = 0` (`f i ≠ f j`) unconditionally inside the theorem. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_sign_sector_pencil_or_commutant
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hExit : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      ((∀ σ ∈ comparisonPPTCone ctx f Ktilde, σ = 0) ∨
       (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
         (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ = σ * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∨
       (∀ σ ∈ comparisonPPTCone ctx f Ktilde,
         ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ = σ * ((1 : QMat) ⊗ₖ relativeClockB ctx))) ∨
      (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        (shiftedMarginPencilSector ctx H f 1 v).PosSemidef ∧
        (shiftedMarginPencilSector ctx H f (-1) v).PosSemidef)) :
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
  have hDecouple : ∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKth hKtsq hKtcomm hCmp'
  rcases hExit f Ktilde hf hKth hKtsq hKtcomm hCmp' hDecouple with hCommExit | hPencilExit
  · exact (ctx_false_of_comparisonPPTCone_commutant_or_zero ctx f Ktilde hKtcomm hCmp' hCommExit).elim
  · exact quantum_not_gie_of_shiftedMarginPencil_signSectors_posSemidef
      m ctx H hH hd hn hk f hf Ktilde hKth hKtsq hKtcomm hCmp' ρ hOut hPencilExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
