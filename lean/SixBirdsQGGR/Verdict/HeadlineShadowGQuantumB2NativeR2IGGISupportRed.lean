import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

/-! # PSD Trace-Zero Support Confinement, `{T, D, T², TD}` Operator Rows, and Support-Reduced
Margin/PPT Return (`ROUTE-B2-R2-IGGI-T2-TD-SUPPORT-REDUCTION-MARGIN`)

Mechanizes the uniform arbitrary-finite-bus (`{B : Type}`) mathematical leverage layer for
`V2.V.ROWS.Q.2.IGGI_A` directly on top of Module #100
(`HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil.lean`):

1. **Universal PSD Trace-Zero Support Confinement (`posSemidef_mul_eq_zero_of_trace_mul_eq_zero`,
   `kerProj`, `kerProj_mul_omega_mul_kerProj`, `hermOperatorKernelSpan`,
   `ctx_omega_mul_eq_zero_of_psd_mem_hermOperatorKernelSpan`):**
   For any PSD matrices `ω, R` with `(ω * R).trace = 0`, we prove `ω * R = 0 ∧ R * ω = 0` via
   `CFC.sqrt` and Frobenius norm positivity, yielding exact orthogonal confinement
   `kerProj R * ω * kerProj R = ω` onto `ker R`.
2. **Staged `{T, D, T², TD}` Kernel-Row Membership & Exact Two-Stage Identities:**
   Anchored at any cross-order edge `(x, y)` inside one sign sector (`f x = f y`, using Module #100's
   `ctx_strict_H_zero_across_sign_sectors`), proves that:
   - Opposite-sign matrix units `matUnit r s` (`f r ≠ f s`), missing same-sign matrix units, and the
     balanced edge probe `balancedEdgeProbe H x y i j = H x y • matUnit i j - H j i • matUnit y x`
     all lie in `InQuantumShadowKernel ctx.ω.matrix ctx.T`.
   - Individual-label population rows `popRow W X r` and matter rows `matterRow W X M` for every
     `W ∈ ctx.G` (in particular `T, D, T², T * D, D * T, Tᴴ * D`) lie in `operatorKernelSpan ctx`,
     with real/imaginary Hermitian parts in `hermOperatorKernelSpan ctx`.
   - Exact intermediate-label expansion `popRow_T_sq_matUnit` for `T²` and exact two-clock-block
     identities `popRow_T_mul_D_matUnit` and `popRow_T_mul_D_balanced` for `T * D`.
3. **Support-Reduced Exits into Module #100 & Direct Unshifted PPT Return:**
   - **Exit S1:** Zero surviving support (`∀ σ ∈ supportReducedPPTCone ctx f Ktilde R, σ = 0`,
     including `R.PosDef`) → `False`.
   - **Exit S2:** Support-reduced relative-clock commutant (including single-eigenspace `kerProj R`
     under `relativeClockA ⊗ 1` or `1 ⊗ relativeClockB`) → `False` via Module #85.
   - **Exit S3:** Support-confined pure-ray preservation (`R = 1 ⊗ (1 - |β⟩⟨β|)` or Bob/Alice mirror
     confining `ctx.ω.matrix` to a pure ray preserved at each output label `r` by `ctx.T`) →
     **exact unshifted PPT** `(Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef`
     for EVERY mediator density `ρ`, directly discharging `¬ GIE+` with zero slack (`E = 0`)!
   - **Exit S4:** Support-reduced non-strict sign-sector shifted margin pencil → `¬ GIE+` via Module #100.
4. **Unified Master Consumer (`quantum_strict_b2_r2_iggi_cross_not_gie_of_support_reduction`):**
   Dispatches Exits S1–S4 uniformly across arbitrary finite nonempty `B`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISupportRed

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Universal PSD Trace-Zero Support Confinement Law -/

private lemma conjTranspose_mul_self_trace_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) :
    (Aᴴ * A).trace = 0 ↔ A = 0 := by
  constructor
  · intro hTr
    have hRe : ((Aᴴ * A).trace).re = 0 := by rw [hTr, Complex.zero_re]
    have hSum : ((Aᴴ * A).trace).re = ∑ j : ι, ∑ i : ι, Complex.normSq (A i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hMul : star (A i j) * A i j = (Complex.normSq (A i j) : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj (A i j)
      rw [hMul, Complex.ofReal_re]
    rw [hSum] at hRe
    ext i j
    have hInner : (∑ k : ι, Complex.normSq (A k j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _).mp hRe j (Finset.mem_univ j)
    have hEntry : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
        hInner i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hEntry
  · intro hA
    rw [hA, Matrix.mul_zero, Matrix.trace_zero]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal PSD Trace-Zero Support Confinement Law:**
If `ω` and `R` are positive semidefinite matrices with `(ω * R).trace = 0`, then
`ω * R = 0` and `R * ω = 0` (so `support(ω) ⊆ ker R`). -/
theorem posSemidef_mul_eq_zero_of_trace_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω R : CMatrix ι ι) (hω : ω.PosSemidef) (hR : R.PosSemidef)
    (hTr : (ω * R).trace = 0) :
    ω * R = 0 ∧ R * ω = 0 := by
  have hωNN : (0 : CMatrix ι ι) ≤ ω := Matrix.nonneg_iff_posSemidef.mpr hω
  have hRNN : (0 : CMatrix ι ι) ≤ R := Matrix.nonneg_iff_posSemidef.mpr hR
  let Sω : CMatrix ι ι := CFC.sqrt ω
  let SR : CMatrix ι ι := CFC.sqrt R
  have hSωSq : Sω * Sω = ω := CFC.sqrt_mul_sqrt_self ω hωNN
  have hSRSq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hRNN
  have hSωH : Sω.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ω)).isHermitian
  have hSRH : SR.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  let A : CMatrix ι ι := Sω * SR
  have hATr : (Aᴴ * A).trace = 0 := by
    calc
      (Aᴴ * A).trace = ((SRᴴ * Sωᴴ) * (Sω * SR)).trace := by
            simp only [A, Matrix.conjTranspose_mul]
      _ = ((SR * Sω) * (Sω * SR)).trace := by rw [hSRH.eq, hSωH.eq]
      _ = ((SR * (Sω * Sω)) * SR).trace := by simp only [Matrix.mul_assoc]
      _ = (SR * ω * SR).trace := by rw [hSωSq]
      _ = (ω * (SR * SR)).trace := by
            rw [Matrix.mul_assoc SR ω SR, Matrix.trace_mul_comm SR, ← Matrix.mul_assoc]
      _ = (ω * R).trace := by rw [hSRSq]
      _ = 0 := hTr
  have hA0 : A = 0 := (conjTranspose_mul_self_trace_eq_zero_iff A).mp hATr
  have hωR : ω * R = 0 := by
    calc
      ω * R = (Sω * Sω) * (SR * SR) := by rw [hSωSq, hSRSq]
      _ = Sω * A * SR := by simp only [A, Matrix.mul_assoc]
      _ = 0 := by rw [hA0, Matrix.mul_zero, Matrix.zero_mul]
  have hRω : R * ω = 0 := by
    have h := congrArg Matrix.conjTranspose hωR
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      hω.isHermitian.eq, hR.isHermitian.eq] using h
  exact ⟨hωR, hRω⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Orthogonal projector onto `ker R` for any Hermitian matrix `R`. -/
def kerProj {ι : Type*} [Fintype ι] [DecidableEq ι] (R : CMatrix ι ι) (hR : R.IsHermitian) :
    CMatrix ι ι :=
  let U : CMatrix ι ι := hR.eigenvectorUnitary
  U * Matrix.diagonal (fun i : ι => if hR.eigenvalues i = 0 then (1 : ℂ) else 0) * Uᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem kerProj_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : CMatrix ι ι) (hR : R.IsHermitian) :
    (kerProj R hR).IsHermitian := by
  let U : CMatrix ι ι := hR.eigenvectorUnitary
  let d : ι → ℂ := fun i => if hR.eigenvalues i = 0 then 1 else 0
  have hd : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : hR.eigenvalues i = 0 <;> simp [d, h0]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [Matrix.IsHermitian, kerProj]
  change (U * Matrix.diagonal d * Uᴴ)ᴴ = U * Matrix.diagonal d * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hd, Matrix.mul_assoc]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem kerProj_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : CMatrix ι ι) (hR : R.IsHermitian) :
    kerProj R hR * kerProj R hR = kerProj R hR := by
  let U : CMatrix ι ι := hR.eigenvectorUnitary
  let d : ι → ℂ := fun i => if hR.eigenvalues i = 0 then 1 else 0
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hd2 : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h0 : hR.eigenvalues i = 0 <;> simp [d, h0]
  change (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal d * Uᴴ
  calc
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
        = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
          rw [hUl, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d) (Matrix.diagonal d)]
    _ = U * Matrix.diagonal d * Uᴴ := by rw [hd2]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Exact Orthogonal Kernel Confinement (`kerProj R * ω * kerProj R = ω`):**
Whenever `R` is Hermitian and `R * ω = 0` and `ω * R = 0` (in particular whenever `R, ω ⪰ 0`
and `(ω * R).trace = 0`), `ω` is strictly supported inside `ker R`:
`kerProj R * ω = ω`, `ω * kerProj R = ω`, and `kerProj R * ω * kerProj R = ω`. -/
theorem kerProj_mul_eq_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω R : CMatrix ι ι) (hR : R.IsHermitian) (hRω : R * ω = 0) (hωR : ω * R = 0) :
    kerProj R hR * ω = ω ∧ ω * kerProj R hR = ω ∧ kerProj R hR * ω * kerProj R hR = ω := by
  let U : CMatrix ι ι := hR.eigenvectorUnitary
  let ev : ι → ℝ := hR.eigenvalues
  let d : ι → ℂ := fun i => if ev i = 0 then 1 else 0
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR.eigenvectorUnitary
  have hSpec : R = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hR.spectral_theorem
  let ω' : CMatrix ι ι := Uᴴ * ω * U
  have hLeft0 : Matrix.diagonal (fun i => (ev i : ℂ)) * ω' = 0 := by
    calc
      Matrix.diagonal (fun i => (ev i : ℂ)) * ω'
          = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * ω * U) := by
            rw [hUl, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) * ω * U := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * (R * ω) * U := by rw [← hSpec]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRω, Matrix.mul_zero, Matrix.zero_mul]
  have hRight0 : ω' * Matrix.diagonal (fun i => (ev i : ℂ)) = 0 := by
    calc
      ω' * Matrix.diagonal (fun i => (ev i : ℂ))
          = (Uᴴ * ω * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
            rw [hUl, Matrix.mul_one]
      _ = Uᴴ * (ω * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)) * U := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * (ω * R) * U := by rw [← hSpec]
      _ = 0 := by rw [hωR, Matrix.mul_zero, Matrix.zero_mul]
  have hDω' : Matrix.diagonal d * ω' = ω' := by
    ext i j
    simp only [Matrix.diagonal_mul]
    by_cases h0 : ev i = 0
    · simp [d, h0]
    · have hij := congrFun (congrFun hLeft0 i) j
      simp only [Matrix.diagonal_mul, Matrix.zero_apply] at hij
      have hEvC : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      have hωij : ω' i j = 0 := (mul_eq_zero.mp hij).resolve_left hEvC
      simp [d, h0, hωij]
  have hω'D : ω' * Matrix.diagonal d = ω' := by
    ext i j
    simp only [Matrix.mul_diagonal]
    by_cases h0 : ev j = 0
    · simp [d, h0]
    · have hij := congrFun (congrFun hRight0 i) j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hij
      have hEvC : (ev j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      have hωij : ω' i j = 0 := (mul_eq_zero.mp hij).resolve_right hEvC
      simp [d, h0, hωij]
  have hL : kerProj R hR * ω = ω := by
    change (U * Matrix.diagonal d * Uᴴ) * ω = ω
    calc
      (U * Matrix.diagonal d * Uᴴ) * ω
          = U * (Matrix.diagonal d * (Uᴴ * ω * (U * Uᴴ))) := by
            rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * ω') * Uᴴ := by simp only [ω', Matrix.mul_assoc]
      _ = U * ω' * Uᴴ := by rw [hDω']
      _ = (U * Uᴴ) * ω * (U * Uᴴ) := by simp only [ω', Matrix.mul_assoc]
      _ = ω := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
  have hR_eq : ω * kerProj R hR = ω := by
    change ω * (U * Matrix.diagonal d * Uᴴ) = ω
    calc
      ω * (U * Matrix.diagonal d * Uᴴ)
          = ((U * Uᴴ) * ω * U) * Matrix.diagonal d * Uᴴ := by
            rw [hUr, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * (ω' * Matrix.diagonal d) * Uᴴ := by simp only [ω', Matrix.mul_assoc]
      _ = U * ω' * Uᴴ := by rw [hω'D]
      _ = (U * Uᴴ) * ω * (U * Uᴴ) := by simp only [ω', Matrix.mul_assoc]
      _ = ω := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hL, hR_eq, by rw [hL, hR_eq]⟩

/-- Real Hermitian annihilator submodule generated by the real and imaginary Hermitian parts
of `operatorKernelSpan ctx`. -/
def hermOperatorKernelSpan (ctx : QuantumContext B) : Submodule ℝ Matter :=
  Submodule.span ℝ { R : Matter | ∃ A ∈ operatorKernelSpan ctx,
    R = ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ) ∨
    R = ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (A - Aᴴ)) }

theorem hermOperatorKernelSpan_isHermitian (ctx : QuantumContext B) {R : Matter}
    (hR : R ∈ hermOperatorKernelSpan ctx) :
    R.IsHermitian := by
  refine Submodule.span_induction (p := fun R _ => R.IsHermitian) ?_ ?_ ?_ ?_ hR
  · rintro _ ⟨A, _, rfl | rfl⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian]
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sub,
        Complex.conj_conj]
      ring
  · exact Matrix.isHermitian_zero
  · intro x y _ _ hx hy
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hx.eq, hy.eq]
  · intro r x _ hx
    rw [Matrix.IsHermitian]
    change ((r : ℂ) • x)ᴴ = (r : ℂ) • x
    rw [Matrix.conjTranspose_smul, hx.eq, Complex.star_def, Complex.conj_ofReal]

/-- Every `R ∈ hermOperatorKernelSpan ctx` pairs to zero with `ctx.ω.matrix`. -/
theorem ctx_hermOperatorKernelSpan_trace_zero (ctx : QuantumContext B) {R : Matter}
    (hR : R ∈ hermOperatorKernelSpan ctx) :
    (ctx.ω.matrix * R).trace = 0 := by
  refine Submodule.span_induction (p := fun R _ => (ctx.ω.matrix * R).trace = 0) ?_ ?_ ?_ ?_ hR
  · rintro _ ⟨A, hA, rfl | rfl⟩
    · have h0 := ctx_operatorKernelSpan_trace_zero ctx hA
      have h0H : (ctx.ω.matrix * Aᴴ).trace = 0 := by
        have hS := congrArg star h0
        rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          ctx.ω.positive.isHermitian.eq, Matrix.trace_mul_comm] at hS
        exact hS
      simp [Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, h0, h0H]
    · have h0 := ctx_operatorKernelSpan_trace_zero ctx hA
      have h0H : (ctx.ω.matrix * Aᴴ).trace = 0 := by
        have hS := congrArg star h0
        rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          ctx.ω.positive.isHermitian.eq, Matrix.trace_mul_comm] at hS
        exact hS
      simp [Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, h0, h0H]
  · simp
  · intro x y _ _ hx hy
    simp [Matrix.mul_add, Matrix.trace_add, hx, hy]
  · intro r x _ hx
    simp [Matrix.trace_smul, hx]

/-- Any Hermitian matrix already in `operatorKernelSpan ctx` lies in `hermOperatorKernelSpan ctx`. -/
theorem mem_hermOperatorKernelSpan_of_isHermitian (ctx : QuantumContext B) {R : Matter}
    (hMem : R ∈ operatorKernelSpan ctx) (hH : R.IsHermitian) :
    R ∈ hermOperatorKernelSpan ctx := by
  have hEq : R = ((1 / 2 : ℝ) : ℂ) • (R + Rᴴ) := by
    rw [hH.eq]
    ext p q
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  rw [hEq]
  exact Submodule.subset_span ⟨R, hMem, Or.inl rfl⟩

/-- **Preparation PSD Support Confinement:**
For every PSD `R ∈ hermOperatorKernelSpan ctx`, `ctx.ω.matrix * R = 0`, `R * ctx.ω.matrix = 0`,
and `kerProj R hR.isHermitian * ctx.ω.matrix * kerProj R hR.isHermitian = ctx.ω.matrix`. -/
theorem ctx_omega_confined_to_ker_of_psd_mem (ctx : QuantumContext B) {R : Matter}
    (hMem : R ∈ hermOperatorKernelSpan ctx) (hR : R.PosSemidef) :
    ctx.ω.matrix * R = 0 ∧ R * ctx.ω.matrix = 0 ∧
    kerProj R hR.isHermitian * ctx.ω.matrix * kerProj R hR.isHermitian = ctx.ω.matrix := by
  have hTr := ctx_hermOperatorKernelSpan_trace_zero ctx hMem
  have hMul := posSemidef_mul_eq_zero_of_trace_mul_eq_zero ctx.ω.matrix R ctx.ω.positive hR hTr
  have hProj := kerProj_mul_eq_of_mul_eq_zero ctx.ω.matrix R hR.isHermitian hMul.2 hMul.1
  exact ⟨hMul.1, hMul.2, hProj.2.2⟩

/-- **Immediate Zero-Support Contradiction from Strictly Positive Definite Annihilator:**
If `hermOperatorKernelSpan ctx` contains ANY `PosDef` matrix `R`, then `False`. -/
theorem ctx_false_of_posDef_mem_hermOperatorKernelSpan (ctx : QuantumContext B) {R : Matter}
    (hMem : R ∈ hermOperatorKernelSpan ctx) (hPos : R.PosDef) :
    False := by
  have hMul := (ctx_omega_confined_to_ker_of_psd_mem ctx hMem hPos.posSemidef).1
  have hDet : R.det ≠ 0 := by
    have hPosDet : 0 < R.det.re := by
      have hSpec : R = (hPos.isHermitian.eigenvectorUnitary : Matter) *
          Matrix.diagonal (fun i => (hPos.isHermitian.eigenvalues i : ℂ)) *
          (hPos.isHermitian.eigenvectorUnitary : Matter)ᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hPos.isHermitian.spectral_theorem
      have hUr : (hPos.isHermitian.eigenvectorUnitary : Matter) *
          (hPos.isHermitian.eigenvectorUnitary : Matter)ᴴ = 1 :=
        Unitary.coe_mul_star_self hPos.isHermitian.eigenvectorUnitary
      have hUdet : (hPos.isHermitian.eigenvectorUnitary : Matter).det *
          ((hPos.isHermitian.eigenvectorUnitary : Matter)ᴴ).det = 1 := by
        rw [← Matrix.det_mul, hUr, Matrix.det_one]
      have hDetEq : R.det = ∏ i : Path, (hPos.isHermitian.eigenvalues i : ℂ) := by
        conv_lhs => rw [hSpec]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        calc
          (hPos.isHermitian.eigenvectorUnitary : Matter).det *
              (∏ i : Path, (hPos.isHermitian.eigenvalues i : ℂ)) *
              ((hPos.isHermitian.eigenvectorUnitary : Matter)ᴴ).det
              = ((hPos.isHermitian.eigenvectorUnitary : Matter).det *
                  ((hPos.isHermitian.eigenvectorUnitary : Matter)ᴴ).det) *
                  (∏ i : Path, (hPos.isHermitian.eigenvalues i : ℂ)) := by ring
          _ = ∏ i : Path, (hPos.isHermitian.eigenvalues i : ℂ) := by rw [hUdet, one_mul]
      rw [hDetEq]
      have hProd : (∏ i : Path, (hPos.isHermitian.eigenvalues i : ℂ)) =
          ((∏ i : Path, hPos.isHermitian.eigenvalues i : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hProd, Complex.ofReal_re]
      exact Finset.prod_pos fun i _ => hPos.eigenvalues_pos i
    intro h0
    rw [h0, Complex.zero_re] at hPosDet
    exact lt_irrefl 0 hPosDet
  have hInv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hDet)
  have hω0 : ctx.ω.matrix = 0 := by
    calc
      ctx.ω.matrix = ctx.ω.matrix * (R * R⁻¹) := by rw [hInv, Matrix.mul_one]
      _ = (ctx.ω.matrix * R) * R⁻¹ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hMul, Matrix.zero_mul]
  have hTr := ctx.ω.trace_one
  rw [hω0, Matrix.trace_zero] at hTr
  exact zero_ne_one hTr

/-! ## Section 2: `{T, D, T², TD}` Kernel Probes, Operator Rows & Exact Stage Identities -/

/-- Staged group words `T²`, `T * D`, `D * T`, `Tᴴ * D` all belong to `ctx.G`. -/
theorem ctx_T_sq_mem_G (ctx : QuantumContext B) : ctx.T * ctx.T ∈ ctx.G :=
  ctx.hG_mul ctx.T ctx.hT_mem ctx.T ctx.hT_mem

theorem ctx_T_mul_D_mem_G (ctx : QuantumContext B) :
    ctx.T * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
  ctx.hG_mul ctx.T ctx.hT_mem _ ctx.hD_mem

theorem ctx_D_mul_T_mem_G (ctx : QuantumContext B) :
    sharedTemporalOp (B := B) ctx.LA ctx.LB * ctx.T ∈ ctx.G :=
  ctx.hG_mul _ ctx.hD_mem ctx.T ctx.hT_mem

theorem ctx_T_adj_mul_D_mem_G (ctx : QuantumContext B) :
    ctx.Tᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
  ctx.hG_mul ctx.Tᴴ (ctx.hG_adj ctx.T ctx.hT_mem) _ ctx.hD_mem

/-- Balanced same-sign edge kernel probe anchored at `(x, y)`:
`balancedEdgeProbe H x y i j = H x y • E_{i, j} - H j i • E_{y, x}`. -/
def balancedEdgeProbe (H : BusMat B) (x y i j : Label B) : BusMat B :=
  H x y • matUnit i j - H j i • matUnit y x

omit [Nonempty B] in
private lemma trace_mul_matUnit' (A : BusMat B) (r s : Label B) :
    (A * matUnit r s).trace = A s r := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr; simp [hkr]
    · simp
  · intro l _ hls
    refine Finset.sum_eq_zero fun k _ => by simp [hls]
  · simp

/-- Opposite-sign matrix units `E_{r, s}` (`f r ≠ f s`) ALWAYS lie in the strict shadow kernel
(directly via Module #100's `ctx_strict_H_zero_across_sign_sectors`). -/
theorem ctx_opp_sign_matUnit_in_kernel (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r s : Label B) (hneq : f r ≠ f s) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
  have hrs : r ≠ s := fun h => hneq (congrArg f h)
  have hHsr : H s r = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare s r
      (Ne.symm hneq)
  refine (hk _).mpr ⟨fun i => ?_, ?_⟩
  · simp [matUnit, show ¬ (i = r ∧ i = s) from fun e => hrs (e.1.symm.trans e.2)]
  · rw [trace_mul_matUnit', hHsr]

/-- Balanced edge probes `H x y • E_{i, j} - H j i • E_{y, x}` (`x ≠ y`, `i ≠ j`) ALWAYS lie
in the strict shadow kernel! (For `(i, j) = (x, y)` this yields `H x y E_{x,y} - H y x E_{y,x}`.) -/
theorem ctx_balancedEdgeProbe_in_kernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i j : Label B) (hxy : x ≠ y) (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (balancedEdgeProbe H x y i j) := by
  refine (hk _).mpr ⟨fun k => ?_, ?_⟩
  · simp only [balancedEdgeProbe, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
    have h1 : ¬ (k = i ∧ k = j) := fun e => hij (e.1.symm.trans e.2)
    have h2 : ¬ (k = y ∧ k = x) := fun e => hxy (e.2.symm.trans e.1)
    simp [h1, h2]
  · simp only [balancedEdgeProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, trace_mul_matUnit']
    ring

/-- Exact individual-label population operator row:
`popRow W X r = ∑_{i, j} X_{i, j} • (W_{r, j}ᴴ * W_{r, i})`. -/
def popRow (W : Gate B) (X : BusMat B) (r : Label B) : Matter :=
  ∑ i : Label B, ∑ j : Label B, X i j • ((matterBlock W r j)ᴴ * matterBlock W r i)

/-- Exact matter-channel operator row:
`matterRow W X M = ∑_{r, i, j} X_{i, j} • (W_{r, j}ᴴ * M * W_{r, i})`. -/
def matterRow (W : Gate B) (X : BusMat B) (M : Matter) : Matter :=
  ∑ r : Label B, ∑ i : Label B, ∑ j : Label B,
    X i j • ((matterBlock W r j)ᴴ * M * matterBlock W r i)

omit [Nonempty B] in
private lemma matterBlock_conj_diag_obs (W : Gate B) (M : Matter) (g : Label B → ℂ) (s r : Label B) :
    matterBlock (Wᴴ * ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal g)) * W) s r =
      (∑ k : Label B, (matterBlock W k s)ᴴ * M * matterBlock W k r) +
      (∑ k : Label B, g k • ((matterBlock W k s)ᴴ * matterBlock W k r)) := by
  ext p q
  simp only [matterBlock, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.conjTranspose_apply]
  have hExpand :
      (∑ x : Whole (Label B),
          (∑ y : Whole (Label B),
            star (W y (p, s)) *
              ((M ⊗ₖ (1 : BusMat B)) y x + ((1 : Matter) ⊗ₖ Matrix.diagonal g) y x)) *
            W x (q, r)) =
      (∑ k : Label B, ∑ u : Path, (∑ v : Path, star (W (v, k) (p, s)) * M v u) * W (u, k) (q, r)) +
      (∑ k : Label B, g k * ∑ u : Path, star (W (u, k) (p, s)) * W (u, k) (q, r)) := by
    rw [Fintype.sum_prod_type]
    have hInner (u : Path) (k : Label B) :
        (∑ y : Whole (Label B),
          star (W y (p, s)) *
            ((M ⊗ₖ (1 : BusMat B)) y (u, k) + ((1 : Matter) ⊗ₖ Matrix.diagonal g) y (u, k))) =
        (∑ v : Path, star (W (v, k) (p, s)) * M v u) + g k * star (W (u, k) (p, s)) := by
      rw [Fintype.sum_prod_type]
      have hK (v : Path) :
          (∑ l : Label B,
            star (W (v, l) (p, s)) *
              ((M ⊗ₖ (1 : BusMat B)) (v, l) (u, k) +
               ((1 : Matter) ⊗ₖ Matrix.diagonal g) (v, l) (u, k))) =
          star (W (v, k) (p, s)) * M v u +
            (if v = u then g k * star (W (v, k) (p, s)) else 0) := by
        rw [Finset.sum_eq_single k]
        · by_cases hvu : v = u
          · subst hvu; simp [Matrix.kroneckerMap_apply]; ring
          · simp [Matrix.kroneckerMap_apply, hvu]
        · intro l _ hlk
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hlk]
        · simp
      simp_rw [hK, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu]
      · simp
    simp_rw [hInner, add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
  exact hExpand

omit [Nonempty B] in
/-- `popRow W X r` equals the exact `operatorEffect` for the individual-label projector `E_{r, r}`. -/
theorem popRow_eq_operatorEffect (W : Gate B) (X : BusMat B) (r : Label B) :
    popRow W X r =
      operatorEffect W X ((0 ⊗ₖ (1 : BusMat B)) +
        ((1 : Matter) ⊗ₖ Matrix.diagonal (fun k => if k = r then (1 : ℂ) else 0))) := by
  simp only [operatorEffect, matterBlock_conj_diag_obs, Matrix.mul_zero, Matrix.zero_mul,
    Finset.sum_const_zero, zero_add, popRow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr; simp [hkr]
  · simp

omit [Nonempty B] in
/-- `matterRow W X M` equals the exact `operatorEffect` for `M ⊗ 1`. -/
theorem matterRow_eq_operatorEffect (W : Gate B) (X : BusMat B) (M : Matter) :
    matterRow W X M =
      operatorEffect W X ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal (fun _ => 0))) := by
  simp only [operatorEffect, matterBlock_conj_diag_obs, zero_smul, Finset.sum_const_zero, add_zero,
    matterRow, Finset.smul_sum]
  calc
    ∑ r : Label B, ∑ i : Label B, ∑ j : Label B,
        X i j • ((matterBlock W r j)ᴴ * M * matterBlock W r i)
        = ∑ i : Label B, ∑ r : Label B, ∑ j : Label B,
            X i j • ((matterBlock W r j)ᴴ * M * matterBlock W r i) := Finset.sum_comm
    _ = ∑ i : Label B, ∑ j : Label B, ∑ r : Label B,
            X i j • ((matterBlock W r j)ᴴ * M * matterBlock W r i) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Individual-label population rows `popRow W X r` for ANY `W ∈ ctx.G` and `X ∈ kernel`
lie in `operatorKernelSpan ctx` (and their Hermitian real/imag parts lie in `hermOperatorKernelSpan ctx`). -/
theorem popRow_mem_operatorKernelSpan (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (r : Label B) :
    popRow W X r ∈ operatorKernelSpan ctx := by
  rw [popRow_eq_operatorEffect]
  exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, 0, fun k => if k = r then 1 else 0), rfl⟩

/-- Matter rows `matterRow W X M` for ANY `W ∈ ctx.G` and `X ∈ kernel`
lie in `operatorKernelSpan ctx`. -/
theorem matterRow_mem_operatorKernelSpan (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (M : Matter) :
    matterRow W X M ∈ operatorKernelSpan ctx := by
  rw [matterRow_eq_operatorEffect]
  exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨X, hX⟩, M, fun _ => 0), rfl⟩

omit [DecidableEq B] [Nonempty B] in
/-- Exact block multiplication identity retaining all intermediate mediator labels `m : Label B`. -/
theorem matterBlock_mul (W₁ W₂ : Gate B) (r i : Label B) :
    matterBlock (W₁ * W₂) r i = ∑ m : Label B, matterBlock W₁ r m * matterBlock W₂ m i := by
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [Nonempty B] in
/-- Exact `T²` individual-label population row on a matrix unit `E_{i, j}` retaining all
intermediate mediator labels `m₁, m₂ : Label B`. -/
theorem popRow_T_sq_matUnit (T : Gate B) (i j r : Label B) :
    popRow (T * T) (matUnit i j) r =
      (∑ m₁ : Label B, matterBlock T r m₁ * matterBlock T m₁ j)ᴴ *
      (∑ m₂ : Label B, matterBlock T r m₂ * matterBlock T m₂ i) := by
  rw [popRow, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [matUnit, matterBlock_mul]
    · intro k _ hkj; simp [matUnit, hkj]
    · simp
  · intro l _ hli
    exact Finset.sum_eq_zero fun k _ => by simp [matUnit, hli]
  · simp

omit [Nonempty B] in
/-- Exact `T * D` block identity: right multiplication by `sharedTemporalOp LA LB` applies the
input-label clock block `LA i.1 ⊗ LB i.1`. -/
theorem matterBlock_mul_sharedTemporalOp (T : Gate B) (LA LB : Qubit → QMat) (r i : Label B) :
    matterBlock (T * sharedTemporalOp (B := B) LA LB) r i =
      matterBlock T r i * (LA i.1 ⊗ₖ LB i.1) := by
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have hInner (u : Path) :
      (∑ l : Label B,
        T (p, r) (u, l) * sharedTemporalOp (B := B) LA LB (u, l) (q, i)) =
      T (p, r) (u, i) * (LA i.1 ⊗ₖ LB i.1) u q := by
    rw [Finset.sum_eq_single i]
    · simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i.1]
      · simp
      · intro c _ hci; simp [Ne.symm hci]
      · simp
    · intro l _ hli
      have h0 : sharedTemporalOp (B := B) LA LB (u, l) (q, i) = 0 := by
        simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
          Matrix.diagonal_apply]
        exact Finset.sum_eq_zero fun c _ => by simp [hli]
      rw [h0, mul_zero]
    · simp
  simp_rw [hInner]

omit [Nonempty B] in
/-- Exact `T * D` individual-label population row on `E_{i, j}`, retaining BOTH input clock blocks
`LA i.1 ⊗ LB i.1` and `LA j.1 ⊗ LB j.1`! -/
theorem popRow_T_mul_D_matUnit (T : Gate B) (LA LB : Qubit → QMat) (i j r : Label B) :
    popRow (T * sharedTemporalOp (B := B) LA LB) (matUnit i j) r =
      (LA j.1 ⊗ₖ LB j.1)ᴴ * ((matterBlock T r j)ᴴ * matterBlock T r i) * (LA i.1 ⊗ₖ LB i.1) := by
  rw [popRow, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [matUnit, matterBlock_mul_sharedTemporalOp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · intro k _ hkj; simp [matUnit, hkj]
    · simp
  · intro l _ hli
    exact Finset.sum_eq_zero fun k _ => by simp [matUnit, hli]
  · simp

omit [Nonempty B] in
/-- Exact `T * D` individual-label population row on the balanced cross-order edge probe
`H x y • E_{x, y} - H y x • E_{y, x}`, exposing the two distinct clock blocks `(x.1, y.1)`! -/
theorem popRow_T_mul_D_balanced (T : Gate B) (LA LB : Qubit → QMat)
    (H : BusMat B) (x y r : Label B) :
    popRow (T * sharedTemporalOp (B := B) LA LB) (balancedEdgeProbe H x y x y) r =
      H x y • ((LA y.1 ⊗ₖ LB y.1)ᴴ * ((matterBlock T r y)ᴴ * matterBlock T r x) *
          (LA x.1 ⊗ₖ LB x.1)) -
      H y x • ((LA x.1 ⊗ₖ LB x.1)ᴴ * ((matterBlock T r x)ᴴ * matterBlock T r y) *
          (LA y.1 ⊗ₖ LB y.1)) := by
  have hLin : ∀ (W : Gate B) (c₁ c₂ : ℂ) (X₁ X₂ : BusMat B),
      popRow W (c₁ • X₁ - c₂ • X₂) r = c₁ • popRow W X₁ r - c₂ • popRow W X₂ r := by
    intro W c₁ c₂ X₁ X₂
    simp only [popRow, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [balancedEdgeProbe, hLin, popRow_T_mul_D_matUnit, popRow_T_mul_D_matUnit]

/-! ## Section 3: Support-Reduced Cone, Commutant Exits & Pure-Ray Unshifted PPT Exit -/

/-- The support-reduced comparison-PPT cone cut down by a PSD annihilator `R`:
`{σ ∈ comparisonPPTCone ctx f Ktilde | σ * R = 0 ∧ R * σ = 0}`. -/
def supportReducedPPTCone (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde R : Matter) :
    Set Matter :=
  { σ | σ ∈ comparisonPPTCone ctx f Ktilde ∧ σ * R = 0 ∧ R * σ = 0 }

/-- Every PSD `R ∈ hermOperatorKernelSpan ctx` confines `ctx.ω.matrix` into
`supportReducedPPTCone ctx f Ktilde R`. -/
theorem ctx_omega_mem_supportReducedPPTCone (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {R : Matter} (hMem : R ∈ hermOperatorKernelSpan ctx) (hR : R.PosSemidef) :
    ctx.ω.matrix ∈ supportReducedPPTCone ctx f Ktilde R := by
  have hC := ctx_omega_confined_to_ker_of_psd_mem ctx hMem hR
  exact ⟨ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare, hC.1, hC.2.1⟩

/-- **Support-Reduced Zero / Relative-Clock Commutant Exit (Exits S1 & S2):**
If ANY PSD `R ∈ hermOperatorKernelSpan ctx` reduces `supportReducedPPTCone ctx f Ktilde R` to
either `{0}` or the commutant of `relativeClockA ctx ⊗ 1` or `1 ⊗ relativeClockB ctx`, then `False`. -/
theorem ctx_false_of_supportReducedPPTCone_commutant_or_zero (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (R : Matter) (hMem : R ∈ hermOperatorKernelSpan ctx) (hR : R.PosSemidef)
    (hCone :
      (∀ σ ∈ supportReducedPPTCone ctx f Ktilde R, σ = 0) ∨
      (∀ σ ∈ supportReducedPPTCone ctx f Ktilde R,
        (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ = σ * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∨
      (∀ σ ∈ supportReducedPPTCone ctx f Ktilde R,
        ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ = σ * ((1 : QMat) ⊗ₖ relativeClockB ctx))) :
    False := by
  have hωMem := ctx_omega_mem_supportReducedPPTCone ctx f Ktilde hComm hCompare hMem hR
  rcases hCone with hZero | hA | hB
  · have h0 := hZero ctx.ω.matrix hωMem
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
      (hA ctx.ω.matrix hωMem)
  · have hN_ns : ∀ c : ℂ, relativeClockB ctx ≠ c • (1 : QMat) := fun c hc =>
      ctx.hTO_not_prop.2 c (by
        calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
                rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
          _ = ctx.LB 1 * relativeClockB ctx := by simp only [relativeClockB, Matrix.mul_assoc]
          _ = c • ctx.LB 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one])
    exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx) hN_ns rfl
      (hB ctx.ω.matrix hωMem)

private lemma unitary_commutes_of_projector_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q σ : CMatrix ι ι) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hQh : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hσQ : Q * σ * Q = σ) (c : ℂ) (hEig : U * Q = c • Q) :
    U * σ = σ * U := by
  by_cases hQ0 : Q = 0
  · have hσ0 : σ = 0 := by rw [← hσQ, hQ0, Matrix.zero_mul, Matrix.zero_mul]
    rw [hσ0, Matrix.mul_zero, Matrix.zero_mul]
  · have hNorm : (star c * c) • Q = Q := by
      calc
        (star c * c) • Q = (star c • Qᴴ) * (c • Q) := by
              rw [hQh.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2]
        _ = (U * Q)ᴴ * (U * Q) := by rw [hEig, Matrix.conjTranspose_smul]
        _ = Qᴴ * (Uᴴ * U) * Q := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Q := by rw [hUl, Matrix.mul_one, hQh.eq, hQ2]
    have hc1 : star c * c = 1 := by
      have hSub : (star c * c - 1) • Q = 0 := by
        rw [sub_smul, one_smul, hNorm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hQ0)
    have hQU : Q * U = c • Q := by
      let D : CMatrix ι ι := Q * U - c • Q
      have hDTr : (D * Dᴴ).trace = 0 := by
        have hEq : D * Dᴴ = 0 := by
          have hQUH : Q * Uᴴ = star c • Q := by
            have h := congrArg Matrix.conjTranspose hEig
            simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hQh.eq] using h
          calc
            D * Dᴴ = (Q * U - c • Q) * (Uᴴ * Q - star c • Q) := by
                  simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
                    Matrix.conjTranspose_smul, hQh.eq]
            _ = Q * (U * Uᴴ) * Q - star c • ((Q * U) * Q) - c • (Q * (Uᴴ * Q)) +
                  (c * star c) • (Q * Q) := by
                  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                    smul_sub, smul_smul, Matrix.mul_assoc]
                  rw [mul_comm (star c) c]
                  abel
            _ = Q - star c • (Q * (U * Q)) - c • ((Q * Uᴴ) * Q) + (star c * c) • Q := by
                  rw [hUr, Matrix.mul_one, hQ2, mul_comm c (star c)]
                  simp only [Matrix.mul_assoc]
            _ = Q - (star c * c) • Q - (c * star c) • Q + (star c * c) • Q := by
                  rw [hEig, hQUH, Matrix.mul_smul, Matrix.smul_mul, hQ2, smul_smul, smul_smul]
            _ = 0 := by rw [mul_comm c (star c), hc1, one_smul]; abel
        rw [hEq, Matrix.trace_zero]
      have hDH0 : Dᴴ = 0 := (conjTranspose_mul_self_trace_eq_zero_iff Dᴴ).mp (by
        simpa only [Matrix.conjTranspose_conjTranspose] using hDTr)
      have hD0 : D = 0 := by
        have h := congrArg Matrix.conjTranspose hDH0
        simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h
      exact sub_eq_zero.mp hD0
    calc
      U * σ = U * (Q * σ * Q) := by rw [hσQ]
      _ = (U * Q) * σ * Q := by simp only [Matrix.mul_assoc]
      _ = c • (Q * σ * Q) := by rw [hEig, Matrix.smul_mul, Matrix.smul_mul]
      _ = Q * σ * (c • Q) := by rw [Matrix.mul_smul]
      _ = Q * σ * (Q * U) := by rw [hQU]
      _ = (Q * σ * Q) * U := by simp only [Matrix.mul_assoc]
      _ = σ * U := by rw [hσQ]

/-- **Single-Eigenspace Support Kill:**
If `kerProj R` lies inside a single eigenspace of `relativeClockA ctx ⊗ 1` or
`1 ⊗ relativeClockB ctx` for ANY PSD `R ∈ hermOperatorKernelSpan ctx`, then `False`. -/
theorem ctx_false_of_kerProj_in_relClock_eigenspace (ctx : QuantumContext B)
    (R : Matter) (hMem : R ∈ hermOperatorKernelSpan ctx) (hR : R.PosSemidef)
    (hEig :
      (∃ c : ℂ, (relativeClockA ctx ⊗ₖ (1 : QMat)) * kerProj R hR.isHermitian =
          c • kerProj R hR.isHermitian) ∨
      (∃ c : ℂ, ((1 : QMat) ⊗ₖ relativeClockB ctx) * kerProj R hR.isHermitian =
          c • kerProj R hR.isHermitian)) :
    False := by
  have hQωQ := (ctx_omega_confined_to_ker_of_psd_mem ctx hMem hR).2.2
  have hQh := kerProj_isHermitian R hR.isHermitian
  have hQ2 := kerProj_idempotent R hR.isHermitian
  rcases hEig with ⟨c, hEA⟩ | ⟨c, hEB⟩
  · have hUAl : (relativeClockA ctx ⊗ₖ (1 : QMat))ᴴ * (relativeClockA ctx ⊗ₖ (1 : QMat)) = 1 := by
      have hNl : (relativeClockA ctx)ᴴ * relativeClockA ctx = 1 := by
        calc (relativeClockA ctx)ᴴ * relativeClockA ctx
            = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
              simp only [relativeClockA, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hNl, Matrix.mul_one, Matrix.one_kronecker_one]
    have hUAr : (relativeClockA ctx ⊗ₖ (1 : QMat)) * (relativeClockA ctx ⊗ₖ (1 : QMat))ᴴ = 1 := by
      have hNr : relativeClockA ctx * (relativeClockA ctx)ᴴ = 1 := by
        calc relativeClockA ctx * (relativeClockA ctx)ᴴ
            = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
              simp only [relativeClockA, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hNr, Matrix.mul_one, Matrix.one_kronecker_one]
    have hCommA := unitary_commutes_of_projector_eigenspace
      (relativeClockA ctx ⊗ₖ (1 : QMat)) (kerProj R hR.isHermitian) ctx.ω.matrix
      hUAl hUAr hQh hQ2 hQωQ c hEA
    have hN_ns : ∀ μ : ℂ, relativeClockA ctx ≠ μ • (1 : QMat) := fun μ hμ =>
      ctx.hTO_not_prop.1 μ (by
        calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
                rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
          _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
          _ = μ • ctx.LA 1 := by rw [hμ, Matrix.mul_smul, Matrix.mul_one])
    exact ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx) hN_ns rfl hCommA
  · have hUBl : ((1 : QMat) ⊗ₖ relativeClockB ctx)ᴴ * ((1 : QMat) ⊗ₖ relativeClockB ctx) = 1 := by
      have hNl : (relativeClockB ctx)ᴴ * relativeClockB ctx = 1 := by
        calc (relativeClockB ctx)ᴴ * relativeClockB ctx
            = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
              simp only [relativeClockB, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one, (ctx.hLB_unit 0).1]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hNl, Matrix.mul_one, Matrix.one_kronecker_one]
    have hUBr : ((1 : QMat) ⊗ₖ relativeClockB ctx) * ((1 : QMat) ⊗ₖ relativeClockB ctx)ᴴ = 1 := by
      have hNr : relativeClockB ctx * (relativeClockB ctx)ᴴ = 1 := by
        calc relativeClockB ctx * (relativeClockB ctx)ᴴ
            = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by
              simp only [relativeClockB, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hNr, Matrix.mul_one, Matrix.one_kronecker_one]
    have hCommB := unitary_commutes_of_projector_eigenspace
      ((1 : QMat) ⊗ₖ relativeClockB ctx) (kerProj R hR.isHermitian) ctx.ω.matrix
      hUBl hUBr hQh hQ2 hQωQ c hEB
    have hN_ns : ∀ μ : ℂ, relativeClockB ctx ≠ μ • (1 : QMat) := fun μ hμ =>
      ctx.hTO_not_prop.2 μ (by
        calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
                rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
          _ = ctx.LB 1 * relativeClockB ctx := by simp only [relativeClockB, Matrix.mul_assoc]
          _ = μ • ctx.LB 1 := by rw [hμ, Matrix.mul_smul, Matrix.mul_one])
    exact ctx_false_of_relativeClock_commutant_B ctx (relativeClockB ctx) hN_ns rfl hCommB

/-! ### Support-Confined Pure-Ray Preservation → Exact Unshifted PPT Return (Exit S3) -/

private lemma posSemidef_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → CMatrix ι ι) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma vecMulVec_proj_properties (u : Qubit → ℂ) (hu : ∑ i : Qubit, star (u i) * u i = 1) :
    let P : QMat := Matrix.vecMulVec u (star u)
    P.IsHermitian ∧ P * P = P ∧ ((1 : QMat) - P).PosSemidef := by
  intro P
  have hPh : P.IsHermitian := by
    ext i j
    simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP2 : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      ∑ k : Qubit, (u i * star (u k)) * (u k * star (u j))
          = u i * star (u j) * ∑ k : Qubit, star (u k) * u k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = u i * star (u j) := by rw [hu, mul_one]
  have hCompl : ((1 : QMat) - P).PosSemidef := by
    have hIdem : ((1 : QMat) - P)ᴴ * ((1 : QMat) - P) = (1 : QMat) - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP2]
      abel
    rw [← hIdem]
    exact Matrix.posSemidef_conjTranspose_mul_self ((1 : QMat) - P)
  exact ⟨hPh, hP2, hCompl⟩

private lemma kronecker_posSemidef_of_posSemidef_rankOne (A : QMat) (hA : A.PosSemidef)
    (v : Qubit → ℂ) :
    (A ⊗ₖ Matrix.vecMulVec v (star v)).PosSemidef := by
  have hAh := hA.isHermitian
  let U : QMat := hAh.eigenvectorUnitary
  let lam : Qubit → ℝ := hAh.eigenvalues
  have hSpec : A = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hAh.spectral_theorem
  have hADecomp : A = ∑ k : Qubit, (lam k : ℂ) •
      Matrix.vecMulVec (fun a => U a k) (star (fun a => U a k)) := by
    rw [hSpec]
    ext a1 a2
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hKron : A ⊗ₖ Matrix.vecMulVec v (star v) =
      ∑ k : Qubit, (lam k : ℂ) •
        Matrix.vecMulVec (fun p : Path => U p.1 k * v p.2)
          (star (fun p : Path => U p.1 k * v p.2)) := by
    rw [hADecomp]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hKron]
  refine posSemidef_sum Finset.univ _ fun k _ => ?_
  have hLamNN : 0 ≤ lam k := hA.eigenvalues_nonneg k
  have hRank1 : (Matrix.vecMulVec (fun p : Path => U p.1 k * v p.2)
      (star (fun p : Path => U p.1 k * v p.2))).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext p q
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · let w : Path → ℂ := fun p => U p.1 k * v p.2
      have hEq : star x ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ x) =
          (star w ⬝ᵥ x) * star (star w ⬝ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hEq, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
  simpa only [Complex.real_smul] using hRank1.smul hLamNN

private lemma kronecker_rankOne_posSemidef_of_posSemidef (u : Qubit → ℂ)
    (Bmat : QMat) (hB : Bmat.PosSemidef) :
    (Matrix.vecMulVec u (star u) ⊗ₖ Bmat).PosSemidef := by
  have hBh := hB.isHermitian
  let U : QMat := hBh.eigenvectorUnitary
  let lam : Qubit → ℝ := hBh.eigenvalues
  have hSpec : Bmat = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hBh.spectral_theorem
  have hBDecomp : Bmat = ∑ k : Qubit, (lam k : ℂ) •
      Matrix.vecMulVec (fun b => U b k) (star (fun b => U b k)) := by
    rw [hSpec]
    ext b1 b2
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hKron : Matrix.vecMulVec u (star u) ⊗ₖ Bmat =
      ∑ k : Qubit, (lam k : ℂ) •
        Matrix.vecMulVec (fun p : Path => u p.1 * U p.2 k)
          (star (fun p : Path => u p.1 * U p.2 k)) := by
    rw [hBDecomp]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hKron]
  refine posSemidef_sum Finset.univ _ fun k _ => ?_
  have hLamNN : 0 ≤ lam k := hB.eigenvalues_nonneg k
  have hRank1 : (Matrix.vecMulVec (fun p : Path => u p.1 * U p.2 k)
      (star (fun p : Path => u p.1 * U p.2 k))).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext p q
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · let w : Path → ℂ := fun p => u p.1 * U p.2 k
      have hEq : star x ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ x) =
          (star w ⬝ᵥ x) * star (star w ⬝ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hEq, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
  simpa only [Complex.real_smul] using hRank1.smul hLamNN

private lemma terminalMatter_eq_sum_kraus (ctx : QuantumContext B) (ρ : Density (Label B)) :
    let hρh := ρ.positive.isHermitian
    let V : BusMat B := hρh.eigenvectorUnitary
    let lam : Label B → ℝ := hρh.eigenvalues
    terminalMatter ctx ρ.matrix =
      ∑ r : Label B, ∑ k : Label B, (lam k : ℂ) •
        ((∑ i : Label B, V i k • matterBlock ctx.T r i) * ctx.ω.matrix *
          (∑ j : Label B, V j k • matterBlock ctx.T r j)ᴴ) := by
  intro hρh V lam
  have hSpecρ : ρ.matrix = V * Matrix.diagonal (fun k => (lam k : ℂ)) * Vᴴ := by
    simpa only [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρh.spectral_theorem
  have hρEntry (i j : Label B) :
      ρ.matrix i j = ∑ k : Label B, (lam k : ℂ) * V i k * star (V j k) := by
    have h := congrFun (congrFun hSpecρ i) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by ring
  ext p q
  simp only [terminalMatter, partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hLHS :
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) (p, r) (q, r) =
      ∑ k : Label B, (lam k : ℂ) *
        ((∑ i : Label B, V i k • matterBlock ctx.T r i) * ctx.ω.matrix *
          (∑ j : Label B, V j k • matterBlock ctx.T r j)ᴴ) p q := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    have hStep1 :
        (∑ u : Path, ∑ j : Label B,
          (∑ y : Whole (Label B), ctx.T (p, r) y * (ctx.ω.matrix ⊗ₖ ρ.matrix) y (u, j)) *
            star (ctx.T (q, r) (u, j))) =
        ∑ u : Path, ∑ j : Label B, ∑ v : Path, ∑ i : Label B, ∑ k : Label B,
          (lam k : ℂ) * (V i k * ctx.T (p, r) (v, i)) * ctx.ω.matrix v u *
            (star (V j k) * star (ctx.T (q, r) (u, j))) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.kroneckerMap_apply, hρEntry i j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hStep1]
    have hRHS (k : Label B) :
        (lam k : ℂ) *
          (∑ u : Path,
            (∑ v : Path,
              (∑ i : Label B, V i k • matterBlock ctx.T r i) p v * ctx.ω.matrix v u) *
            star ((∑ j : Label B, V j k • matterBlock ctx.T r j) q u)) =
        ∑ u : Path, ∑ j : Label B, ∑ v : Path, ∑ i : Label B,
          (lam k : ℂ) * (V i k * ctx.T (p, r) (v, i)) * ctx.ω.matrix v u *
            (star (V j k) * star (ctx.T (q, r) (u, j))) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matterBlock,
        Matrix.submatrix_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hRHS]
    trans ∑ u : Path, ∑ j : Label B, ∑ v : Path, ∑ k : Label B, ∑ i : Label B,
        (lam k : ℂ) * (V i k * ctx.T (p, r) (v, i)) * ctx.ω.matrix v u *
          (star (V j k) * star (ctx.T (q, r) (u, j)))
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_comm
    trans ∑ u : Path, ∑ j : Label B, ∑ k : Label B, ∑ v : Path, ∑ i : Label B,
        (lam k : ℂ) * (V i k * ctx.T (p, r) (v, i)) * ctx.ω.matrix v u *
          (star (V j k) * star (ctx.T (q, r) (u, j)))
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    trans ∑ u : Path, ∑ k : Label B, ∑ j : Label B, ∑ v : Path, ∑ i : Label B,
        (lam k : ℂ) * (V i k * ctx.T (p, r) (v, i)) * ctx.ω.matrix v u *
          (star (V j k) * star (ctx.T (q, r) (u, j)))
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    exact Finset.sum_comm
  exact hLHS

/-- **Support-Confined Bob-Ray Preservation → Exact Unshifted PPT (Generalizing `T_cz_real` to All `B`):**
If `R = 1 ⊗ (1 - |β⟩⟨β|) ∈ hermOperatorKernelSpan ctx` (for a unit Bob ray `β`) confines
`ctx.ω.matrix` onto `ℂ²_A ⊗ |β⟩_B`, and at each output label `r` every arm `T_{r, i}` maps
`ℂ²_A ⊗ |β⟩_B` into a single output Bob ray `|β_r⟩_B` (`T_{r, i} (1 ⊗ |β⟩⟨β|) = A_{r, i} ⊗ |β_r⟩⟨β|`),
then for EVERY mediator density `ρ : Density (Label B)`, `terminalMatter ctx ρ.matrix` is
**exact unshifted PPT**! -/
theorem terminalMatter_isPPT_of_support_ray_preservation_B (ctx : QuantumContext B)
    (β : Qubit → ℂ) (hβ : ∑ b : Qubit, star (β b) * β b = 1)
    (hRMem : ((1 : QMat) ⊗ₖ ((1 : QMat) - Matrix.vecMulVec β (star β))) ∈
      hermOperatorKernelSpan ctx)
    (β_out : Label B → Qubit → ℂ) (A_arm : Label B → Label B → QMat)
    (hPres : ∀ r i : Label B,
      matterBlock ctx.T r i * ((1 : QMat) ⊗ₖ Matrix.vecMulVec β (star β)) =
        A_arm r i ⊗ₖ Matrix.vecMulVec (β_out r) (star β))
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  let Pβ : QMat := Matrix.vecMulVec β (star β)
  obtain ⟨_, _, hComplPos⟩ := vecMulVec_proj_properties β hβ
  let R : Matter := (1 : QMat) ⊗ₖ ((1 : QMat) - Pβ)
  have hRPos : R.PosSemidef := by
    have hIdem : Rᴴ * R = R := by
      have h1 : ((1 : QMat) - Pβ)ᴴ * ((1 : QMat) - Pβ) = (1 : QMat) - Pβ := by
        obtain ⟨hPh, hP2, _⟩ := vecMulVec_proj_properties β hβ
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hP2]
        abel
      simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1]
    rw [← hIdem]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  have hConf := ctx_omega_confined_to_ker_of_psd_mem ctx hRMem hRPos
  have hProjSum : ((1 : QMat) ⊗ₖ Pβ) + R = (1 : Matter) := by
    simp only [R, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one]
  have hPωP : ((1 : QMat) ⊗ₖ Pβ) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ Pβ) = ctx.ω.matrix := by
    have hL : ((1 : QMat) ⊗ₖ Pβ) * ctx.ω.matrix = ctx.ω.matrix := by
      calc
        ((1 : QMat) ⊗ₖ Pβ) * ctx.ω.matrix
            = ((1 : QMat) ⊗ₖ Pβ) * ctx.ω.matrix + R * ctx.ω.matrix := by rw [hConf.2.1, add_zero]
        _ = (((1 : QMat) ⊗ₖ Pβ) + R) * ctx.ω.matrix := by rw [Matrix.add_mul]
        _ = ctx.ω.matrix := by rw [hProjSum, Matrix.one_mul]
    have hR_eq : ctx.ω.matrix * ((1 : QMat) ⊗ₖ Pβ) = ctx.ω.matrix := by
      calc
        ctx.ω.matrix * ((1 : QMat) ⊗ₖ Pβ)
            = ctx.ω.matrix * ((1 : QMat) ⊗ₖ Pβ) + ctx.ω.matrix * R := by rw [hConf.1, add_zero]
        _ = ctx.ω.matrix * (((1 : QMat) ⊗ₖ Pβ) + R) := by rw [Matrix.mul_add]
        _ = ctx.ω.matrix := by rw [hProjSum, Matrix.mul_one]
    rw [hL, hR_eq]
  -- Extract reduced Alice state `ω_A ⪰ 0` with `ctx.ω.matrix = ω_A ⊗ |β⟩⟨β|`:
  let ωA : QMat := fun a1 a2 =>
    ∑ b1 : Qubit, ∑ b2 : Qubit, star (β b1) * ctx.ω.matrix (a1, b1) (a2, b2) * β b2
  have hωAPos : ωA.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun u => ?_⟩
    · ext a1 a2
      simp only [ωA, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
      have hωH : star (ctx.ω.matrix (a2, b2) (a1, b1)) = ctx.ω.matrix (a1, b1) (a2, b2) := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun ctx.ω.positive.isHermitian.eq (a1, b1)) (a2, b2)
      rw [hωH]; ring
    · let w : Path → ℂ := fun p => u p.1 * β p.2
      have hEq : star u ⬝ᵥ (ωA *ᵥ u) = star w ⬝ᵥ (ctx.ω.matrix *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ωA, w, Fintype.sum_prod_type,
          star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        trans ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (u a1) * (star (β b1) * ctx.ω.matrix (a1, b1) (a2, b2) * β b2) * u a2
        · refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun b2 _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun b2 _ => by ring
      rw [hEq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 w
  have hωFact : ctx.ω.matrix = ωA ⊗ₖ Pβ := by
    rw [← hPωP]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pβ, Matrix.vecMulVec_apply, Pi.star_apply, ωA, Finset.sum_mul]
    rw [Finset.sum_eq_single a2]
    · simp only [↓reduceIte, one_mul]
      trans ∑ b2' : Qubit, ∑ b1' : Qubit,
          (β b1 * star (β b1')) * ctx.ω.matrix (a1, b1') (a2, b2') * (β b2' * star (β b2))
      · refine Finset.sum_congr rfl fun b2' _ => ?_
        rw [Finset.sum_eq_single a1]
        · simp only [↓reduceIte, one_mul]
        · intro a1' _ ha1; refine Finset.sum_eq_zero fun b1' _ => by simp [Ne.symm ha1]
        · simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1' _ => Finset.sum_congr rfl fun b2' _ => by ring
    · intro a2' _ ha2
      refine Finset.sum_eq_zero fun b2' _ => by simp [ha2]
    · simp
  -- Apply Kraus expansion of `terminalMatter ctx ρ.matrix` and take partial transpose:
  rw [terminalMatter_eq_sum_kraus ctx ρ, Classification.partialTranspose_sum]
  refine posSemidef_sum Finset.univ _ fun r _ => ?_
  rw [Classification.partialTranspose_sum]
  refine posSemidef_sum Finset.univ _ fun k _ => ?_
  let hρh := ρ.positive.isHermitian
  let V : BusMat B := hρh.eigenvectorUnitary
  let lam : Label B → ℝ := hρh.eigenvalues
  let Kr : Matter := ∑ i : Label B, V i k • matterBlock ctx.T r i
  let Ar : QMat := ∑ i : Label B, V i k • A_arm r i
  have hKrP : Kr * ((1 : QMat) ⊗ₖ Pβ) = Ar ⊗ₖ Matrix.vecMulVec (β_out r) (star β) := by
    simp only [Kr, Ar, Pβ, Matrix.sum_mul, Matrix.smul_mul, hPres]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hTermEq : Kr * ctx.ω.matrix * Krᴴ =
      (Ar * ωA * Arᴴ) ⊗ₖ Matrix.vecMulVec (β_out r) (star (β_out r)) := by
    have hMid :
        Matrix.vecMulVec (β_out r) (star β) * Pβ * (Matrix.vecMulVec (β_out r) (star β))ᴴ =
          Matrix.vecMulVec (β_out r) (star (β_out r)) := by
      have h1 : Matrix.vecMulVec (β_out r) (star β) * Pβ =
          Matrix.vecMulVec (β_out r) (star β) := by
        ext b1 b2
        simp only [Matrix.mul_apply, Pβ, Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          ∑ b : Qubit, (β_out r b1 * star (β b)) * (β b * star (β b2))
              = β_out r b1 * star (β b2) * ∑ b : Qubit, star (β b) * β b := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = β_out r b1 * star (β b2) := by rw [hβ, mul_one]
      rw [h1]
      ext b1 b2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      calc
        ∑ b : Qubit, (β_out r b1 * star (β b)) * (star (β_out r b2) * β b)
            = β_out r b1 * star (β_out r b2) * ∑ b : Qubit, star (β b) * β b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = β_out r b1 * star (β_out r b2) := by rw [hβ, mul_one]
    calc
      Kr * ctx.ω.matrix * Krᴴ
          = (Kr * ((1 : QMat) ⊗ₖ Pβ)) * ctx.ω.matrix * (Kr * ((1 : QMat) ⊗ₖ Pβ))ᴴ := by
            have hPh : ((1 : QMat) ⊗ₖ Pβ)ᴴ = (1 : QMat) ⊗ₖ Pβ := by
              obtain ⟨hPβh, _, _⟩ := vecMulVec_proj_properties β hβ
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPβh.eq]
            conv_lhs => rw [← hPωP]
            rw [Matrix.conjTranspose_mul, hPh]
            simp only [Matrix.mul_assoc]
      _ = (Ar ⊗ₖ Matrix.vecMulVec (β_out r) (star β)) * (ωA ⊗ₖ Pβ) *
            (Ar ⊗ₖ Matrix.vecMulVec (β_out r) (star β))ᴴ := by rw [hKrP, hωFact]
      _ = (Ar * ωA * Arᴴ) ⊗ₖ
            (Matrix.vecMulVec (β_out r) (star β) * Pβ * (Matrix.vecMulVec (β_out r) (star β))ᴴ) := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul]
      _ = (Ar * ωA * Arᴴ) ⊗ₖ Matrix.vecMulVec (β_out r) (star (β_out r)) := by rw [hMid]
  have hPT : Classification.partialTranspose ((lam k : ℂ) • (Kr * ctx.ω.matrix * Krᴴ)) =
      (lam k : ℂ) • ((Ar * ωA * Arᴴ) ⊗ₖ Matrix.vecMulVec (star (β_out r)) (β_out r)) := by
    rw [hTermEq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]
  change (Classification.partialTranspose ((lam k : ℂ) • (Kr * ctx.ω.matrix * Krᴴ))).PosSemidef
  rw [hPT]
  have hLamNN : 0 ≤ lam k := ρ.positive.eigenvalues_nonneg k
  have hKronPos : ((Ar * ωA * Arᴴ) ⊗ₖ Matrix.vecMulVec (star (β_out r)) (β_out r)).PosSemidef := by
    have hStar : Matrix.vecMulVec (star (β_out r)) (β_out r) =
        Matrix.vecMulVec (star (β_out r)) (star (star (β_out r))) := by
      simp only [star_star]
    rw [hStar]
    exact kronecker_posSemidef_of_posSemidef_rankOne (Ar * ωA * Arᴴ)
      (hωAPos.mul_mul_conjTranspose_same Ar) (star (β_out r))
  simpa only [Complex.real_smul] using hKronPos.smul hLamNN

/-- **Support-Confined Alice-Ray Preservation → Exact Unshifted PPT (Exact Mirror of Bob-Ray Exit):**
If `R = (1 - |α⟩⟨α|) ⊗ 1 ∈ hermOperatorKernelSpan ctx` confines `ctx.ω.matrix` onto `|α⟩_A ⊗ ℂ²_B`,
and at each output label `r` every arm `T_{r, i}` maps `|α⟩_A ⊗ ℂ²_B` into a single output Alice ray
`|α_r⟩_A`, then for EVERY mediator density `ρ`, `terminalMatter ctx ρ.matrix` is exact unshifted PPT! -/
theorem terminalMatter_isPPT_of_support_ray_preservation_A (ctx : QuantumContext B)
    (α : Qubit → ℂ) (hα : ∑ a : Qubit, star (α a) * α a = 1)
    (hRMem : (((1 : QMat) - Matrix.vecMulVec α (star α)) ⊗ₖ (1 : QMat)) ∈
      hermOperatorKernelSpan ctx)
    (α_out : Label B → Qubit → ℂ) (B_arm : Label B → Label B → QMat)
    (hPres : ∀ r i : Label B,
      matterBlock ctx.T r i * (Matrix.vecMulVec α (star α) ⊗ₖ (1 : QMat)) =
        Matrix.vecMulVec (α_out r) (star α) ⊗ₖ B_arm r i)
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  let Pα : QMat := Matrix.vecMulVec α (star α)
  let R : Matter := ((1 : QMat) - Pα) ⊗ₖ (1 : QMat)
  have hRPos : R.PosSemidef := by
    have hIdem : Rᴴ * R = R := by
      have h1 : ((1 : QMat) - Pα)ᴴ * ((1 : QMat) - Pα) = (1 : QMat) - Pα := by
        obtain ⟨hPh, hP2, _⟩ := vecMulVec_proj_properties α hα
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hP2]
        abel
      simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1]
    rw [← hIdem]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  have hConf := ctx_omega_confined_to_ker_of_psd_mem ctx hRMem hRPos
  have hProjSum : (Pα ⊗ₖ (1 : QMat)) + R = (1 : Matter) := by
    simp only [R, ← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  have hPωP : (Pα ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (Pα ⊗ₖ (1 : QMat)) = ctx.ω.matrix := by
    have hL : (Pα ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix := by
      calc
        (Pα ⊗ₖ (1 : QMat)) * ctx.ω.matrix
            = (Pα ⊗ₖ (1 : QMat)) * ctx.ω.matrix + R * ctx.ω.matrix := by rw [hConf.2.1, add_zero]
        _ = ((Pα ⊗ₖ (1 : QMat)) + R) * ctx.ω.matrix := by rw [Matrix.add_mul]
        _ = ctx.ω.matrix := by rw [hProjSum, Matrix.one_mul]
    have hR_eq : ctx.ω.matrix * (Pα ⊗ₖ (1 : QMat)) = ctx.ω.matrix := by
      calc
        ctx.ω.matrix * (Pα ⊗ₖ (1 : QMat))
            = ctx.ω.matrix * (Pα ⊗ₖ (1 : QMat)) + ctx.ω.matrix * R := by rw [hConf.1, add_zero]
        _ = ctx.ω.matrix * ((Pα ⊗ₖ (1 : QMat)) + R) := by rw [Matrix.mul_add]
        _ = ctx.ω.matrix := by rw [hProjSum, Matrix.mul_one]
    rw [hL, hR_eq]
  let ωB : QMat := fun b1 b2 =>
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (α a1) * ctx.ω.matrix (a1, b1) (a2, b2) * α a2
  have hωBPos : ωB.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun u => ?_⟩
    · ext b1 b2
      simp only [ωB, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      have hωH : star (ctx.ω.matrix (a2, b2) (a1, b1)) = ctx.ω.matrix (a1, b1) (a2, b2) := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun ctx.ω.positive.isHermitian.eq (a1, b1)) (a2, b2)
      rw [hωH]; ring
    · let w : Path → ℂ := fun p => α p.1 * u p.2
      have hEq : star u ⬝ᵥ (ωB *ᵥ u) = star w ⬝ᵥ (ctx.ω.matrix *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ωB, w, Fintype.sum_prod_type,
          star_mul', Finset.mul_sum, Finset.sum_mul]
        trans ∑ b1 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
            star (u b1) * (star (α a1) * ctx.ω.matrix (a1, b1) (a2, b2) * α a2) * u b2
        · refine Finset.sum_congr rfl fun b1 _ => ?_
          trans ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
              star (u b1) * (star (α a1) * ctx.ω.matrix (a1, b1) (a2, b2) * α a2) * u b2
          · refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a1 _ =>
              Finset.sum_congr rfl fun a2 _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
      rw [hEq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 w
  have hωFact : ctx.ω.matrix = Pα ⊗ₖ ωB := by
    rw [← hPωP]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pα, Matrix.vecMulVec_apply, Pi.star_apply, ωB, Finset.mul_sum]
    trans ∑ a2' : Qubit, ∑ a1' : Qubit,
        (α a1 * star (α a1')) * ctx.ω.matrix (a1', b1) (a2', b2) * (α a2' * star (α a2))
    · refine Finset.sum_congr rfl fun a2' _ => ?_
      rw [Finset.sum_eq_single b2]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_eq_single b1]
        · simp only [↓reduceIte, mul_one]
        · intro b1' _ hb1; simp [Ne.symm hb1]
        · simp
      · intro b2' _ hb2; simp [hb2]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => by ring
  rw [terminalMatter_eq_sum_kraus ctx ρ, Classification.partialTranspose_sum]
  refine posSemidef_sum Finset.univ _ fun r _ => ?_
  rw [Classification.partialTranspose_sum]
  refine posSemidef_sum Finset.univ _ fun k _ => ?_
  let hρh := ρ.positive.isHermitian
  let V : BusMat B := hρh.eigenvectorUnitary
  let lam : Label B → ℝ := hρh.eigenvalues
  let Kr : Matter := ∑ i : Label B, V i k • matterBlock ctx.T r i
  let Br : QMat := ∑ i : Label B, V i k • B_arm r i
  have hKrP : Kr * (Pα ⊗ₖ (1 : QMat)) = Matrix.vecMulVec (α_out r) (star α) ⊗ₖ Br := by
    simp only [Kr, Br, Pα, Matrix.sum_mul, Matrix.smul_mul, hPres]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hTermEq : Kr * ctx.ω.matrix * Krᴴ =
      Matrix.vecMulVec (α_out r) (star (α_out r)) ⊗ₖ (Br * ωB * Brᴴ) := by
    have hMid :
        Matrix.vecMulVec (α_out r) (star α) * Pα * (Matrix.vecMulVec (α_out r) (star α))ᴴ =
          Matrix.vecMulVec (α_out r) (star (α_out r)) := by
      have h1 : Matrix.vecMulVec (α_out r) (star α) * Pα =
          Matrix.vecMulVec (α_out r) (star α) := by
        ext a1 a2
        simp only [Matrix.mul_apply, Pα, Matrix.vecMulVec_apply, Pi.star_apply]
        calc
          ∑ a : Qubit, (α_out r a1 * star (α a)) * (α a * star (α a2))
              = α_out r a1 * star (α a2) * ∑ a : Qubit, star (α a) * α a := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = α_out r a1 * star (α a2) := by rw [hα, mul_one]
      rw [h1]
      ext a1 a2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      calc
        ∑ a : Qubit, (α_out r a1 * star (α a)) * (star (α_out r a2) * α a)
            = α_out r a1 * star (α_out r a2) * ∑ a : Qubit, star (α a) * α a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = α_out r a1 * star (α_out r a2) := by rw [hα, mul_one]
    calc
      Kr * ctx.ω.matrix * Krᴴ
          = (Kr * (Pα ⊗ₖ (1 : QMat))) * ctx.ω.matrix * (Kr * (Pα ⊗ₖ (1 : QMat)))ᴴ := by
            have hPh : (Pα ⊗ₖ (1 : QMat))ᴴ = Pα ⊗ₖ (1 : QMat) := by
              obtain ⟨hPαh, _, _⟩ := vecMulVec_proj_properties α hα
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPαh.eq]
            conv_lhs => rw [← hPωP]
            rw [Matrix.conjTranspose_mul, hPh]
            simp only [Matrix.mul_assoc]
      _ = (Matrix.vecMulVec (α_out r) (star α) ⊗ₖ Br) * (Pα ⊗ₖ ωB) *
            (Matrix.vecMulVec (α_out r) (star α) ⊗ₖ Br)ᴴ := by rw [hKrP, hωFact]
      _ = (Matrix.vecMulVec (α_out r) (star α) * Pα * (Matrix.vecMulVec (α_out r) (star α))ᴴ) ⊗ₖ
            (Br * ωB * Brᴴ) := by
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul]
      _ = Matrix.vecMulVec (α_out r) (star (α_out r)) ⊗ₖ (Br * ωB * Brᴴ) := by rw [hMid]
  have hPT : Classification.partialTranspose ((lam k : ℂ) • (Kr * ctx.ω.matrix * Krᴴ)) =
      (lam k : ℂ) • (Matrix.vecMulVec (α_out r) (star (α_out r)) ⊗ₖ (Br * ωB * Brᴴ)ᵀ) := by
    rw [hTermEq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  change (Classification.partialTranspose ((lam k : ℂ) • (Kr * ctx.ω.matrix * Krᴴ))).PosSemidef
  rw [hPT]
  have hLamNN : 0 ≤ lam k := ρ.positive.eigenvalues_nonneg k
  have hTransPos : ((Br * ωB * Brᴴ)ᵀ).PosSemidef := by
    have hPos := hωBPos.mul_mul_conjTranspose_same Br
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext i j
      have h := congrFun (congrFun hPos.isHermitian.eq j) i
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    · have hEq : star x ⬝ᵥ ((Br * ωB * Brᴴ)ᵀ *ᵥ x) =
          star (star x) ⬝ᵥ ((Br * ωB * Brᴴ) *ᵥ star x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hEq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 (star x)
  have hKronPos := kronecker_rankOne_posSemidef_of_posSemidef (α_out r) (Br * ωB * Brᴴ)ᵀ hTransPos
  simpa only [Complex.real_smul] using hKronPos.smul hLamNN

/-! ## Section 4: Unified Support-Reduction Master Return into Module #100 -/

/-- **Unified Support-Reduction Master Return for `V2.V.ROWS.Q.2.IGGI_A`:**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` uniformly
across arbitrary finite nonempty buses `Fin rest` from ANY PSD annihilator
`R ∈ hermOperatorKernelSpan ctx` (e.g. from `{T, D, T², TD}`) meeting ANY of Exits S1–S4:
1. **Exit S1 (Zero Support):** `R.PosDef` OR `∀ σ ∈ supportReducedPPTCone ctx f Ktilde R, σ = 0`.
2. **Exit S2 (Support-Reduced Commutant):** `kerProj R` lies in a single eigenspace of
   `relativeClockA ⊗ 1` or `1 ⊗ relativeClockB`, OR every `σ ∈ supportReducedPPTCone` commutes
   with `relativeClockA ⊗ 1` or `1 ⊗ relativeClockB`.
3. **Exit S3 (Support-Confined Pure-Ray PPT Preservation):** `R = 1 ⊗ (1 - |β⟩⟨β|)` (or Alice
   mirror `(1 - |α⟩⟨α|) ⊗ 1`) with output-ray preservation at each `r` → exact unshifted PPT
   for EVERY mediator density `ρ`!
4. **Exit S4 (Support-Reduced Non-Strict Sign-Sector Shifted Pencil):** Both sign-sector blocks
   of `shiftedMarginPencil ctx H v` are PSD for every unit `v : Path → ℂ`. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_support_reduction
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
    (hSupportExit : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      (∃ R : Matter, R ∈ hermOperatorKernelSpan ctx ∧ R.PosSemidef ∧
        ((∀ σ ∈ supportReducedPPTCone ctx f Ktilde R, σ = 0) ∨
         (∀ σ ∈ supportReducedPPTCone ctx f Ktilde R,
           (relativeClockA ctx ⊗ₖ (1 : QMat)) * σ = σ * (relativeClockA ctx ⊗ₖ (1 : QMat))) ∨
         (∀ σ ∈ supportReducedPPTCone ctx f Ktilde R,
           ((1 : QMat) ⊗ₖ relativeClockB ctx) * σ = σ * ((1 : QMat) ⊗ₖ relativeClockB ctx)))) ∨
      (∃ (β : Qubit → ℂ) (β_out : Label (Fin rest) → Qubit → ℂ)
          (A_arm : Label (Fin rest) → Label (Fin rest) → QMat),
        (∑ b : Qubit, star (β b) * β b = 1) ∧
        ((1 : QMat) ⊗ₖ ((1 : QMat) - Matrix.vecMulVec β (star β))) ∈ hermOperatorKernelSpan ctx ∧
        (∀ r i : Label (Fin rest),
          matterBlock ctx.T r i * ((1 : QMat) ⊗ₖ Matrix.vecMulVec β (star β)) =
            A_arm r i ⊗ₖ Matrix.vecMulVec (β_out r) (star β))) ∨
      (∃ (α : Qubit → ℂ) (α_out : Label (Fin rest) → Qubit → ℂ)
          (B_arm : Label (Fin rest) → Label (Fin rest) → QMat),
        (∑ a : Qubit, star (α a) * α a = 1) ∧
        (((1 : QMat) - Matrix.vecMulVec α (star α)) ⊗ₖ (1 : QMat)) ∈ hermOperatorKernelSpan ctx ∧
        (∀ r i : Label (Fin rest),
          matterBlock ctx.T r i * (Matrix.vecMulVec α (star α) ⊗ₖ (1 : QMat)) =
            Matrix.vecMulVec (α_out r) (star α) ⊗ₖ B_arm r i)) ∨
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
  rcases hSupportExit f Ktilde hf hKth hKtsq hKtcomm hCmp' hDecouple with
    ⟨R, hRMem, hRPos, hCone⟩ |
    ⟨β, β_out, A_arm, hβ, hRMem, hPres⟩ |
    ⟨α, α_out, B_arm, hα, hRMem, hPres⟩ |
    hPencilExit
  · exact (ctx_false_of_supportReducedPPTCone_commutant_or_zero
      ctx f Ktilde hKtcomm hCmp' R hRMem hRPos hCone).elim
  · have hPPT := terminalMatter_isPPT_of_support_ray_preservation_B ctx β hβ hRMem β_out A_arm hPres ρ
    apply not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
    · rw [hOut, add_zero]; exact hPPT
    · simp; norm_num
  · have hPPT := terminalMatter_isPPT_of_support_ray_preservation_A ctx α hα hRMem α_out B_arm hPres ρ
    apply not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero
    · rw [hOut, add_zero]; exact hPPT
    · simp; norm_num
  · exact quantum_not_gie_of_shiftedMarginPencil_signSectors_posSemidef
      m ctx H hH hd hn hk f hf Ktilde hKth hKtsq hKtcomm hCmp' ρ hOut hPencilExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGISupportRed
