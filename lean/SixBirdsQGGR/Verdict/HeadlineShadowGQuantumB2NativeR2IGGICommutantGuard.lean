import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOpAnn

/-! Stage 1 of `ROUTE-B2-R2-IGGI-C1-COMMUTANT-GUARD-SQUEEZE`:
uniform pure-qubit commutant and Burnside `*-subalgebra` guard-return theorems
consuming `ctx.hTO_not_prop`, `ctx.hTO_not_same_ray_A`, and `ctx.hTO_not_same_ray_B`
on any finite nonempty bus `B` and arbitrary-rank (including singular) preparation `ctx.ω`.

Per kill criterion K-B, Stage 2 (general non-Alice-controlled `T` Schur-commutator
derivation) is NOT mechanized here. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Relative local clock unitary on site A: `N_A = LA 1ᴴ * LA 0`. -/
def relativeClockA (ctx : QuantumContext B) : QMat := (ctx.LA 1)ᴴ * ctx.LA 0

/-- Relative local clock unitary on site B: `N_B = LB 1ᴴ * LB 0`. -/
def relativeClockB (ctx : QuantumContext B) : QMat := (ctx.LB 1)ᴴ * ctx.LB 0

/-- Site-A commutant of a two-qubit matter operator `ω`:
`𝒦_A(ω) = { K ∈ M₂(ℂ) | [K ⊗ 1, ω] = 0 }`. -/
def siteACommutant (ω : Matter) : Set QMat :=
  { K : QMat | (K ⊗ₖ (1 : QMat)) * ω = ω * (K ⊗ₖ (1 : QMat)) }

/-- Site-B commutant of a two-qubit matter operator `ω`:
`𝒦_B(ω) = { K ∈ M₂(ℂ) | [1 ⊗ K, ω] = 0 }`. -/
def siteBCommutant (ω : Matter) : Set QMat :=
  { K : QMat | ((1 : QMat) ⊗ₖ K) * ω = ω * ((1 : QMat) ⊗ₖ K) }

/-! ### Elementary `M₂(ℂ)` Unitary Diagonalization & Burnside `*-Subalgebra` Trichotomy -/

private theorem hermitian_nonscalar_diag (H : QMat) (hH : H.IsHermitian)
    (hNonScalar : ∀ c : ℂ, H ≠ c • (1 : QMat)) :
    ∃ (U : QMat) (d : Qubit → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * H * U = Matrix.diagonal d ∧ d 0 ≠ d 1 := by
  let U : QMat := hH.eigenvectorUnitary
  let d : Qubit → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSpec : H = U * Matrix.diagonal d * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hDiag : Uᴴ * H * U = Matrix.diagonal d := by
    calc Uᴴ * H * U
        = (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by
            rw [hSpec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
  have hdne : d 0 ≠ d 1 := by
    intro heq
    apply hNonScalar (d 0)
    have hDsc : Matrix.diagonal d = d 0 • (1 : QMat) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heq]
    calc H = U * Matrix.diagonal d * Uᴴ := hSpec
      _ = U * (d 0 • (1 : QMat)) * Uᴴ := by rw [hDsc]
      _ = d 0 • (U * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = d 0 • (1 : QMat) := by rw [hUr]
  exact ⟨U, d, hUl, hUr, hDiag, hdne⟩

private theorem commute_diag_distinct_forces_diag (d : Qubit → ℂ) (hd : d 0 ≠ d 1)
    (M : QMat) (hComm : M * Matrix.diagonal d = Matrix.diagonal d * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.diagonal_apply_ne _ hij]
    have h := congrFun (congrFun hComm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hDiff : (d j - d i) * M i j = 0 := by linear_combination h
    have hdij : d j - d i ≠ 0 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact sub_ne_zero.mpr hd.symm
      · exact sub_ne_zero.mpr hd
      · exact (hij rfl).elim
    exact (mul_eq_zero.mp hDiff).resolve_left hdij

private theorem unitary_nonscalar_diag (N : QMat) (hNl : Nᴴ * N = 1) (hNr : N * Nᴴ = 1)
    (hNonScalar : ∀ c : ℂ, N ≠ c • (1 : QMat)) :
    ∃ (U : QMat) (d : Qubit → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * N * U = Matrix.diagonal d ∧ d 0 ≠ d 1 := by
  let H1 : QMat := ((2 : ℂ)⁻¹) • (N + Nᴴ)
  let H2 : QMat := (-(Complex.I / 2)) • (N - Nᴴ)
  have hH1 : H1.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hH2 : H2.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hN_eq : N = H1 + Complex.I • H2 := by
    ext i j
    simp only [H1, H2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  have hNorm : N * Nᴴ = Nᴴ * N := hNr.trans hNl.symm
  have hComm1 : N * H1 = H1 * N := by
    simp only [H1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hNorm]
  have hComm2 : N * H2 = H2 * N := by
    simp only [H2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hNorm]
  have hPick : (∃ H0 : QMat, H0.IsHermitian ∧ (∀ c : ℂ, H0 ≠ c • (1 : QMat)) ∧ N * H0 = H0 * N) := by
    by_cases h1 : ∀ c : ℂ, H1 ≠ c • (1 : QMat)
    · exact ⟨H1, hH1, h1, hComm1⟩
    · push_neg at h1
      obtain ⟨c1, hc1⟩ := h1
      refine ⟨H2, hH2, ?_, hComm2⟩
      intro c2 hc2
      apply hNonScalar (c1 + Complex.I * c2)
      rw [hN_eq, hc1, hc2, smul_smul, ← add_smul]
  obtain ⟨H0, hH0, hH0_ns, hComm0⟩ := hPick
  obtain ⟨U, d0, hUl, hUr, hDiag0, hd0⟩ := hermitian_nonscalar_diag H0 hH0 hH0_ns
  have hCommU : (Uᴴ * N * U) * Matrix.diagonal d0 = Matrix.diagonal d0 * (Uᴴ * N * U) := by
    rw [← hDiag0]
    calc (Uᴴ * N * U) * (Uᴴ * H0 * U)
        = Uᴴ * N * (U * Uᴴ) * H0 * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (N * H0) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (H0 * N) * U := by rw [hComm0]
      _ = Uᴴ * H0 * (U * Uᴴ) * N * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * H0 * U) * (Uᴴ * N * U) := by simp only [Matrix.mul_assoc]
  let d : Qubit → ℂ := fun i => (Uᴴ * N * U) i i
  have hDiagN : Uᴴ * N * U = Matrix.diagonal d :=
    commute_diag_distinct_forces_diag d0 hd0 (Uᴴ * N * U) hCommU
  have hdne : d 0 ≠ d 1 := by
    intro heq
    apply hNonScalar (d 0)
    have hDsc : Matrix.diagonal d = d 0 • (1 : QMat) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heq]
    calc N = (U * Uᴴ) * N * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * N * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (d 0 • (1 : QMat)) * Uᴴ := by rw [hDiagN, hDsc]
      _ = d 0 • (U * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = d 0 • (1 : QMat) := by rw [hUr]
  exact ⟨U, d, hUl, hUr, hDiagN, hdne⟩

private theorem siteACommutant_one (ω : Matter) : (1 : QMat) ∈ siteACommutant ω := by
  simp [siteACommutant]

private theorem siteACommutant_add {ω : Matter} {A C : QMat}
    (hA : A ∈ siteACommutant ω) (hC : C ∈ siteACommutant ω) :
    A + C ∈ siteACommutant ω := by
  simp only [siteACommutant, Set.mem_setOf_eq, Matrix.add_kronecker, Matrix.add_mul,
    Matrix.mul_add] at hA hC ⊢
  rw [hA, hC]

private theorem siteACommutant_smul {ω : Matter} (z : ℂ) {A : QMat}
    (hA : A ∈ siteACommutant ω) :
    z • A ∈ siteACommutant ω := by
  simp only [siteACommutant, Set.mem_setOf_eq, Matrix.smul_kronecker, Matrix.smul_mul,
    Matrix.mul_smul] at hA ⊢
  rw [hA]

private theorem siteACommutant_sub {ω : Matter} {A C : QMat}
    (hA : A ∈ siteACommutant ω) (hC : C ∈ siteACommutant ω) :
    A - C ∈ siteACommutant ω := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ C]
  exact siteACommutant_add hA (siteACommutant_smul (-1) hC)

private theorem siteACommutant_mul {ω : Matter} {A C : QMat}
    (hA : A ∈ siteACommutant ω) (hC : C ∈ siteACommutant ω) :
    A * C ∈ siteACommutant ω := by
  simp only [siteACommutant, Set.mem_setOf_eq] at hA hC ⊢
  have hK : (A * C) ⊗ₖ (1 : QMat) = (A ⊗ₖ (1 : QMat)) * (C ⊗ₖ (1 : QMat)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hK, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

private theorem siteACommutant_conjTranspose {ω : Matter} (hω : ω.IsHermitian) {A : QMat}
    (hA : A ∈ siteACommutant ω) :
    Aᴴ ∈ siteACommutant ω := by
  simp only [siteACommutant, Set.mem_setOf_eq] at hA ⊢
  have h := congrArg Matrix.conjTranspose hA
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    hω.eq] using h.symm

/-- **Qubit Burnside `*-Subalgebra` Trichotomy (Full-Algebra Branch):**
If `ω` is Hermitian and `siteACommutant ω` contains ANY two non-commuting matrices `K₁, K₂`,
then `siteACommutant ω = Set.univ` (every `M ∈ M₂(ℂ)` commutes with `ω` on site A). -/
theorem siteACommutant_eq_univ_of_noncommuting_pair (ω : Matter) (hω : ω.IsHermitian)
    (K₁ K₂ : QMat) (h1 : K₁ ∈ siteACommutant ω) (h2 : K₂ ∈ siteACommutant ω)
    (hNC : K₁ * K₂ ≠ K₂ * K₁) :
    ∀ M : QMat, M ∈ siteACommutant ω := by
  let H1a : QMat := ((2 : ℂ)⁻¹) • (K₁ + K₁ᴴ)
  let H1b : QMat := (-(Complex.I / 2)) • (K₁ - K₁ᴴ)
  let H2a : QMat := ((2 : ℂ)⁻¹) • (K₂ + K₂ᴴ)
  let H2b : QMat := (-(Complex.I / 2)) • (K₂ - K₂ᴴ)
  have hHermRe : ∀ X : QMat, (((2 : ℂ)⁻¹) • (X + Xᴴ)).IsHermitian := fun X => by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hHermIm : ∀ X : QMat, ((-(Complex.I / 2)) • (X - Xᴴ)).IsHermitian := fun X => by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hDecomp : ∀ X : QMat, X = ((2 : ℂ)⁻¹) • (X + Xᴴ) + Complex.I • ((-(Complex.I / 2)) • (X - Xᴴ)) :=
    fun X => by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  have hMemRe : ∀ {X : QMat}, X ∈ siteACommutant ω → ((2 : ℂ)⁻¹) • (X + Xᴴ) ∈ siteACommutant ω :=
    fun hX => siteACommutant_smul _ (siteACommutant_add hX (siteACommutant_conjTranspose hω hX))
  have hMemIm : ∀ {X : QMat}, X ∈ siteACommutant ω → (-(Complex.I / 2)) • (X - Xᴴ) ∈ siteACommutant ω :=
    fun hX => siteACommutant_smul _ (siteACommutant_sub hX (siteACommutant_conjTranspose hω hX))
  have hPair : ∃ A C : QMat, A.IsHermitian ∧ C.IsHermitian ∧
      A ∈ siteACommutant ω ∧ C ∈ siteACommutant ω ∧ A * C ≠ C * A := by
    by_contra hAll
    push_neg at hAll
    have h1a := hMemRe h1; have h1b := hMemIm h1
    have h2a := hMemRe h2; have h2b := hMemIm h2
    have c1 := hAll H1a H2a (hHermRe K₁) (hHermRe K₂) h1a h2a
    have c2 := hAll H1a H2b (hHermRe K₁) (hHermIm K₂) h1a h2b
    have c3 := hAll H1b H2a (hHermIm K₁) (hHermRe K₂) h1b h2a
    have c4 := hAll H1b H2b (hHermIm K₁) (hHermIm K₂) h1b h2b
    apply hNC
    conv_lhs => rw [hDecomp K₁, hDecomp K₂]
    conv_rhs => rw [hDecomp K₁, hDecomp K₂]
    change (H1a + Complex.I • H1b) * (H2a + Complex.I • H2b) =
      (H2a + Complex.I • H2b) * (H1a + Complex.I • H1b)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      c1, c2, c3, c4]
    abel
  obtain ⟨A, C, hA, hC, hAmem, hCmem, hANC⟩ := hPair
  have hA_ns : ∀ c : ℂ, A ≠ c • (1 : QMat) := fun c hc => hANC (by
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
  obtain ⟨U, d, hUl, hUr, hDiagA, hdne⟩ := hermitian_nonscalar_diag A hA hA_ns
  let E (i j : Qubit) : QMat := U * Matrix.single i j (1 : ℂ) * Uᴴ
  have hE00_eq : E 0 0 = (d 0 - d 1)⁻¹ • (A - d 1 • (1 : QMat)) := by
    have h1 : Matrix.single (0 : Qubit) 0 (1 : ℂ) =
        (d 0 - d 1)⁻¹ • (Matrix.diagonal d - d 1 • (1 : QMat)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sub_ne_zero.mpr hdne]
    calc E 0 0 = U * ((d 0 - d 1)⁻¹ • (Matrix.diagonal d - d 1 • (1 : QMat))) * Uᴴ := by
            rw [← h1]
      _ = (d 0 - d 1)⁻¹ • (U * (Uᴴ * A * U - d 1 • (1 : QMat)) * Uᴴ) := by
            rw [← hDiagA]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (d 0 - d 1)⁻¹ • (A - d 1 • (1 : QMat)) := by
            congr 1
            rw [Matrix.mul_sub, Matrix.sub_mul]
            have hL : U * (Uᴴ * A * U) * Uᴴ = A := by
              calc U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
                _ = A := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
            have hR : U * (d 1 • (1 : QMat)) * Uᴴ = d 1 • (1 : QMat) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
            rw [hL, hR]
  have hE11_eq : E 1 1 = (d 1 - d 0)⁻¹ • (A - d 0 • (1 : QMat)) := by
    have h1 : Matrix.single (1 : Qubit) 1 (1 : ℂ) =
        (d 1 - d 0)⁻¹ • (Matrix.diagonal d - d 0 • (1 : QMat)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sub_ne_zero.mpr hdne.symm]
    calc E 1 1 = U * ((d 1 - d 0)⁻¹ • (Matrix.diagonal d - d 0 • (1 : QMat))) * Uᴴ := by
            rw [← h1]
      _ = (d 1 - d 0)⁻¹ • (U * (Uᴴ * A * U - d 0 • (1 : QMat)) * Uᴴ) := by
            rw [← hDiagA]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (d 1 - d 0)⁻¹ • (A - d 0 • (1 : QMat)) := by
            congr 1
            rw [Matrix.mul_sub, Matrix.sub_mul]
            have hL : U * (Uᴴ * A * U) * Uᴴ = A := by
              calc U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
                _ = A := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
            have hR : U * (d 0 • (1 : QMat)) * Uᴴ = d 0 • (1 : QMat) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
            rw [hL, hR]
  have hE00 : E 0 0 ∈ siteACommutant ω := by
    rw [hE00_eq]
    exact siteACommutant_smul _ (siteACommutant_sub hAmem (siteACommutant_smul _ (siteACommutant_one ω)))
  have hE11 : E 1 1 ∈ siteACommutant ω := by
    rw [hE11_eq]
    exact siteACommutant_smul _ (siteACommutant_sub hAmem (siteACommutant_smul _ (siteACommutant_one ω)))
  let b : ℂ := (Uᴴ * C * U) 0 1
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h10 : (Uᴴ * C * U) 1 0 = 0 := by
      have hH : (Uᴴ * C * U).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hC.eq, Matrix.mul_assoc]
      have h := congrFun (congrFun hH.eq 0) 1
      have h' : star ((Uᴴ * C * U) 1 0) = 0 := by
        simpa [Matrix.conjTranspose_apply, b, hb0] using h
      exact star_eq_zero.mp h'
    have hCdiag : Uᴴ * C * U = Matrix.diagonal (fun i => (Uᴴ * C * U) i i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, hb0, h10]
    apply hANC
    have hCommU : (Uᴴ * A * U) * (Uᴴ * C * U) = (Uᴴ * C * U) * (Uᴴ * A * U) := by
      rw [hDiagA, hCdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    have hUndo : ∀ X Y : QMat, U * ((Uᴴ * X * U) * (Uᴴ * Y * U)) * Uᴴ = X * Y := fun X Y => by
      calc U * ((Uᴴ * X * U) * (Uᴴ * Y * U)) * Uᴴ
          = (U * Uᴴ) * X * (U * Uᴴ) * Y * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = X * Y := by rw [hUr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    rw [← hUndo A C, ← hUndo C A, hCommU]
  have hE01_eq : E 0 1 = b⁻¹ • (E 0 0 * C * E 1 1) := by
    have hProd : E 0 0 * C * E 1 1 = b • E 0 1 := by
      have hInner : Matrix.single (0 : Qubit) 0 (1 : ℂ) * (Uᴴ * C * U) * Matrix.single 1 1 1 =
          b • Matrix.single (0 : Qubit) 1 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, b]
      calc E 0 0 * C * E 1 1
          = U * (Matrix.single 0 0 1 * (Uᴴ * C * U) * Matrix.single 1 1 1) * Uᴴ := by
              simp only [E, Matrix.mul_assoc]
        _ = U * (b • Matrix.single 0 1 1) * Uᴴ := by rw [hInner]
        _ = b • E 0 1 := by simp only [E, Matrix.mul_smul, Matrix.smul_mul]
    rw [hProd, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
  have hE01 : E 0 1 ∈ siteACommutant ω := by
    rw [hE01_eq]
    exact siteACommutant_smul _ (siteACommutant_mul (siteACommutant_mul hE00 hCmem) hE11)
  have hE10 : E 1 0 ∈ siteACommutant ω := by
    have hAdj : (E 0 1)ᴴ = E 1 0 := by
      have hS : (Matrix.single (0 : Qubit) 1 (1 : ℂ))ᴴ = Matrix.single (1 : Qubit) 0 (1 : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hS]
    rw [← hAdj]
    exact siteACommutant_conjTranspose hω hE01
  intro M
  let N := Uᴴ * M * U
  have hExpand : M = N 0 0 • E 0 0 + N 0 1 • E 0 1 + N 1 0 • E 1 0 + N 1 1 • E 1 1 := by
    have hN : N = N 0 0 • Matrix.single 0 0 1 + N 0 1 • Matrix.single 0 1 1 +
        N 1 0 • Matrix.single 1 0 1 + N 1 1 • Matrix.single 1 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * N * Uᴴ := by simp only [N, Matrix.mul_assoc]
      _ = N 0 0 • E 0 0 + N 0 1 • E 0 1 + N 1 0 • E 1 0 + N 1 1 • E 1 1 := by
          conv_lhs => rw [hN]
          simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hExpand]
  exact siteACommutant_add
    (siteACommutant_add
      (siteACommutant_add (siteACommutant_smul _ hE00) (siteACommutant_smul _ hE01))
      (siteACommutant_smul _ hE10))
    (siteACommutant_smul _ hE11)

/-! ### Stage 1 Guard-Return Theorems (Sites A and B via `ctx.swap`) -/

/-- **Stage 1 Site-A Guard-Return Lemma (`ctx_false_of_relativeClock_commutant_A`):**
If `siteACommutant ctx.ω.matrix` contains a non-scalar `K` commuting with the relative clock
`relativeClockA ctx = (ctx.LA 1)ᴴ * ctx.LA 0`, then `ctx` is contradictory (`False`).
Uses `ctx.hLA_unit`, `ctx.hTO_not_prop.1`, `ctx.ω.positive`, and `ctx.hTO_not_same_ray_A`
uniformly for every finite nonempty bus `B` and arbitrary-rank (including singular) `ctx.ω`. -/
theorem ctx_false_of_relativeClock_commutant_A (ctx : QuantumContext B)
    (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
    (hCommN : K * relativeClockA ctx = relativeClockA ctx * K)
    (hCommω : K ∈ siteACommutant ctx.ω.matrix) : False := by
  let N := relativeClockA ctx
  have hNl : Nᴴ * N = 1 := by
    calc Nᴴ * N = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            simp only [N, relativeClockA, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  have hNr : N * Nᴴ = 1 := by
    calc N * Nᴴ = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
            simp only [N, relativeClockA, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
  have hN_ns : ∀ c : ℂ, N ≠ c • (1 : QMat) := by
    intro c hc
    apply ctx.hTO_not_prop.1 c
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * N := by simp only [N, relativeClockA, Matrix.mul_assoc]
      _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨U, lam, hUl, hUr, hDiagN, hlam⟩ := unitary_nonscalar_diag N hNl hNr hN_ns
  have hCommU : (Uᴴ * K * U) * Matrix.diagonal lam = Matrix.diagonal lam * (Uᴴ * K * U) := by
    rw [← hDiagN]
    calc (Uᴴ * K * U) * (Uᴴ * N * U)
        = Uᴴ * K * (U * Uᴴ) * N * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (K * N) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (N * K) * U := by rw [hCommN]
      _ = Uᴴ * N * (U * Uᴴ) * K * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * N * U) * (Uᴴ * K * U) := by simp only [Matrix.mul_assoc]
  let mu : Qubit → ℂ := fun i => (Uᴴ * K * U) i i
  have hDiagK : Uᴴ * K * U = Matrix.diagonal mu :=
    commute_diag_distinct_forces_diag lam hlam (Uᴴ * K * U) hCommU
  have hmu : mu 0 ≠ mu 1 := by
    intro heq
    apply hNonScalar (mu 0)
    have hDsc : Matrix.diagonal mu = mu 0 • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    calc K = (U * Uᴴ) * K * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * K * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (mu 0 • (1 : QMat)) * Uᴴ := by rw [hDiagK, hDsc]
      _ = mu 0 • (U * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = mu 0 • (1 : QMat) := by rw [hUr]
  -- Rotate `ω` into the eigenbasis `U` on Alice: `Ω := (Uᴴ ⊗ 1) * ω * (U ⊗ 1)`
  let W : Matter := U ⊗ₖ (1 : QMat)
  have hWl : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUl, Matrix.one_mul, Matrix.one_kronecker_one]
  have hWr : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUr, Matrix.one_mul, Matrix.one_kronecker_one]
  let Ω : Matter := Wᴴ * ctx.ω.matrix * W
  have hΩ_comm : (Matrix.diagonal mu ⊗ₖ (1 : QMat)) * Ω = Ω * (Matrix.diagonal mu ⊗ₖ (1 : QMat)) := by
    have hK_eq : Matrix.diagonal mu ⊗ₖ (1 : QMat) = Wᴴ * (K ⊗ₖ (1 : QMat)) * W := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, hDiagK]
    rw [hK_eq]
    calc (Wᴴ * (K ⊗ₖ 1) * W) * (Wᴴ * ctx.ω.matrix * W)
        = Wᴴ * (K ⊗ₖ 1) * (W * Wᴴ) * ctx.ω.matrix * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * ((K ⊗ₖ 1) * ctx.ω.matrix) * W := by rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * (ctx.ω.matrix * (K ⊗ₖ 1)) * W := by rw [hCommω]
      _ = Wᴴ * ctx.ω.matrix * (W * Wᴴ) * (K ⊗ₖ 1) * W := by rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Wᴴ * ctx.ω.matrix * W) * (Wᴴ * (K ⊗ₖ 1) * W) := by simp only [Matrix.mul_assoc]
  have hΩ_off : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → Ω (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 hne
    have h := congrFun (congrFun hΩ_comm (a1, b1)) (a2, b2)
    have hL : ((Matrix.diagonal mu ⊗ₖ (1 : QMat)) * Ω) (a1, b1) (a2, b2) = mu a1 * Ω (a1, b1) (a2, b2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single b1]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · simp
    have hR : (Ω * (Matrix.diagonal mu ⊗ₖ (1 : QMat))) (a1, b1) (a2, b2) = Ω (a1, b1) (a2, b2) * mu a2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single b2]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        simp [Matrix.kroneckerMap_apply, ha]
      · simp
    rw [hL, hR] at h
    have hDiff : (mu a1 - mu a2) * Ω (a1, b1) (a2, b2) = 0 := by linear_combination h
    have hmu_ne : mu a1 - mu a2 ≠ 0 := by
      fin_cases a1 <;> fin_cases a2
      · exact (hne rfl).elim
      · exact sub_ne_zero.mpr hmu
      · exact sub_ne_zero.mpr hmu.symm
      · exact (hne rfl).elim
    exact (mul_eq_zero.mp hDiff).resolve_left hmu_ne
  -- Define eigenvectors `u i := fun a => U a i` and PSD Bob blocks `τ i b1 b2 := Ω (i, b1) (i, b2)`
  let u : Qubit → Qubit → ℂ := fun i a => U a i
  let τ : Qubit → QMat := fun i b1 b2 => Ω (i, b1) (i, b2)
  have hΩ_psd : Ω.PosSemidef := by
    simpa only [Ω, Matrix.conjTranspose_conjTranspose] using
      ctx.ω.positive.conjTranspose_mul_mul_same W
  have hτ_psd : ∀ i : Qubit, (τ i).PosSemidef := by
    intro i
    let E_i : CMatrix Path Qubit := fun p b => if p = (i, b) then 1 else 0
    have hEq : τ i = E_iᴴ * Ω * E_i := by
      ext b1 b2
      simp only [τ, Matrix.mul_apply, Matrix.conjTranspose_apply, E_i]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b2]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single b1]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
          · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
      · simp
    rw [hEq]
    exact hΩ_psd.conjTranspose_mul_mul_same E_i
  have hω_eq : ctx.ω.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
    have hΩ_sum : Ω = ∑ i : Qubit, Matrix.single i i (1 : ℂ) ⊗ₖ τ i := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, τ]
      by_cases ha : a1 = a2
      · subst ha
        rw [Finset.sum_eq_single a1]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · rw [hΩ_off a1 a2 b1 b2 ha]
        symm
        apply Finset.sum_eq_zero; intro i _
        by_cases h1 : i = a1
        · subst h1; simp [ha]
        · simp [h1]
    calc ctx.ω.matrix = (W * Wᴴ) * ctx.ω.matrix * (W * Wᴴ) := by
            rw [hWr, Matrix.one_mul, Matrix.mul_one]
      _ = W * Ω * Wᴴ := by simp only [Ω, Matrix.mul_assoc]
      _ = ∑ i : Qubit, W * (Matrix.single i i (1 : ℂ) ⊗ₖ τ i) * Wᴴ := by
            rw [hΩ_sum, Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hTerm : W * (Matrix.single i i (1 : ℂ) ⊗ₖ τ i) * Wᴴ =
                (U * Matrix.single i i (1 : ℂ) * Uᴴ) ⊗ₖ τ i := by
              simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
            rw [hTerm]
            congr 1
            ext a1 a2
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
              Matrix.vecMulVec_apply, u, Pi.star_apply]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hk; simp [hk.symm]
              · simp
            · intro k _ hk; simp [Ne.symm hk]
            · simp
  have hSame : ∀ i : Qubit, ∃ μ : ℂ, (ctx.LA 0).mulVec (u i) = μ • (ctx.LA 1).mulVec (u i) := by
    intro i
    refine ⟨lam i, ?_⟩
    have hNU : N * U = U * Matrix.diagonal lam := by
      calc N * U = (U * Uᴴ) * N * U := by rw [hUr, Matrix.one_mul]
        _ = U * (Uᴴ * N * U) := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal lam := by rw [hDiagN]
    have hEig : N.mulVec (u i) = lam i • u i := by
      ext a
      have h := congrFun (congrFun hNU a) i
      rw [Matrix.mul_diagonal] at h
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, u, mul_comm] using h
    calc (ctx.LA 0).mulVec (u i)
        = (ctx.LA 1 * (ctx.LA 1)ᴴ * ctx.LA 0).mulVec (u i) := by
            rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = (ctx.LA 1).mulVec (N.mulVec (u i)) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]; rfl
      _ = lam i • (ctx.LA 1).mulVec (u i) := by
            rw [hEig, Matrix.mulVec_smul]
  exact ctx.hTO_not_same_ray_A u τ hτ_psd hω_eq hSame

private theorem swapPathMatrix_mul_eq (A C : Matter) :
    swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C := by
  simpa only [swapPathMatrix] using
    (Matrix.submatrix_mul_equiv A C (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)
      (Equiv.prodComm Qubit Qubit)).symm

/-- **Stage 1 Site-B Guard-Return Lemma (`ctx_false_of_relativeClock_commutant_B`):**
Exact site-B mirror of `ctx_false_of_relativeClock_commutant_A` via `ctx.swap`. -/
theorem ctx_false_of_relativeClock_commutant_B (ctx : QuantumContext B)
    (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
    (hCommN : K * relativeClockB ctx = relativeClockB ctx * K)
    (hCommω : K ∈ siteBCommutant ctx.ω.matrix) : False := by
  apply ctx_false_of_relativeClock_commutant_A ctx.swap K hNonScalar hCommN
  change (K ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
    swapPathMatrix ctx.ω.matrix * (K ⊗ₖ (1 : QMat))
  have h := congrArg swapPathMatrix hCommω
  simpa only [swapPathMatrix_mul_eq, swapPathMatrix_kronecker] using h

/-- Full site-A commutant (`𝒦_A(ω) = M₂(ℂ)`) contradicts `ctx`. -/
theorem ctx_false_of_full_commutant_A (ctx : QuantumContext B)
    (hFullComm : ∀ K : QMat, K ∈ siteACommutant ctx.ω.matrix) : False := by
  have hN_ns : ∀ c : ℂ, relativeClockA ctx ≠ c • (1 : QMat) := fun c hc =>
    ctx.hTO_not_prop.1 c (by
      calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
              rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
        _ = ctx.LA 1 * relativeClockA ctx := by simp only [relativeClockA, Matrix.mul_assoc]
        _ = c • ctx.LA 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one])
  exact ctx_false_of_relativeClock_commutant_A ctx (relativeClockA ctx) hN_ns rfl
    (hFullComm (relativeClockA ctx))

/-- Full site-B commutant (`𝒦_B(ω) = M₂(ℂ)`) contradicts `ctx`. -/
theorem ctx_false_of_full_commutant_B (ctx : QuantumContext B)
    (hFullComm : ∀ K : QMat, K ∈ siteBCommutant ctx.ω.matrix) : False := by
  apply ctx_false_of_full_commutant_A ctx.swap
  intro K
  change (K ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
    swapPathMatrix ctx.ω.matrix * (K ⊗ₖ (1 : QMat))
  have h := congrArg swapPathMatrix (hFullComm K)
  simpa only [swapPathMatrix_mul_eq, swapPathMatrix_kronecker] using h

/-- **Qubit Burnside Non-Commuting Pair Guard-Return (Site A):**
Any two non-commuting elements of `siteACommutant ctx.ω.matrix` force `𝒦_A(ω) = M₂(ℂ)`
and contradict `ctx`. -/
theorem ctx_false_of_noncommuting_commutant_pair_A (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (h1 : K₁ ∈ siteACommutant ctx.ω.matrix) (h2 : K₂ ∈ siteACommutant ctx.ω.matrix)
    (hNC : K₁ * K₂ ≠ K₂ * K₁) : False :=
  ctx_false_of_full_commutant_A ctx
    (siteACommutant_eq_univ_of_noncommuting_pair ctx.ω.matrix ctx.ω.positive.isHermitian
      K₁ K₂ h1 h2 hNC)

/-- **Qubit Burnside Non-Commuting Pair Guard-Return (Site B):**
Exact site-B mirror of `ctx_false_of_noncommuting_commutant_pair_A` via `ctx.swap`. -/
theorem ctx_false_of_noncommuting_commutant_pair_B (ctx : QuantumContext B)
    (K₁ K₂ : QMat) (h1 : K₁ ∈ siteBCommutant ctx.ω.matrix) (h2 : K₂ ∈ siteBCommutant ctx.ω.matrix)
    (hNC : K₁ * K₂ ≠ K₂ * K₁) : False := by
  apply ctx_false_of_noncommuting_commutant_pair_A ctx.swap K₁ K₂ _ _ hNC
  · change (K₁ ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
      swapPathMatrix ctx.ω.matrix * (K₁ ⊗ₖ (1 : QMat))
    simpa only [swapPathMatrix_mul_eq, swapPathMatrix_kronecker] using congrArg swapPathMatrix h1
  · change (K₂ ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
      swapPathMatrix ctx.ω.matrix * (K₂ ⊗ₖ (1 : QMat))
    simpa only [swapPathMatrix_mul_eq, swapPathMatrix_kronecker] using congrArg swapPathMatrix h2

/-- **Four-Exit Commutant-Guard Return Consumer (`quantum_strict_b2_r2_iggi_cross_not_gie_of_four_exit`):**
Direct native threshold consumer discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
from ANY of the four exits of `ROUTE-B2-R2-IGGI-C1-COMMUTANT-GUARD-SQUEEZE`:
  - **E1:** `(1 : Matter) ∈ operatorKernelSpan ctx`,
  - **E2:** site-A non-scalar `K ∈ siteACommutant ctx.ω.matrix` commuting with `relativeClockA ctx`,
    OR two non-commuting elements of `siteACommutant ctx.ω.matrix`,
  - **E3:** site-B mirror of E2,
  - **E4:** cross-order edge vanishing (`H x y = 0`, contradicting `he : H x y ≠ 0`). -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_four_exit
    (m : Model) (ctx : QuantumContext B) (H : BusMat B)
    (x y : Label B) (he : H x y ≠ 0)
    (hFourExit :
      (1 : Matter) ∈ operatorKernelSpan ctx ∨
      (∃ K : QMat, (∀ c : ℂ, K ≠ c • (1 : QMat)) ∧
        K * relativeClockA ctx = relativeClockA ctx * K ∧
        K ∈ siteACommutant ctx.ω.matrix) ∨
      (∃ K₁ K₂ : QMat, K₁ ∈ siteACommutant ctx.ω.matrix ∧
        K₂ ∈ siteACommutant ctx.ω.matrix ∧ K₁ * K₂ ≠ K₂ * K₁) ∨
      (∃ K : QMat, (∀ c : ℂ, K ≠ c • (1 : QMat)) ∧
        K * relativeClockB ctx = relativeClockB ctx * K ∧
        K ∈ siteBCommutant ctx.ω.matrix) ∨
      (∃ K₁ K₂ : QMat, K₁ ∈ siteBCommutant ctx.ω.matrix ∧
        K₂ ∈ siteBCommutant ctx.ω.matrix ∧ K₁ * K₂ ≠ K₂ * K₁) ∨
      H x y = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  rcases hFourExit with hOne | ⟨K, hNS, hCN, hCω⟩ | ⟨K₁, K₂, h1, h2, hNC⟩ |
      ⟨K, hNS, hCN, hCω⟩ | ⟨K₁, K₂, h1, h2, hNC⟩ | hZero
  · exact ctx_operatorKernelSpan_excludes_one ctx hOne
  · exact ctx_false_of_relativeClock_commutant_A ctx K hNS hCN hCω
  · exact ctx_false_of_noncommuting_commutant_pair_A ctx K₁ K₂ h1 h2 hNC
  · exact ctx_false_of_relativeClock_commutant_B ctx K hNS hCN hCω
  · exact ctx_false_of_noncommuting_commutant_pair_B ctx K₁ K₂ h1 h2 hNC
  · exact he hZero

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
