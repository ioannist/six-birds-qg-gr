import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIOrbitSep
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICloseAll

/-!
# Reached-Order Kraus Packets, Fixed-Size `2×2` Schur-Adjugate Positivity, and Unconditional
Signed-Admission Direct `False` Closures for `V2.V.ROWS.Q.2.II` (`ROUTE-II-REACHED-ORDER-SCHUR`)

Under `WAVE-20261202A-II-REACHED-ORDER-SCHUR-CLOSE-NEON` (`ROUTE-II-REACHED-ORDER-SCHUR`),
this strictly additive Lean 4 module builds directly on frozen
`HeadlineShadowGQuantumB2NativeR2IIOrbitSep.lean` and
`HeadlineShadowGQuantumB2NativeR2IICloseAll.lean` across an arbitrary finite nonempty bus `B`:

1. **Section 1 — Joint `(ω, Ktilde)` Spectral Decomposition & Reached-Order Kraus Packets:**
   - Constructs `weightedJointVec ctx.ω Ktilde : Bool × Path → (Path → ℂ)` by splitting `ω` via the
     `Ktilde` spectral projections `kProj Ktilde (±1)` (valid for BOTH faithful AND singular `ω`,
     ZERO `ω.PosDef` assumptions!).
   - Proves `krausOutVec_eq_zero_of_ne_reachedSign`: every terminal Kraus column outside the
     reached-order packet `PacketIdx B s := { rk // physicalSign rk.2.1 = s * boolSign rk.1.1 }`
     vanishes identically.
   - Splits the reached-order packets into Bob rows `G_0, G_1` and defines the fixed-size `2×2`
     polynomial Schur-adjugate matrix `reachedOrderSchurForm ctx Ktilde s z :=
     det(A_0) • B_0 - N_0 * adj(A_0) * N_0ᴴ` at exact `η = 11/1000`.

2. **Section 2 — Independent `2×2` Block Schur-Adjugate Law, Contraction+Residual Criterion,
   Quantifier-Swap Duality & Direct Exit-3 Bridge:**
   - Proves `block2x2_posSemidef_iff_schurAdj` (exact `↔` via `A adj(A) = det(A) • 1`, zero inverses!)
     and `block2x2_posSemidef_of_contraction_plus_residual` (Cauchy–Schwarz + AM-GM for
     `Nᴴ = G_0 C G_1ᴴ + E`, `1 - Cᴴ C ⪰ 0`, `η² • 1 - Eᴴ E ⪰ 0`).
   - Proves the exact `4×4` B-first block partial-transpose identity and exact bidirectional
     quantifier-swap duality `shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef`,
     bridged directly into `quantum_model_strict_b2_r2_ii_orbitSep_not_gie` (Exit 3) at `11/1000`.

3. **Section 3 — Unconditional Direct `False` Closures (ZERO `hOrbitSepExit`, ZERO Clock
   Assumptions) & Unified Master `r2_ii_reached_sector_schur_or_signed_defect`:**
   - **Scalar-`K` Two-Sign-Active `H` Direct `False` Closure (arbitrary `|B|`, arbitrary word length):**
     Via `matterBlock ctx.T r i * ctx.ω.matrix = 0` outside the reached sector +
     `X_0 := Tr(H_-²) H_+ - Tr(H_+²) H_- ∈ Ker_T ⇒ H ∈ Ker_T ⇒ False`, plus single-sector forcing
     `sectorH H f 1 = 0 ∨ sectorH H f (-1) = 0` and standalone literal `11/1000` model theorems for
     scalar `K` AND arbitrary-`|B|` flat rank-2 / equal-weight orthonormal preparations!
   - **Product-Unitary `T†` Signed-Orbit Direct `False` Closure (arbitrary `|B|` with no same-order
     `H` edges, AND unconditional ALL-rank-`ω` 2-bus `Fin 2` closure):**
     Applies `ctx.hAnn` at `W = ctx.Tᴴ` to same-order matrix units `E_{r_1, r_0} ∈ Ker_T`, combining
     with reached comparison `Z_ord V = c V diag(f)` to force `V` monomial `⇒ H ∈ Ker_T ⇒ False`!
   - Exports `r2_ii_reached_sector_schur_or_signed_defect` feeding directly into frozen
     `quantum_model_strict_b2_r2_ii_orbitSep_not_gie` at exact `1/100, 1/1000`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IICloseAll
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private physicalSign from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
local notation "Matter" => CMatrix Path Path
local notation "QMat" => CMatrix Qubit Qubit
local notation "BusMat" B => CMatrix (Qubit × B) (Qubit × B)
local notation "Gate" B => CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))

/-! ## Private Universe-Polymorphic Linear-Algebra Helpers -/

private lemma star_dot_self_eq_sum_normSq {α : Type*} [Fintype α] (w : α → ℂ) :
    star w ⬝ᵥ w = ∑ i : α, (Complex.normSq (w i) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma star_dot_conjTranspose_mul_self_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : CMatrix α β) (w : β → ℂ) :
    star w ⬝ᵥ ((Mᴴ * M) *ᵥ w) = ∑ i : α, (Complex.normSq ((M *ᵥ w) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec]
  calc
    star w ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ w))
        = ∑ j : β, star (w j) * ∑ i : α, star (M i j) * (M *ᵥ w) i := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply]
    _ = ∑ i : α, (∑ j : β, star (w j) * (star (M i j) * (M *ᵥ w) i)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i : α, (M *ᵥ w) i * star ((M *ᵥ w) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hPull : (∑ j : β, star (w j) * (star (M i j) * (M *ᵥ w) i)) =
                (M *ᵥ w) i * ∑ j : β, star (M i j) * star (w j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hPull]
            congr 1
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    _ = ∑ i : α, (Complex.normSq ((M *ᵥ w) i) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]

private lemma posSemidef_iff_unit_dotProduct_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α α) (hMH : M.IsHermitian) :
    M.PosSemidef ↔ ∀ w : α → ℂ, (∑ i : α, star (w i) * w i = 1) → 0 ≤ star w ⬝ᵥ (M *ᵥ w) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h w _; exact h.2 w
  · intro hUnit
    refine ⟨hMH, fun w => ?_⟩
    by_cases hw : w = 0
    · subst hw; simp
    · have hNormPos : 0 < ∑ i : α, Complex.normSq (w i) := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : α, w i₀ ≠ 0 := by
          by_contra hall; push_neg at hall; exact hw (funext hall)
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
          (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
      let r : ℝ := Real.sqrt (∑ i : α, Complex.normSq (w i))
      have hrPos : 0 < r := Real.sqrt_pos.mpr hNormPos
      let u : α → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
      have huUnit : ∑ i : α, star (u i) * u i = 1 := by
        have h1 : (∑ i : α, star (u i) * u i) =
            ((r⁻¹ * r⁻¹ : ℝ) : ℂ) * ((∑ i : α, Complex.normSq (w i) : ℝ) : ℂ) := by
          simp only [u, Pi.smul_apply, smul_eq_mul, star_mul', Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hStR : star ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hcs : star (w i) * w i = (Complex.normSq (w i) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          rw [hStR, Complex.ofReal_mul]
          calc
            ((r⁻¹ : ℝ) : ℂ) * star (w i) * (((r⁻¹ : ℝ) : ℂ) * w i)
                = (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * (star (w i) * w i) := by ring
            _ = (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * (Complex.normSq (w i) : ℂ) := by rw [hcs]
        rw [h1, ← Complex.ofReal_mul]
        have hSq : r * r = ∑ i : α, Complex.normSq (w i) := Real.mul_self_sqrt hNormPos.le
        have hrNe : r ≠ 0 := hrPos.ne'
        have hReal : (r⁻¹ * r⁻¹) * (∑ i : α, Complex.normSq (w i)) = 1 := by
          rw [← hSq]; field_simp [hrNe]
        rw [hReal, Complex.ofReal_one]
      have huNN := hUnit u huUnit
      have hScale : star w ⬝ᵥ (M *ᵥ w) = ((r * r : ℝ) : ℂ) * (star u ⬝ᵥ (M *ᵥ u)) := by
        have hwu : w = (r : ℂ) • u := by
          ext i
          simp only [u, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrPos.ne', Complex.ofReal_one,
            one_mul]
        conv_lhs => rw [hwu]
        have hStar : star ((r : ℂ) • u) = (r : ℂ) • star u := by
          ext i
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hStar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.ofReal_mul]
        ring
      rw [hScale]
      have hr2NN : (0 : ℂ) ≤ ((r * r : ℝ) : ℂ) :=
        Complex.le_def.mpr ⟨mul_nonneg hrPos.le hrPos.le, rfl⟩
      exact mul_nonneg hr2NN huNN

/-! ## Section 1: Joint `(ω, Ktilde)` Spectral Decomposition & Reached-Order Kraus Packets -/

section ReachedOrderKrausPackets

/-- Sign encoding for the two `Ktilde`-eigenspaces: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℂ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

/-- Orthogonal spectral projection `P_± = (1/2) • (1 ± Ktilde)` onto the `±1` eigenspace of `Ktilde`. -/
def kProj (Ktilde : Matter) (σ : Bool) : Matter :=
  (1 / 2 : ℂ) • ((1 : Matter) + boolSign σ • Ktilde)

lemma kProj_isHermitian (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (σ : Bool) :
    (kProj Ktilde σ).IsHermitian := by
  rw [Matrix.IsHermitian, kProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hKh.eq, star_boolSign]
  have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hHalf]

lemma kProj_mul_Ktilde (Ktilde : Matter) (hKsq : Ktilde * Ktilde = 1) (σ : Bool) :
    kProj Ktilde σ * Ktilde = boolSign σ • kProj Ktilde σ := by
  unfold kProj
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hKsq]
  cases σ <;> ext p q <;> simp [boolSign] <;> ring

lemma Ktilde_mul_kProj (Ktilde : Matter) (hKsq : Ktilde * Ktilde = 1) (σ : Bool) :
    Ktilde * kProj Ktilde σ = boolSign σ • kProj Ktilde σ := by
  unfold kProj
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hKsq]
  cases σ <;> ext p q <;> simp [boolSign] <;> ring

lemma kProj_mul_self (Ktilde : Matter) (hKsq : Ktilde * Ktilde = 1) (σ : Bool) :
    kProj Ktilde σ * kProj Ktilde σ = kProj Ktilde σ := by
  unfold kProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hKsq]
  cases σ <;> ext p q <;> simp [boolSign] <;> ring

lemma kProj_add (Ktilde : Matter) :
    kProj Ktilde true + kProj Ktilde false = 1 := by
  unfold kProj
  ext p q
  simp [boolSign]
  ring

/-- `Ktilde`-sector density block `ω_σ = P_σ ω P_σ` (PSD even for singular `ω`). -/
def omegaSector (ω : Density Path) (Ktilde : Matter) (σ : Bool) : Matter :=
  kProj Ktilde σ * ω.matrix * kProj Ktilde σ

lemma omegaSector_posSemidef (ω : Density Path) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (σ : Bool) :
    (omegaSector ω Ktilde σ).PosSemidef := by
  have hP := kProj_isHermitian Ktilde hKh σ
  have hEq : omegaSector ω Ktilde σ = kProj Ktilde σ * ω.matrix * (kProj Ktilde σ)ᴴ := by
    rw [hP.eq]; rfl
  rw [hEq]
  exact ω.positive.mul_mul_conjTranspose_same (kProj Ktilde σ)

lemma omegaSector_add (ω : Density Path) (Ktilde : Matter)
    (hKsq : Ktilde * Ktilde = 1) (hComm : Commute Ktilde ω.matrix) :
    omegaSector ω Ktilde true + omegaSector ω Ktilde false = ω.matrix := by
  have hCommP (σ : Bool) : kProj Ktilde σ * ω.matrix = ω.matrix * kProj Ktilde σ := by
    unfold kProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hComm.eq]
  have hSec (σ : Bool) : omegaSector ω Ktilde σ = kProj Ktilde σ * ω.matrix := by
    unfold omegaSector
    rw [hCommP σ, Matrix.mul_assoc, kProj_mul_self Ktilde hKsq σ, ← hCommP σ]
  rw [hSec true, hSec false, ← Matrix.add_mul, kProj_add, Matrix.one_mul]

lemma Ktilde_mul_omegaSector (ω : Density Path) (Ktilde : Matter)
    (hKsq : Ktilde * Ktilde = 1) (σ : Bool) :
    Ktilde * omegaSector ω Ktilde σ = boolSign σ • omegaSector ω Ktilde σ := by
  unfold omegaSector
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Ktilde_mul_kProj Ktilde hKsq σ,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Nonnegative joint `(ω, Ktilde)` eigenvalue weight indexed by `r : Bool × Path`. -/
def jointWeight (ω : Density Path) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (r : Bool × Path) : ℝ :=
  (omegaSector_posSemidef ω Ktilde hKh r.1).isHermitian.eigenvalues r.2

lemma jointWeight_nonneg (ω : Density Path) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (r : Bool × Path) :
    0 ≤ jointWeight ω Ktilde hKh r :=
  (omegaSector_posSemidef ω Ktilde hKh r.1).eigenvalues_nonneg r.2

/-- Unit eigenvector of `ω_{r.1}` indexed by `r : Bool × Path`. -/
def jointVec (ω : Density Path) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (r : Bool × Path) : Path → ℂ :=
  fun p => (omegaSector_posSemidef ω Ktilde hKh r.1).isHermitian.eigenvectorUnitary p r.2

/-- Weighted joint `(ω, Ktilde)` eigenstate `√p_r • u_r` (handles `p_r = 0` seamlessly without
case splits or `ω.PosDef`). -/
def weightedJointVec (ω : Density Path) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (r : Bool × Path) : Path → ℂ :=
  (Real.sqrt (jointWeight ω Ktilde hKh r) : ℂ) • jointVec ω Ktilde hKh r

lemma omegaSector_eq_sum_weightedJointVec (ω : Density Path) (Ktilde : Matter)
    (hKh : Ktilde.IsHermitian) (σ : Bool) :
    omegaSector ω Ktilde σ =
      ∑ j : Path, Matrix.vecMulVec (weightedJointVec ω Ktilde hKh (σ, j))
        (star (weightedJointVec ω Ktilde hKh (σ, j))) := by
  let hPos := omegaSector_posSemidef ω Ktilde hKh σ
  let hH := hPos.isHermitian
  let U : Matter := hH.eigenvectorUnitary
  have hSpec : omegaSector ω Ktilde σ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  rw [hSpec]
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    weightedJointVec, jointVec, jointWeight, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_apply, U]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSq : (Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ) =
      (hH.eigenvalues j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hPos.eigenvalues_nonneg j)]
  calc
    hH.eigenvectorUnitary p j * (hH.eigenvalues j : ℂ) * star (hH.eigenvectorUnitary q j)
        = hH.eigenvectorUnitary p j *
            ((Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ)) *
            star (hH.eigenvectorUnitary q j) := by rw [hSq]
    _ = (Real.sqrt (hH.eigenvalues j) : ℂ) * hH.eigenvectorUnitary p j *
          ((Real.sqrt (hH.eigenvalues j) : ℂ) * star (hH.eigenvectorUnitary q j)) := by ring

/-- Exact joint spectral reconstruction `ω = ∑_{r : Bool × Path} |w_r⟩⟨w_r|` (valid for singular `ω`). -/
theorem omega_eq_sum_weightedJointVec (ω : Density Path) (Ktilde : Matter)
    (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1) (hComm : Commute Ktilde ω.matrix) :
    ω.matrix =
      ∑ r : Bool × Path, Matrix.vecMulVec (weightedJointVec ω Ktilde hKh r)
        (star (weightedJointVec ω Ktilde hKh r)) := by
  rw [← omegaSector_add ω Ktilde hKsq hComm,
    omegaSector_eq_sum_weightedJointVec ω Ktilde hKh true,
    omegaSector_eq_sum_weightedJointVec ω Ktilde hKh false]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_bool]

/-- Every weighted joint vector `w_r` is an exact eigenvector of `Ktilde` with eigenvalue `boolSign r.1`
(including zero weights `p_r = 0`). -/
theorem Ktilde_mulVec_weightedJointVec (ω : Density Path) (Ktilde : Matter)
    (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1) (r : Bool × Path) :
    Ktilde *ᵥ weightedJointVec ω Ktilde hKh r =
      boolSign r.1 • weightedJointVec ω Ktilde hKh r := by
  let hPos := omegaSector_posSemidef ω Ktilde hKh r.1
  let hH := hPos.isHermitian
  by_cases hw : jointWeight ω Ktilde hKh r = 0
  · have hZero : weightedJointVec ω Ktilde hKh r = 0 := by
      ext p; simp [weightedJointVec, hw]
    rw [hZero, Matrix.mulVec_zero, smul_zero]
  · let U : Matter := hH.eigenvectorUnitary
    have hSpec : omegaSector ω Ktilde r.1 = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hMU : omegaSector ω Ktilde r.1 * U = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
      calc
        omegaSector ω Ktilde r.1 * U
            = (U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ) * U := congrArg (· * U) hSpec
        _ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by rw [hUl, Matrix.mul_one]
    have hEig : omegaSector ω Ktilde r.1 *ᵥ jointVec ω Ktilde hKh r =
        (jointWeight ω Ktilde hKh r : ℂ) • jointVec ω Ktilde hKh r := by
      ext p
      have hEntry := congrFun (congrFun hMU p) r.2
      rw [Matrix.mul_diagonal] at hEntry
      simp only [Matrix.mul_apply] at hEntry
      simpa only [Matrix.mulVec, dotProduct, jointVec, jointWeight, Pi.smul_apply, smul_eq_mul,
        U, mul_comm] using hEntry
    have hK : Ktilde *ᵥ (omegaSector ω Ktilde r.1 *ᵥ jointVec ω Ktilde hKh r) =
        Ktilde *ᵥ ((jointWeight ω Ktilde hKh r : ℂ) • jointVec ω Ktilde hKh r) :=
      congrArg (Ktilde *ᵥ ·) hEig
    rw [Matrix.mulVec_mulVec, Ktilde_mul_omegaSector ω Ktilde hKsq r.1, Matrix.smul_mulVec,
      hEig, Matrix.mulVec_smul, smul_smul, mul_comm (boolSign r.1), ← smul_smul] at hK
    have hwC : (jointWeight ω Ktilde hKh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hVec : Ktilde *ᵥ jointVec ω Ktilde hKh r = boolSign r.1 • jointVec ω Ktilde hKh r :=
      smul_right_injective (Path → ℂ) hwC hK.symm
    unfold weightedJointVec
    rw [Matrix.mulVec_smul, hVec, smul_comm]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every weighted joint vector `w_r` lies in the range of `comparisonSupportProj ctx f Ktilde`
(no `ω.PosDef` needed!). -/
theorem comparisonSupportProj_mulVec_weightedJointVec (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r : Bool × Path) :
    comparisonSupportProj ctx f Ktilde *ᵥ weightedJointVec ctx.ω Ktilde hKh r =
      weightedJointVec ctx.ω Ktilde hKh r := by
  let P := comparisonSupportProj ctx f Ktilde
  have hPh : P.IsHermitian := comparisonSupportProj_isHermitian ctx f Ktilde
  have hPωP : P * ctx.ω.matrix * P = ctx.ω.matrix :=
    (ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare).1.2.2.1
  let Q : Matter := 1 - P
  have hQh : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
  have hQP : Q * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, comparisonSupportProj_idem ctx f Ktilde, sub_self]
  have hQωQ : Q * ctx.ω.matrix * Q = 0 := by
    rw [← hPωP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul]
  have hTrZero : (Q * ctx.ω.matrix * Qᴴ).trace.re = 0 := by
    rw [hQh.eq, hQωQ, Matrix.trace_zero, Complex.zero_re]
  have hTerm (s : Bool × Path) :
      (Q * Matrix.vecMulVec (weightedJointVec ctx.ω Ktilde hKh s)
          (star (weightedJointVec ctx.ω Ktilde hKh s)) * Qᴴ).trace =
        ∑ p : Path, (Complex.normSq ((Q *ᵥ weightedJointVec ctx.ω Ktilde hKh s) p) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hFactor :
        (∑ x : Path, (∑ y : Path, Q p y *
            (weightedJointVec ctx.ω Ktilde hKh s y *
              star (weightedJointVec ctx.ω Ktilde hKh s x))) * star (Q p x)) =
        (∑ y : Path, Q p y * weightedJointVec ctx.ω Ktilde hKh s y) *
          star (∑ x : Path, Q p x * weightedJointVec ctx.ω Ktilde hKh s x) := by
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hFactor, Complex.star_def, Complex.mul_conj]
  have hSumRe :
      (∑ s : Bool × Path,
          ∑ p : Path, Complex.normSq ((Q *ᵥ weightedJointVec ctx.ω Ktilde hKh s) p)) = 0 := by
    have hEq : (Q * ctx.ω.matrix * Qᴴ).trace =
        ∑ s : Bool × Path, ∑ p : Path,
          (Complex.normSq ((Q *ᵥ weightedJointVec ctx.ω Ktilde hKh s) p) : ℂ) := by
      conv_lhs => rw [omega_eq_sum_weightedJointVec ctx.ω Ktilde hKh hKsq hComm]
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun s _ => hTerm s
    have hRe := congrArg Complex.re hEq
    rw [hTrZero, Complex.re_sum] at hRe
    simp_rw [Complex.re_sum, Complex.ofReal_re] at hRe
    exact hRe.symm
  have hEachR : ∑ p : Path, Complex.normSq ((Q *ᵥ weightedJointVec ctx.ω Ktilde hKh r) p) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _).mp hSumRe r (Finset.mem_univ r)
  have hQw0 : Q *ᵥ weightedJointVec ctx.ω Ktilde hKh r = 0 := by
    ext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp
      hEachR p (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp hp
  have hSub : weightedJointVec ctx.ω Ktilde hKh r - P *ᵥ weightedJointVec ctx.ω Ktilde hKh r = 0 := by
    simpa only [Q, Matrix.sub_mulVec, Matrix.one_mulVec] using hQw0
  exact (sub_eq_zero.mp hSub).symm

/-- Raw terminal Kraus output vector `⟨k| T (w_r ⊗ z) ∈ ℂ⁴` for eigenindex `r : Bool × Path` and
output label `k : Label B`. -/
def krausOutVec (ctx : QuantumContext B) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (z : Label B → ℂ) (r : Bool × Path) (k : Label B) : Path → ℂ :=
  fun p => ∑ i : Label B, z i * (matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r) p

/-- **Reached-Order Kraus Packet Vanishing (Valid for Singular `ω`, Arbitrary `|B|`):**
Whenever `z` is supported in reached-sign sector `s ∈ {1, -1}` (`∀ i, f i ≠ s → z i = 0`), every
terminal Kraus column with `physicalSign k.1 ≠ s * boolSign r.1` vanishes identically! -/
theorem krausOutVec_eq_zero_of_ne_reachedSign (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0)
    (r : Bool × Path) (k : Label B) (hNe : physicalSign k.1 ≠ s * boolSign r.1) :
    krausOutVec ctx Ktilde hKh z r k = 0 := by
  let P := comparisonSupportProj ctx f Ktilde
  have hPw : P *ᵥ weightedJointVec ctx.ω Ktilde hKh r = weightedJointVec ctx.ω Ktilde hKh r :=
    comparisonSupportProj_mulVec_weightedJointVec ctx f Ktilde hKh hKsq hComm hCompare r
  have hKw : Ktilde *ᵥ weightedJointVec ctx.ω Ktilde hKh r =
      boolSign r.1 • weightedJointVec ctx.ω Ktilde hKh r :=
    Ktilde_mulVec_weightedJointVec ctx.ω Ktilde hKh hKsq r
  have hTermZero (i : Label B) :
      z i • (matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r) = 0 := by
    by_cases hfi : f i = s
    · have hEig := ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq k i
      have h1 : (matterBlock ctx.T k i * P * Ktilde) *ᵥ weightedJointVec ctx.ω Ktilde hKh r =
          (f i * physicalSign k.1) • (matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r) := by
        rw [hEig, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hPw]
      have h2 : (matterBlock ctx.T k i * P * Ktilde) *ᵥ weightedJointVec ctx.ω Ktilde hKh r =
          boolSign r.1 • (matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r) := by
        rw [← Matrix.mulVec_mulVec, hKw, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hPw]
      have hDiff : (boolSign r.1 - f i * physicalSign k.1) •
          (matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r) = 0 := by
        rw [sub_smul, ← h1, ← h2, sub_self]
      have hScalarNe : boolSign r.1 - f i * physicalSign k.1 ≠ 0 := by
        rw [hfi]
        intro hEq
        have hEq' : boolSign r.1 = s * physicalSign k.1 := sub_eq_zero.mp hEq
        apply hNe
        have hsSq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        calc
          physicalSign k.1 = (s * s) * physicalSign k.1 := by rw [hsSq, one_mul]
          _ = s * (s * physicalSign k.1) := by ring
          _ = s * boolSign r.1 := by rw [hEq']
      have hMv0 : matterBlock ctx.T k i *ᵥ weightedJointVec ctx.ω Ktilde hKh r = 0 :=
        (smul_eq_zero.mp hDiff).resolve_left hScalarNe
      rw [hMv0, smul_zero]
    · rw [hz i hfi, zero_smul]
  ext p
  simp only [krausOutVec, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun (hTermZero i) p

/-- Index set of active reached-order Kraus columns for sign sector `s ∈ {1, -1}`:
`physicalSign k.1 = s * boolSign r.1`. -/
def PacketIdx (B : Type) (s : ℂ) :=
  { rk : (Bool × Path) × Label B // physicalSign rk.2.1 = s * boolSign rk.1.1 }

instance instFintypePacketIdx (s : ℂ) : Fintype (PacketIdx B s) :=
  Subtype.fintype _

instance instDecidableEqPacketIdx (s : ℂ) : DecidableEq (PacketIdx B s) :=
  Subtype.instDecidableEq

/-- Bob-row reached-order Kraus packet matrix `G_b(z) : CMatrix Qubit (PacketIdx B s)` (`b = 0, 1`). -/
def krausPacketG (ctx : QuantumContext B) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (s : ℂ) (z : Label B → ℂ) (b : Qubit) : CMatrix Qubit (PacketIdx B s) :=
  fun a idx => krausOutVec ctx Ktilde hKh z idx.1.1 idx.1.2 (a, b)

/-- Fixed-size `2×2` polynomial Schur-adjugate form `det(A_0) • B_0 - N_0 * adj(A_0) * N_0ᴴ`. -/
def schurAdjForm (A B N : QMat) : QMat :=
  Matrix.det A • B - N * Matrix.adjugate A * Nᴴ

/-- Reached-order Kraus packet Schur-adjugate matrix `F_s(z)` at exact `η = 11/1000`
(`A_0 = G_0 G_0ᴴ + (11/1000) I_2`, `B_0 = G_1 G_1ᴴ + (11/1000) I_2`, `N_0 = G_0 G_1ᴴ`). -/
def reachedOrderSchurForm (ctx : QuantumContext B) (Ktilde : Matter) (hKh : Ktilde.IsHermitian)
    (s : ℂ) (z : Label B → ℂ) : QMat :=
  let G0 := krausPacketG ctx Ktilde hKh s z 0
  let G1 := krausPacketG ctx Ktilde hKh s z 1
  schurAdjForm
    (G0 * G0ᴴ + (11 / 1000 : ℂ) • (1 : QMat))
    (G1 * G1ᴴ + (11 / 1000 : ℂ) • (1 : QMat))
    (G0 * G1ᴴ)

end ReachedOrderKrausPackets

/-! ## Section 2: Independent `2×2` Schur-Adjugate Law, Contraction+Residual Law,
B-First PT Identity, Quantifier-Swap Duality & Direct Exit-3 Bridge -/

section SchurAdjugateAndDuality

/-- Positive-definiteness of `G * Gᴴ + (η : ℂ) • 1` for any `η > 0` and any finite column index `ι`. -/
theorem gram_add_pos_smul_one_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : CMatrix Qubit ι) {η : ℝ} (hη : 0 < η) :
    (G * Gᴴ + (η : ℂ) • (1 : QMat)).PosDef := by
  have hH : (G * Gᴴ + (η : ℂ) • (1 : QMat)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have hQuad : star x ⬝ᵥ ((G * Gᴴ + (η : ℂ) • (1 : QMat)) *ᵥ x) =
      (∑ j : ι, (Complex.normSq ((Gᴴ *ᵥ x) j) : ℂ)) +
        (η : ℂ) * (∑ a : Qubit, (Complex.normSq (x a) : ℂ)) := by
    have hGG : G * Gᴴ = (Gᴴ)ᴴ * Gᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [Matrix.add_mulVec, dotProduct_add, hGG, star_dot_conjTranspose_mul_self_mulVec Gᴴ x,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dot_self_eq_sum_normSq x]
  rw [hQuad, Complex.lt_def]
  have hRePos : 0 < (∑ j : ι, Complex.normSq ((Gᴴ *ᵥ x) j)) +
      η * (∑ a : Qubit, Complex.normSq (x a)) := by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Qubit, x a₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    have hSum1 : 0 ≤ ∑ j : ι, Complex.normSq ((Gᴴ *ᵥ x) j) :=
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hSum2 : 0 < ∑ a : Qubit, Complex.normSq (x a) :=
      lt_of_lt_of_le (Complex.normSq_pos.mpr ha₀)
        (Finset.single_le_sum (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ a₀))
    nlinarith
  refine ⟨?_, ?_⟩
  · simpa [Complex.add_re, Complex.mul_re, Complex.re_sum] using hRePos
  · simp [Complex.add_im, Complex.mul_im, Complex.im_sum]

/-- Determinant of a `PosDef` `2×2` complex matrix is real and strictly positive. -/
private lemma posDef_det_real_pos (A : QMat) (hA : A.PosDef) :
    0 < (Matrix.det A).re ∧ (Matrix.det A).im = 0 := by
  have hEq : Matrix.det A = ((hA.isHermitian.eigenvalues 0 * hA.isHermitian.eigenvalues 1 : ℝ) : ℂ) := by
    have h1 : Matrix.det A = ∏ i : Qubit, (hA.isHermitian.eigenvalues i : ℂ) := by
      simpa using hA.isHermitian.det_eq_prod_eigenvalues
    rw [h1, Fin.prod_univ_two, Complex.ofReal_mul]
  rw [hEq]
  exact ⟨mul_pos (hA.eigenvalues_pos 0) (hA.eigenvalues_pos 1), rfl⟩

private lemma adjugate_conjTranspose_eq_self (A : QMat) (hA : A.IsHermitian) :
    (Matrix.adjugate A)ᴴ = Matrix.adjugate A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two]
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 1) 1
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 0) 1
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 1) 0
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 0) 0

/-- **INDEPENDENT `2×2` BLOCK SCHUR-ADJUGATE LAW (`block2x2_posSemidef_iff_schurAdj`):**
For ANY `A, B, N : QMat` with `A.PosDef` and `B.IsHermitian`,
`Matrix.fromBlocks A Nᴴ N B ⪰ 0 ↔ det(A) • B - N * adj(A) * Nᴴ ⪰ 0`!
Proved via exact invertible block-triangular congruence using `A * adj(A) = det(A) • 1`
(ZERO matrix inverses, ZERO square roots!). -/
theorem block2x2_posSemidef_iff_schurAdj (A B N : QMat) (hA : A.PosDef) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A Nᴴ N B).PosSemidef ↔ (schurAdjForm A B N).PosSemidef := by
  let d : ℂ := Matrix.det A
  obtain ⟨hdRePos, hdIm0⟩ := posDef_det_real_pos A hA
  have hdNe : d ≠ 0 := by
    intro h0
    change Matrix.det A = 0 at h0
    rw [h0, Complex.zero_re] at hdRePos
    exact lt_irrefl 0 hdRePos
  have hdStar : star d = d := by
    apply Complex.ext
    · simp
    · change -d.im = d.im
      have hIm : d.im = 0 := hdIm0
      linarith
  have hdInvPos : 0 < (d⁻¹).re ∧ (d⁻¹).im = 0 := by
    have hdEq : d = (d.re : ℂ) := Complex.ext rfl hdIm0
    rw [hdEq, ← Complex.ofReal_inv]
    exact ⟨inv_pos.mpr hdRePos, by simp⟩
  have hAdjH : (Matrix.adjugate A)ᴴ = Matrix.adjugate A :=
    adjugate_conjTranspose_eq_self A hA.isHermitian
  let K : QMat := d⁻¹ • (Matrix.adjugate A * Nᴴ)
  let U : CMatrix (Qubit ⊕ Qubit) (Qubit ⊕ Qubit) := Matrix.fromBlocks 1 (-K) 0 1
  let Uinv : CMatrix (Qubit ⊕ Qubit) (Qubit ⊕ Qubit) := Matrix.fromBlocks 1 K 0 1
  have hUinv : U * Uinv = 1 ∧ Uinv * U = 1 := by
    constructor <;>
      simp [U, Uinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hAK : A * K = Nᴴ := by
    dsimp only [K]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, smul_smul]
    change (d⁻¹ * d) • Nᴴ = Nᴴ
    rw [inv_mul_cancel₀ hdNe, one_smul]
  have hKA : Kᴴ * A = N := by
    have h := congrArg Matrix.conjTranspose hAK
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq] at h
    exact h
  have hNK : N * K = d⁻¹ • (N * Matrix.adjugate A * Nᴴ) := by
    simp only [K, Matrix.mul_smul, Matrix.mul_assoc]
  have hCong : Uᴴ * Matrix.fromBlocks A Nᴴ N B * U =
      Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N) := by
    have hUH : Uᴴ = Matrix.fromBlocks 1 0 (-Kᴴ) 1 := by
      simp [U, Matrix.fromBlocks_conjTranspose]
    have hStep1 : Matrix.fromBlocks A Nᴴ N B * U =
        Matrix.fromBlocks A 0 N (B - N * K) := by
      simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
        Matrix.mul_neg, hAK, add_neg_cancel, sub_eq_add_neg, add_comm]
    rw [Matrix.mul_assoc, hStep1, hUH]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_zero, Matrix.neg_mul, hKA, neg_add_cancel]
    congr 1
    rw [hNK, schurAdjForm, smul_sub, smul_smul]
    change B - d⁻¹ • (N * Matrix.adjugate A * Nᴴ) =
      (d⁻¹ * d) • B - d⁻¹ • (N * Matrix.adjugate A * Nᴴ)
    rw [inv_mul_cancel₀ hdNe, one_smul]
  have hCongBack : Uinvᴴ * Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N) * Uinv =
      Matrix.fromBlocks A Nᴴ N B := by
    calc
      Uinvᴴ * Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N) * Uinv
          = Uinvᴴ * (Uᴴ * Matrix.fromBlocks A Nᴴ N B * U) * Uinv := by rw [hCong]
      _ = (U * Uinv)ᴴ * Matrix.fromBlocks A Nᴴ N B * (U * Uinv) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks A Nᴴ N B := by
            rw [hUinv.1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hSchurH : (schurAdjForm A B N).IsHermitian := by
    rw [Matrix.IsHermitian, schurAdjForm, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hdStar, hB.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAdjH, Matrix.mul_assoc]
  have hScaleIff : (d⁻¹ • schurAdjForm A B N).PosSemidef ↔ (schurAdjForm A B N).PosSemidef := by
    have hdInvEq : d⁻¹ = ((d⁻¹).re : ℂ) := Complex.ext rfl hdInvPos.2
    have hdEq : d = (d.re : ℂ) := Complex.ext rfl hdIm0
    constructor
    · intro hPos
      have h1 : (d.re : ℝ) • (d⁻¹ • schurAdjForm A B N) = schurAdjForm A B N := by
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← hdEq, ← mul_assoc, mul_inv_cancel₀ hdNe, one_mul]
      rw [← h1]
      exact hPos.smul hdRePos.le
    · intro hPos
      have h1 : d⁻¹ • schurAdjForm A B N = (d⁻¹).re • schurAdjForm A B N := by
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← hdInvEq]
      rw [h1]
      exact hPos.smul hdInvPos.1.le
  constructor
  · intro hBlk
    have hDiag : (Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N)).PosSemidef := by
      rw [← hCong]
      exact hBlk.conjTranspose_mul_mul_same U
    rw [← hScaleIff]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hDiag ⊢
    refine ⟨?_, fun y => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, hdStar, hSchurH.eq]
    · have h0 := hDiag.2 (Sum.elim 0 y)
      have hDot : star (Sum.elim 0 y) ⬝ᵥ
          (Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N) *ᵥ Sum.elim 0 y) =
          star y ⬝ᵥ ((d⁻¹ • schurAdjForm A B N) *ᵥ y) := by
        rw [Matrix.fromBlocks_mulVec]
        have hInl : (Sum.elim (0 : Qubit → ℂ) y) ∘ Sum.inl = 0 := rfl
        have hInr : (Sum.elim (0 : Qubit → ℂ) y) ∘ Sum.inr = y := rfl
        rw [hInl, hInr]
        simp [dotProduct, Fintype.sum_sum_type]
      rwa [hDot] at h0
  · intro hF
    have hF' : (d⁻¹ • schurAdjForm A B N).PosSemidef := hScaleIff.mpr hF
    have hDiag : (Matrix.fromBlocks A 0 0 (d⁻¹ • schurAdjForm A B N)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
          hA.isHermitian.eq, hF'.isHermitian.eq]
      · let x : Qubit → ℂ := v ∘ Sum.inl
        let y : Qubit → ℂ := v ∘ Sum.inr
        have hv : v = Sum.elim x y := by ext s; cases s <;> rfl
        rw [hv, Matrix.fromBlocks_mulVec]
        have hInl : (Sum.elim x y) ∘ Sum.inl = x := rfl
        have hInr : (Sum.elim x y) ∘ Sum.inr = y := rfl
        rw [hInl, hInr]
        have hSplit : star (Sum.elim x y) ⬝ᵥ
            Sum.elim (A *ᵥ x + 0 *ᵥ y) (0 *ᵥ x + (d⁻¹ • schurAdjForm A B N) *ᵥ y) =
            (star x ⬝ᵥ (A *ᵥ x)) + (star y ⬝ᵥ ((d⁻¹ • schurAdjForm A B N) *ᵥ y)) := by
          simp [dotProduct, Fintype.sum_sum_type]
        rw [hSplit]
        exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 x)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hF').2 y)
    rw [← hCongBack]
    exact hDiag.conjTranspose_mul_mul_same Uinv

/-- Elementary complex AM-GM / Cauchy–Schwarz helper:
for any `u, v : α → ℂ`, `0 ≤ ∑_i ‖u_i‖² + ∑_i ‖v_i‖² + 2 * Re(u† v)`. -/
private lemma normSq_add_normSq_add_two_re_dot_nonneg {α : Type*} [Fintype α] (u v : α → ℂ) :
    0 ≤ (∑ i : α, Complex.normSq (u i)) + (∑ i : α, Complex.normSq (v i)) +
      2 * (star u ⬝ᵥ v).re := by
  have hSum : 0 ≤ ∑ i : α, Complex.normSq (u i + v i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hEq : (∑ i : α, Complex.normSq (u i + v i)) =
      (∑ i : α, Complex.normSq (u i)) + (∑ i : α, Complex.normSq (v i)) +
        2 * (star u ⬝ᵥ v).re := by
    simp only [dotProduct]
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Pi.star_apply,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- **INDEPENDENT CONTRACTION + RESIDUAL SCHUR POSITIVITY LAW
(`block2x2_posSemidef_of_contraction_plus_residual`):**
For ANY finite `ι`, `G_0, G_1 : CMatrix Qubit ι`, `η > 0`, `C : CMatrix ι ι`, `E : QMat`:
if `1 - Cᴴ C ⪰ 0` (`‖C‖ ≤ 1`), `η² • 1 - Eᴴ E ⪰ 0` (`‖E‖ ≤ η`), and
`(G_0 * G_1ᴴ)ᴴ = G_0 * C * G_1ᴴ + E`, then
`Matrix.fromBlocks (G_0 * G_0ᴴ + η • 1) (G_0 * G_1ᴴ)ᴴ (G_0 * G_1ᴴ) (G_1 * G_1ᴴ + η • 1)` is `PosSemidef`! -/
theorem block2x2_posSemidef_of_contraction_plus_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G0 G1 : CMatrix Qubit ι) {η : ℝ} (hη : 0 < η)
    (C : CMatrix ι ι) (E : QMat)
    (hC : ((1 : CMatrix ι ι) - Cᴴ * C).PosSemidef)
    (hE : (((η * η : ℝ) : ℂ) • (1 : QMat) - Eᴴ * E).PosSemidef)
    (hSplit : (G0 * G1ᴴ)ᴴ = G0 * C * G1ᴴ + E) :
    (Matrix.fromBlocks
        (G0 * G0ᴴ + (η : ℂ) • (1 : QMat))
        (G0 * G1ᴴ)ᴴ
        (G0 * G1ᴴ)
        (G1 * G1ᴴ + (η : ℂ) • (1 : QMat))).PosSemidef := by
  let A : QMat := G0 * G0ᴴ + (η : ℂ) • (1 : QMat)
  let B : QMat := G1 * G1ᴴ + (η : ℂ) • (1 : QMat)
  let N : QMat := G0 * G1ᴴ
  have hAH : A.IsHermitian := (gram_add_pos_smul_one_posDef G0 hη).isHermitian
  have hBH : B.IsHermitian := (gram_add_pos_smul_one_posDef G1 hη).isHermitian
  have hBlkH : (Matrix.fromBlocks A Nᴴ N B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
      hAH.eq, hBH.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBlkH, fun v => ?_⟩
  let x : Qubit → ℂ := v ∘ Sum.inl
  let y : Qubit → ℂ := v ∘ Sum.inr
  have hv : v = Sum.elim x y := by ext s; cases s <;> rfl
  have hCnorm : ∑ j : ι, Complex.normSq ((C *ᵥ (G1ᴴ *ᵥ y)) j) ≤
      ∑ j : ι, Complex.normSq ((G1ᴴ *ᵥ y) j) := by
    have h0 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (G1ᴴ *ᵥ y))).1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      star_dot_self_eq_sum_normSq (G1ᴴ *ᵥ y),
      star_dot_conjTranspose_mul_self_mulVec C (G1ᴴ *ᵥ y),
      Complex.sub_re, Complex.re_sum, Complex.re_sum] at h0
    simp_rw [Complex.ofReal_re] at h0
    linarith
  have hEnorm : ∑ a : Qubit, Complex.normSq ((E *ᵥ y) a) ≤
      (η * η) * ∑ a : Qubit, Complex.normSq (y a) := by
    have h0 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hE).2 y)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_dot_self_eq_sum_normSq y, star_dot_conjTranspose_mul_self_mulVec E y,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, Complex.re_sum] at h0
    simp_rw [Complex.ofReal_re] at h0
    linarith
  have hIm0 : (star v ⬝ᵥ (Matrix.fromBlocks A Nᴴ N B *ᵥ v)).im = 0 := by
    have hConj : star (star v ⬝ᵥ (Matrix.fromBlocks A Nᴴ N B *ᵥ v)) =
        star v ⬝ᵥ (Matrix.fromBlocks A Nᴴ N B *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hE := congrFun (congrFun hBlkH.eq p) q
      simp only [Matrix.conjTranspose_apply] at hE
      rw [hE]; ring
    have hI := congrArg Complex.im hConj
    simp only [Complex.star_def, Complex.conj_im] at hI
    linarith
  have hExpand : star v ⬝ᵥ (Matrix.fromBlocks A Nᴴ N B *ᵥ v) =
      (star x ⬝ᵥ (A *ᵥ x)) + (star y ⬝ᵥ (B *ᵥ y)) +
        (star x ⬝ᵥ (Nᴴ *ᵥ y)) + (star y ⬝ᵥ (N *ᵥ x)) := by
    rw [hv, Matrix.fromBlocks_mulVec]
    have hInl : (Sum.elim x y) ∘ Sum.inl = x := rfl
    have hInr : (Sum.elim x y) ∘ Sum.inr = y := rfl
    rw [hInl, hInr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.star_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hCrossConj : star (star x ⬝ᵥ (Nᴴ *ᵥ y)) = star y ⬝ᵥ (N *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hReCross : ((star x ⬝ᵥ (Nᴴ *ᵥ y)) + (star y ⬝ᵥ (N *ᵥ x))).re =
      2 * (star x ⬝ᵥ (Nᴴ *ᵥ y)).re := by
    rw [← hCrossConj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hReA : (star x ⬝ᵥ (A *ᵥ x)).re =
      (∑ j : ι, Complex.normSq ((G0ᴴ *ᵥ x) j)) + η * (∑ a : Qubit, Complex.normSq (x a)) := by
    have hEqA : G0 * G0ᴴ = (G0ᴴ)ᴴ * G0ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    dsimp only [A]
    rw [Matrix.add_mulVec, dotProduct_add, hEqA, star_dot_conjTranspose_mul_self_mulVec G0ᴴ x,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dot_self_eq_sum_normSq x, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
  have hReB : (star y ⬝ᵥ (B *ᵥ y)).re =
      (∑ j : ι, Complex.normSq ((G1ᴴ *ᵥ y) j)) + η * (∑ a : Qubit, Complex.normSq (y a)) := by
    have hEqB : G1 * G1ᴴ = (G1ᴴ)ᴴ * G1ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    dsimp only [B]
    rw [Matrix.add_mulVec, dotProduct_add, hEqB, star_dot_conjTranspose_mul_self_mulVec G1ᴴ y,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dot_self_eq_sum_normSq y, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
  have hSplitDot : star x ⬝ᵥ (Nᴴ *ᵥ y) =
      (star (G0ᴴ *ᵥ x) ⬝ᵥ (C *ᵥ (G1ᴴ *ᵥ y))) + (star x ⬝ᵥ (E *ᵥ y)) := by
    change star x ⬝ᵥ ((G0 * G1ᴴ)ᴴ *ᵥ y) = _
    rw [hSplit, Matrix.add_mulVec, dotProduct_add]
    congr 1
    let w : ι → ℂ := C *ᵥ (G1ᴴ *ᵥ y)
    have hVec : (G0 * C * G1ᴴ) *ᵥ y = G0 *ᵥ w := by
      simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hVec]
    calc
      star x ⬝ᵥ (G0 *ᵥ w)
          = ∑ a : Qubit, star (x a) * ∑ j : ι, G0 a j * w j := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      _ = ∑ j : ι, (∑ a : Qubit, star (x a) * (G0 a j * w j)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ j : ι, star ((G0ᴴ *ᵥ x) j) * w j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                star_mul', star_star, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
      _ = star (G0ᴴ *ᵥ x) ⬝ᵥ w := rfl
  have hBound1 := normSq_add_normSq_add_two_re_dot_nonneg (G0ᴴ *ᵥ x) (C *ᵥ (G1ᴴ *ᵥ y))
  have hBound2 := normSq_add_normSq_add_two_re_dot_nonneg ((η : ℂ) • x) (E *ᵥ y)
  have hNormScaledX : ∑ a : Qubit, Complex.normSq (((η : ℂ) • x) a) =
      (η * η) * ∑ a : Qubit, Complex.normSq (x a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  have hDotScaledX : (star ((η : ℂ) • x) ⬝ᵥ (E *ᵥ y)).re = η * (star x ⬝ᵥ (E *ᵥ y)).re := by
    have h1 : star ((η : ℂ) • x) = (η : ℂ) • star x := by
      ext a
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [h1, smul_dotProduct, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hNormScaledX, hDotScaledX] at hBound2
  have hBound2Div : 0 ≤ η * (∑ a : Qubit, Complex.normSq (x a)) +
      η * (∑ a : Qubit, Complex.normSq (y a)) + 2 * (star x ⬝ᵥ (E *ᵥ y)).re := by
    have hMul : 0 ≤ η * (η * (∑ a : Qubit, Complex.normSq (x a)) +
        η * (∑ a : Qubit, Complex.normSq (y a)) + 2 * (star x ⬝ᵥ (E *ᵥ y)).re) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hMul hη
  have hReNN : 0 ≤ (star v ⬝ᵥ (Matrix.fromBlocks A Nᴴ N B *ᵥ v)).re := by
    rw [hExpand, add_assoc ((star x ⬝ᵥ (A *ᵥ x)) + (star y ⬝ᵥ (B *ᵥ y))),
      Complex.add_re, Complex.add_re, hReA, hReB, hReCross, hSplitDot, Complex.add_re]
    linarith
  exact Complex.le_def.mpr ⟨hReNN, hIm0.symm⟩

/-- Index equivalence between B-first block index `Qubit ⊕ Qubit` (`inl a ↦ (a, 0)`, `inr a ↦ (a, 1)`)
and `Path = Qubit × Qubit`. -/
def bFirstEquiv : Qubit ⊕ Qubit ≃ Path where
  toFun s := match s with
    | Sum.inl a => (a, 0)
    | Sum.inr a => (a, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv s := by cases s <;> simp
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases b <;> simp

/-- Reindexing of a `4×4` matter matrix to B-first `2×2` block form. -/
def bFirstPermute (M : Matter) : CMatrix (Qubit ⊕ Qubit) (Qubit ⊕ Qubit) :=
  M.submatrix bFirstEquiv bFirstEquiv

lemma bFirstPermute_posSemidef_iff (M : Matter) :
    (bFirstPermute M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    have hEq : M = (bFirstPermute M).submatrix bFirstEquiv.symm bFirstEquiv.symm := by
      ext p q; simp [bFirstPermute]
    rw [hEq]
    exact h.submatrix bFirstEquiv.symm
  · intro h
    exact h.submatrix bFirstEquiv

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Exact `4×4` B-First Partial-Transpose Block Identity (Arbitrary Finite Nonempty `B`,
Valid for Singular `ω`):**
For every sector vector `z` (`∀ i, f i ≠ s → z i = 0`),
`bFirstPermute (terminalPT ctx (z zᴴ) + (11/1000) • 1) = Matrix.fromBlocks A_0 N_0ᴴ N_0 B_0`! -/
theorem bFirstPermute_terminalPT_rankOne_add_margin_eq_fromBlocks (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0) :
    let G0 := krausPacketG ctx Ktilde hKh s z 0
    let G1 := krausPacketG ctx Ktilde hKh s z 1
    bFirstPermute (terminalPT ctx (Matrix.vecMulVec z (star z)) + (11 / 1000 : ℂ) • (1 : Matter)) =
      Matrix.fromBlocks
        (G0 * G0ᴴ + (11 / 1000 : ℂ) • (1 : QMat))
        (G0 * G1ᴴ)ᴴ
        (G0 * G1ᴴ)
        (G1 * G1ᴴ + (11 / 1000 : ℂ) • (1 : QMat)) := by
  dsimp only
  have hTM (p q : Path) :
      terminalMatter ctx (Matrix.vecMulVec z (star z)) p q =
        ∑ r : Bool × Path, ∑ k : Label B,
          krausOutVec ctx Ktilde hKh z r k p * star (krausOutVec ctx Ktilde hKh z r k q) := by
    have hEntry (k : Label B) :
        (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z)) * ctx.Tᴴ) (p, k) (q, k) =
          ∑ r : Bool × Path,
            krausOutVec ctx Ktilde hKh z r k p * star (krausOutVec ctx Ktilde hKh z r k q) := by
      have hProd : ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z) =
          ∑ r : Bool × Path,
            Matrix.vecMulVec (fun x : Whole (Label B) => weightedJointVec ctx.ω Ktilde hKh r x.1 * z x.2)
              (star (fun x : Whole (Label B) => weightedJointVec ctx.ω Ktilde hKh r x.1 * z x.2)) := by
        rw [omega_eq_sum_weightedJointVec ctx.ω Ktilde hKh hKsq hComm]
        ext ⟨p1, i1⟩ ⟨p2, i2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hProd, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      let ψ : Whole (Label B) → ℂ := fun x => weightedJointVec ctx.ω Ktilde hKh r x.1 * z x.2
      have hRank1 : (ctx.T * Matrix.vecMulVec ψ (star ψ) * ctx.Tᴴ) (p, k) (q, k) =
          (ctx.T *ᵥ ψ) (p, k) * star ((ctx.T *ᵥ ψ) (q, k)) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hOut (t : Path) : (ctx.T *ᵥ ψ) (t, k) = krausOutVec ctx Ktilde hKh z r k t := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp only [ψ, krausOutVec, matterBlock, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p' _ => by ring
      rw [hRank1, hOut p, hOut q]
    unfold terminalMatter partialTraceRight
    simp_rw [hEntry]
    rw [Finset.sum_comm]
  have hBlockEq (b1 b2 a1 a2 : Qubit) :
      terminalMatter ctx (Matrix.vecMulVec z (star z)) (a1, b1) (a2, b2) =
        (krausPacketG ctx Ktilde hKh s z b1 * (krausPacketG ctx Ktilde hKh s z b2)ᴴ) a1 a2 := by
    rw [hTM (a1, b1) (a2, b2)]
    have hProdSum :
        (∑ r : Bool × Path, ∑ k : Label B,
            krausOutVec ctx Ktilde hKh z r k (a1, b1) *
              star (krausOutVec ctx Ktilde hKh z r k (a2, b2))) =
        ∑ rk : (Bool × Path) × Label B,
            krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a1, b1) *
              star (krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a2, b2)) :=
      (Fintype.sum_prod_type (fun rk : (Bool × Path) × Label B =>
        krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a1, b1) *
          star (krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a2, b2)))).symm
    rw [hProdSum]
    have hFilter :
        (∑ rk : (Bool × Path) × Label B,
            krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a1, b1) *
              star (krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a2, b2))) =
        ∑ rk ∈ Finset.univ.filter (fun rk : (Bool × Path) × Label B =>
              physicalSign rk.2.1 = s * boolSign rk.1.1),
            krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a1, b1) *
              star (krausOutVec ctx Ktilde hKh z rk.1 rk.2 (a2, b2)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun rk _ => ?_
      by_cases hEq : physicalSign rk.2.1 = s * boolSign rk.1.1
      · simp [hEq]
      · simp only [if_neg hEq]
        have h0 := krausOutVec_eq_zero_of_ne_reachedSign ctx f hf Ktilde hKh hKsq hComm hCompare
          s hs z hz rk.1 rk.2 hEq
        simp [h0]
    rw [hFilter]
    simp only [Matrix.mul_apply, krausPacketG, Matrix.conjTranspose_apply]
    refine Finset.sum_bij (fun rk hrk => ⟨rk, (Finset.mem_filter.mp hrk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun idx _ => ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩, rfl⟩)
      (fun _ _ => rfl)
  ext s1 s2
  cases s1 with
  | inl a1 =>
    cases s2 with
    | inl a2 =>
      simp only [bFirstPermute, bFirstEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₁, terminalPT, Classification.partialTranspose]
      rw [hBlockEq 0 0 a1 a2]
      by_cases h : a1 = a2 <;> simp [h]
    | inr a2 =>
      simp only [bFirstPermute, bFirstEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.fromBlocks_apply₁₂, terminalPT, Classification.partialTranspose]
      have hNe : ((a1, (0 : Qubit)) : Path) ≠ (a2, (1 : Qubit)) := by
        intro hEq; have h2 := congrArg Prod.snd hEq; simp at h2
      rw [if_neg hNe, mul_zero, add_zero, hBlockEq 1 0 a1 a2,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  | inr a1 =>
    cases s2 with
    | inl a2 =>
      simp only [bFirstPermute, bFirstEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.fromBlocks_apply₂₁, terminalPT, Classification.partialTranspose]
      have hNe : ((a1, (1 : Qubit)) : Path) ≠ (a2, (0 : Qubit)) := by
        intro hEq; have h2 := congrArg Prod.snd hEq; simp at h2
      rw [if_neg hNe, mul_zero, add_zero, hBlockEq 0 1 a1 a2]
    | inr a2 =>
      simp only [bFirstPermute, bFirstEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.fromBlocks_apply₂₂, terminalPT, Classification.partialTranspose]
      rw [hBlockEq 1 1 a1 a2]
      by_cases h : a1 = a2 <;> simp [h]

/-- **Exact Schur-Form Equivalence for a Single Reached-Sector Vector `z`:**
`(terminalPT ctx (z zᴴ) + (11/1000) • 1).PosSemidef ↔ (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef`! -/
theorem terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0) :
    (terminalPT ctx (Matrix.vecMulVec z (star z)) + (11 / 1000 : ℂ) • (1 : Matter)).PosSemidef ↔
      (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  rw [← bFirstPermute_posSemidef_iff,
    bFirstPermute_terminalPT_rankOne_add_margin_eq_fromBlocks ctx f hf Ktilde hKh hKsq hComm
      hCompare s hs z hz]
  have hη : (0 : ℝ) < (11 / 1000 : ℝ) := by norm_num
  have hA : (krausPacketG ctx Ktilde hKh s z 0 * (krausPacketG ctx Ktilde hKh s z 0)ᴴ +
      (11 / 1000 : ℂ) • (1 : QMat)).PosDef := by
    simpa only [show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num] using
      gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 0) hη
  have hB : (krausPacketG ctx Ktilde hKh s z 1 * (krausPacketG ctx Ktilde hKh s z 1)ᴴ +
      (11 / 1000 : ℂ) • (1 : QMat)).IsHermitian := by
    simpa only [show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num] using
      (gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 1) hη).isHermitian
  exact block2x2_posSemidef_iff_schurAdj _ _ _ hA hB

/-- **EXACT QUANTIFIER-SWAP DUALITY (`shiftedMarginPencilSector ↔ reachedOrderSchurForm`):**
For every reached sign sector `s ∈ {1, -1}` (arbitrary finite nonempty bus `B`, faithful OR
singular `ω`, real OR complex `H`), `shiftedMarginPencilSector ctx H f s v` is PSD for every unit
matter vector `v` **IF AND ONLY IF** `reachedOrderSchurForm ctx Ktilde hKh s z` is PSD for every
unit mediator vector `z` supported in sector `s`! -/
theorem shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef
    (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        (shiftedMarginPencilSector ctx H f s v).PosSemidef) ↔
      (∀ z : Label B → ℂ, (∀ i : Label B, f i ≠ s → z i = 0) →
        (∑ i : Label B, star (z i) * z i = 1) →
        (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef) := by
  have hQuadEq (v : Path → ℂ) (hv : ∑ p : Path, star (v p) * v p = 1)
      (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0)
      (hzUnit : ∑ i : Label B, star (z i) * z i = 1) :
      let zs : {i : Label B // f i = s} → ℂ := fun i => z i.1
      star zs ⬝ᵥ (shiftedMarginPencilSector ctx H f s v *ᵥ zs) =
        star v ⬝ᵥ ((terminalPT ctx (Matrix.vecMulVec z (star z)) +
          (11 / 1000 : ℂ) • (1 : Matter)) *ᵥ v) := by
    dsimp only
    have hSec : star (fun i : {i : Label B // f i = s} => z i.1) ⬝ᵥ
          (shiftedMarginPencilSector ctx H f s v *ᵥ fun i => z i.1) =
        star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, shiftedMarginPencilSector,
        Matrix.submatrix_apply, Finset.mul_sum]
      symm
      calc
        (∑ i : Label B, ∑ j : Label B, star (z i) * (shiftedMarginPencil ctx H v i j * z j))
            = ∑ i ∈ Finset.univ.filter (fun i : Label B => f i = s),
                ∑ j ∈ Finset.univ.filter (fun j : Label B => f j = s),
                  star (z i) * (shiftedMarginPencil ctx H v i j * z j) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : f i = s
              · rw [if_pos hi, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hj : f j = s
                · simp [hj]
                · simp [hj, hz j hj]
              · rw [if_neg hi]
                exact Finset.sum_eq_zero fun j _ => by simp [hz i hi]
        _ = ∑ i : {i : Label B // f i = s}, ∑ j : {i : Label B // f i = s},
              star (z i.1) * (shiftedMarginPencil ctx H v i.1 j.1 * z j.1) := by
              refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                fun i _ => ?_
              refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                (fun _ _ => rfl)
    rw [hSec, shiftedMarginPencil, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hzz : star z ⬝ᵥ z = 1 := by simpa [dotProduct, Pi.star_apply] using hzUnit
    have hvv : star v ⬝ᵥ v = 1 := by simpa [dotProduct, Pi.star_apply] using hv
    rw [hzz, hvv, mul_one, ctx_strict_quadForm_terminalPT_rankOne ctx H hH hd hn hk z v, add_comm]
  constructor
  · intro hAllV z hz hzUnit
    rw [← terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm ctx f hf Ktilde hKh
      hKsq hComm hCompare s hs z hz]
    have hTPH : (terminalPT ctx (Matrix.vecMulVec z (star z)) + (11 / 1000 : ℂ) • (1 : Matter)).IsHermitian := by
      have hB := bFirstPermute_terminalPT_rankOne_add_margin_eq_fromBlocks ctx f hf Ktilde hKh hKsq
        hComm hCompare s hs z hz
      have hη : (0 : ℝ) < (11 / 1000 : ℝ) := by norm_num
      have hA := (gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 0) hη).isHermitian
      have hB1 := (gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 1) hη).isHermitian
      have hBlkH : (bFirstPermute (terminalPT ctx (Matrix.vecMulVec z (star z)) +
          (11 / 1000 : ℂ) • (1 : Matter))).IsHermitian := by
        rw [hB, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        simpa only [show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num] using
          congrArg₂ (fun X Y => Matrix.fromBlocks X _ _ Y) hA.eq hB1.eq
      rw [Matrix.IsHermitian]
      ext p q
      have h0 := congrFun (congrFun hBlkH.eq (bFirstEquiv.symm p)) (bFirstEquiv.symm q)
      simpa [bFirstPermute, Matrix.conjTranspose_apply] using h0
    rw [posSemidef_iff_unit_dotProduct_mulVec _ hTPH]
    intro v hv
    rw [← hQuadEq v hv z hz hzUnit]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hAllV v hv)).2 (fun i => z i.1)
  · intro hAllZ v hv
    have hSecH : (shiftedMarginPencilSector ctx H f s v).IsHermitian :=
      (shiftedMarginPencil_isHermitian ctx H hH v).submatrix Subtype.val
    rw [posSemidef_iff_unit_dotProduct_mulVec _ hSecH]
    intro zs hzsUnit
    let z : Label B → ℂ := fun i => if h : f i = s then zs ⟨i, h⟩ else 0
    have hzSupp : ∀ i : Label B, f i ≠ s → z i = 0 := fun i hi => by simp [z, hi]
    have hzUnit : ∑ i : Label B, star (z i) * z i = 1 := by
      rw [← hzsUnit]
      calc
        (∑ i : Label B, star (z i) * z i)
            = ∑ i ∈ Finset.univ.filter (fun i : Label B => f i = s), star (z i) * z i := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : f i = s <;> simp [z, hi]
        _ = ∑ i : {i : Label B // f i = s}, star (zs i) * zs i := by
              refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                fun i hi => by simp [z, (Finset.mem_filter.mp hi).2]
    have hZeq : (fun i : {i : Label B // f i = s} => z i.1) = zs := by
      ext i; simp [z, i.2]
    have hQuad := hQuadEq v hv z hzSupp hzUnit
    rw [hZeq] at hQuad
    rw [hQuad]
    have hTPPos := (terminalPT_rankOne_add_margin_posSemidef_iff_reachedOrderSchurForm ctx f hf
      Ktilde hKh hKsq hComm hCompare s hs z hzSupp).mpr (hAllZ z hzSupp hzUnit)
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hTPPos).2 v

/-- **Contraction + `11/1000`-Residual Sufficient Criterion for `reachedOrderSchurForm`:** -/
theorem reachedOrderSchurForm_posSemidef_of_contraction_plus_residual (ctx : QuantumContext B)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (s : ℂ) (z : Label B → ℂ)
    (C : CMatrix (PacketIdx B s) (PacketIdx B s)) (E : QMat)
    (hC : ((1 : CMatrix (PacketIdx B s) (PacketIdx B s)) - Cᴴ * C).PosSemidef)
    (hE : ((((11 / 1000 : ℝ) * (11 / 1000 : ℝ) : ℝ) : ℂ) • (1 : QMat) - Eᴴ * E).PosSemidef)
    (hSplit : (krausPacketG ctx Ktilde hKh s z 0 * (krausPacketG ctx Ktilde hKh s z 1)ᴴ)ᴴ =
      krausPacketG ctx Ktilde hKh s z 0 * C * (krausPacketG ctx Ktilde hKh s z 1)ᴴ + E) :
    (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  have hη : (0 : ℝ) < (11 / 1000 : ℝ) := by norm_num
  have hBlk := block2x2_posSemidef_of_contraction_plus_residual
    (krausPacketG ctx Ktilde hKh s z 0) (krausPacketG ctx Ktilde hKh s z 1) hη C E hC hE hSplit
  have hA := gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 0) hη
  have hB := (gram_add_pos_smul_one_posDef (krausPacketG ctx Ktilde hKh s z 1) hη).isHermitian
  have hSchur := (block2x2_posSemidef_iff_schurAdj _ _ _ hA hB).mp hBlk
  simpa only [reachedOrderSchurForm, show ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) by norm_num]
    using hSchur

/-- **Direct Exit-3 Model Bridge (`reachedOrderSchurForm ⪰ 0 → ¬ thresholdCompatible`):**
Bridges reached-order Kraus Schur-adjugate positivity directly into frozen
`quantum_model_strict_b2_r2_ii_orbitSep_not_gie` (Exit 3) at exact `1/100, 1/1000`! -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_reachedOrderSchurForm
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hSchur :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ∀ s : ℂ, (s = 1 ∨ s = -1) →
          ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
            (∑ i, star (z i) * z i = 1) →
            (reachedOrderSchurForm ctx d.Ktilde d.hKh s z).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_model_strict_b2_r2_ii_orbitSep_not_gie kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  refine Or.inr (Or.inr (Or.inl fun v hv => ?_))
  have h1 := (shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef
    ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare 1 (Or.inl rfl)).mpr
    (hSchur rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
      1 (Or.inl rfl))
  have h2 := (shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef
    ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare (-1) (Or.inr rfl)).mpr
    (hSchur rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
      (-1) (Or.inr rfl))
  exact ⟨h1 v hv, h2 v hv⟩

end SchurAdjugateAndDuality

/-! ## Section 3: Unconditional Direct `False` Closures (Scalar-`K` Two-Sign-Active `H`,
Flat Rank-2, Product-Unitary `T†` & 2-Bus Product-Unitary) & Unified Master
`r2_ii_reached_sector_schur_or_signed_defect` -/

section UnconditionalDirectFalseClosures

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Block Annihilation under Scalar `K` on `supp(ω)` (`T_{r, i} ω = 0` outside reached sector):**
Whenever `Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix` (`ε ∈ {1, -1}`), every terminal arm block
`matterBlock ctx.T r i * ctx.ω.matrix` vanishes whenever `f i ≠ ε * physicalSign r.1`! -/
theorem matterBlock_mul_omega_eq_zero_of_ne_scalar_K (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (r i : Label B) (hNe : f i ≠ ε * physicalSign r.1) :
    matterBlock ctx.T r i * ctx.ω.matrix = 0 := by
  let P := comparisonSupportProj ctx f Ktilde
  have hPωP : P * ctx.ω.matrix * P = ctx.ω.matrix :=
    (ctx_omega_mem_comparisonPPTCone ctx f Ktilde hComm hCompare).1.2.2.1
  have hPω : P * ctx.ω.matrix = ctx.ω.matrix := by
    calc
      P * ctx.ω.matrix = P * (P * ctx.ω.matrix * P) := by rw [hPωP]
      _ = (P * P) * ctx.ω.matrix * P := by simp only [Matrix.mul_assoc]
      _ = P * ctx.ω.matrix * P := by rw [comparisonSupportProj_idem ctx f Ktilde]
      _ = ctx.ω.matrix := hPωP
  have hEig := ctx_comparison_support_arm_eigen ctx f hf Ktilde hKh hKsq r i
  have h1 : (matterBlock ctx.T r i * P * Ktilde) * ctx.ω.matrix =
      (f i * physicalSign r.1) • (matterBlock ctx.T r i * ctx.ω.matrix) := by
    rw [hEig, Matrix.smul_mul, Matrix.mul_assoc, hPω]
  have h2 : (matterBlock ctx.T r i * P * Ktilde) * ctx.ω.matrix =
      ε • (matterBlock ctx.T r i * ctx.ω.matrix) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hScalar, Matrix.mul_smul, Matrix.mul_smul, hPω]
  have hDiff : (ε - f i * physicalSign r.1) • (matterBlock ctx.T r i * ctx.ω.matrix) = 0 := by
    rw [sub_smul, ← h2, ← h1, sub_self]
  have hScalarNe : ε - f i * physicalSign r.1 ≠ 0 := by
    intro h0
    have hEq : ε = f i * physicalSign r.1 := sub_eq_zero.mp h0
    apply hNe
    have hSsq : physicalSign r.1 * physicalSign r.1 = 1 := by
      rcases r with ⟨ra, rb⟩; fin_cases ra <;> simp [physicalSign]
    calc
      f i = f i * (physicalSign r.1 * physicalSign r.1) := by rw [hSsq, mul_one]
      _ = (f i * physicalSign r.1) * physicalSign r.1 := by ring
      _ = ε * physicalSign r.1 := by rw [← hEq]
  exact (smul_eq_zero.mp hDiff).resolve_left hScalarNe

/-- Entrywise formula `compressedEffect ctx.ω.matrix ctx.T r j i = Tr(T_{r, i} ω T_{r, j}ᴴ)`. -/
private lemma compressedEffect_entry_eq_trace_matterBlock (ctx : QuantumContext B)
    (r i j : Label B) :
    compressedEffect ctx.ω.matrix ctx.T r j i =
      (matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ).trace := by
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
        · intro l _ hlr; simp [Matrix.kroneckerMap_apply, Ne.symm hlr]
        · simp
      · intro t _ hts
        exact Finset.sum_eq_zero fun l _ => by simp [Matrix.kroneckerMap_apply, hts]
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
    simp_rw [hSum]; rfl
  have hLHS : compressedEffect ctx.ω.matrix ctx.T r j i =
      (ctx.ω.matrix * ((matterBlock ctx.T r j)ᴴ * matterBlock ctx.T r i)).trace := by
    change ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = _
    simp_rw [hEntry]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hLHS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]

/-- Under scalar `K` on `supp(ω)`, every terminal population effect `compressedEffect ω T r`
is strictly supported on the SINGLE sign sector `{i : f i = ε * physicalSign r.1}`! -/
theorem compressedEffect_entry_eq_zero_of_ne_scalar_K (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (r i j : Label B) (hNe : f i ≠ ε * physicalSign r.1 ∨ f j ≠ ε * physicalSign r.1) :
    compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
  rw [compressedEffect_entry_eq_trace_matterBlock]
  rcases hNe with hi | hj
  · rw [matterBlock_mul_omega_eq_zero_of_ne_scalar_K ctx f hf Ktilde hKh hKsq hComm hCompare
      ε hScalar r i hi, Matrix.zero_mul, Matrix.trace_zero]
  · have hZero : ctx.ω.matrix * (matterBlock ctx.T r j)ᴴ = 0 := by
      have h0 := congrArg Matrix.conjTranspose
        (matterBlock_mul_omega_eq_zero_of_ne_scalar_K ctx f hf Ktilde hKh hKsq hComm hCompare
          ε hScalar r j hj)
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
        ctx.ω.positive.isHermitian.eq] using h0
    rw [Matrix.mul_assoc, hZero, Matrix.mul_zero, Matrix.trace_zero]

/-- Under scalar `K` on `supp(ω)`, the trace pairing of `compressedEffect ω T r` with the
OPPOSITE sign-sector block `embedSectorPhase H f s` (`s ≠ ε * physicalSign r.1`) vanishes! -/
theorem trace_compressedEffect_mul_embedSectorPhase_eq_zero_of_opp (ctx : QuantumContext B)
    (H : BusMat B) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (r : Label B) (s : ℂ) (hOpp : s ≠ ε * physicalSign r.1) :
    (compressedEffect ctx.ω.matrix ctx.T r * embedSectorPhase H f s).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedSectorPhase]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases hSec : f i = s ∧ f j = s
  · rw [if_pos hSec]
    have hNe : f i ≠ ε * physicalSign r.1 := by rw [hSec.1]; exact hOpp
    rw [compressedEffect_entry_eq_zero_of_ne_scalar_K ctx f hf Ktilde hKh hKsq hComm hCompare
      ε hScalar r i j (Or.inl hNe), zero_mul]
  · simp [hSec]

/-- **UNCONDITIONAL DIRECT `False` CLOSURE — SCALAR `K` ON `supp(ω)` WITH TWO-SIGN-ACTIVE `H`
(ARBITRARY FINITE NONEMPTY BUS `|B|`, ARBITRARY WORD LENGTH, ZERO `hOrbitSepExit`, ZERO CLOCKS!):**
If `Ktilde * ω = ε • ω` (`ε ∈ {±1}`) and BOTH sign sectors of `H` are nonzero
(`sectorH H f 1 ≠ 0 ∧ sectorH H f (-1) ≠ 0`), then `X_0 := Tr(H_-²) H_+ - Tr(H_+²) H_- ∈ Ker_T`
forces `H ∈ Ker_T`, yielding `(H * H).trace = 0`, contradicting `H ≠ 0`! -/
theorem ctx_strict_b2_false_of_scalar_K_two_sign_active_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hPosActive : sectorH H f 1 ≠ 0) (hNegActive : sectorH H f (-1) ≠ 0) :
    False := by
  have hDecouple : ∀ i j : Label B, f i ≠ f j → H i j = 0 :=
    ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare
  let Hp : BusMat B := embedSectorPhase H f 1
  let Hm : BusMat B := embedSectorPhase H f (-1)
  have hHpH : Hp.IsHermitian := embedSectorPhase_isHermitian hH f 1
  have hHmH : Hm.IsHermitian := embedSectorPhase_isHermitian hH f (-1)
  have hHpNe : Hp ≠ 0 := embedSectorPhase_ne_zero_of_sectorH_ne_zero hPosActive
  have hHmNe : Hm ≠ 0 := embedSectorPhase_ne_zero_of_sectorH_ne_zero hNegActive
  have hTrHpNe : (Hp * Hp).trace ≠ 0 := trace_mul_self_ne_zero_of_isHermitian_ne_zero hHpH hHpNe
  have hTrHmNe : (Hm * Hm).trace ≠ 0 := trace_mul_self_ne_zero_of_isHermitian_ne_zero hHmH hHmNe
  have hHsplit : H = Hp + Hm := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.add_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    rcases hf i with hi | hi <;> rcases hf j with hj | hj
    · simp [hi, hj, h1n]
    · have h0 : H i j = 0 := hDecouple i j (by rw [hi, hj]; exact h1n)
      simp [hi, hj, h0]
    · have h0 : H i j = 0 := hDecouple i j (by rw [hi, hj]; exact hn1)
      simp [hi, hj, h0]
    · simp [hi, hj, hn1]
  have hOrthPM : Hp * Hm = 0 := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.mul_apply, Matrix.zero_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hf k with hk0 | hk0 <;> simp [hk0, h1n, hn1]
  have hOrthMP : Hm * Hp = 0 := by
    ext i j
    simp only [Hp, Hm, embedSectorPhase, Matrix.mul_apply, Matrix.zero_apply]
    have h1n : (1 : ℂ) ≠ -1 := by norm_num
    have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hf k with hk0 | hk0 <;> simp [hk0, h1n, hn1]
  let X0 : BusMat B := (Hm * Hm).trace • Hp - (Hp * Hp).trace • Hm
  have hX0Diag : ∀ i : Label B, X0 i i = 0 := by
    intro i
    simp only [X0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Hp, Hm, embedSectorPhase]
    by_cases h1 : f i = 1 <;> by_cases h2 : f i = -1 <;> simp [h1, h2, hd i]
  have hX0Tr : (H * X0).trace = 0 := by
    rw [hHsplit]
    dsimp only [X0]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, hOrthPM, hOrthMP, smul_zero, smul_zero, add_zero, zero_add,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  have hX0Ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X0 := (hk X0).mpr ⟨hX0Diag, hX0Tr⟩
  have hHPop (r : Label B) : (compressedEffect ctx.ω.matrix ctx.T r * H).trace = 0 := by
    have hX0r : (compressedEffect ctx.ω.matrix ctx.T r * X0).trace = 0 := hX0Ker.1 r
    have hSign : ε * physicalSign r.1 = 1 ∨ ε * physicalSign r.1 = -1 := by
      rcases hε with rfl | rfl <;> rcases r with ⟨ra, rb⟩ <;> fin_cases ra <;>
        simp [physicalSign]
    rw [hHsplit, Matrix.mul_add, Matrix.trace_add]
    rcases hSign with hPosSign | hNegSign
    · have hHm0 : (compressedEffect ctx.ω.matrix ctx.T r * Hm).trace = 0 :=
        trace_compressedEffect_mul_embedSectorPhase_eq_zero_of_opp ctx H f hf Ktilde hKh hKsq
          hComm hCompare ε hScalar r (-1) (by rw [hPosSign]; norm_num)
      dsimp only [X0] at hX0r
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hHm0, mul_zero, sub_zero] at hX0r
      have hHp0 : (compressedEffect ctx.ω.matrix ctx.T r * Hp).trace = 0 :=
        (mul_eq_zero.mp hX0r).resolve_left hTrHmNe
      rw [hHp0, hHm0, add_zero]
    · have hHp0 : (compressedEffect ctx.ω.matrix ctx.T r * Hp).trace = 0 :=
        trace_compressedEffect_mul_embedSectorPhase_eq_zero_of_opp ctx H f hf Ktilde hKh hKsq
          hComm hCompare ε hScalar r 1 (by rw [hNegSign]; norm_num)
      dsimp only [X0] at hX0r
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hHp0, mul_zero, zero_sub, neg_eq_zero] at hX0r
      have hHm0 : (compressedEffect ctx.ω.matrix ctx.T r * Hm).trace = 0 :=
        (mul_eq_zero.mp hX0r).resolve_left hTrHpNe
      rw [hHp0, hHm0, add_zero]
  have hHOrd (c : Qubit) : (orderProj (B := B) c * H).trace = 0 := by
    simp only [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    exact Finset.sum_eq_zero fun i _ => by simp [hd i]
  have hHKer : InQuantumShadowKernel ctx.ω.matrix ctx.T H := ⟨hHPop, hHOrd⟩
  have hTrH0 : (H * H).trace = 0 := ((hk H).mp hHKer).2
  exact trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn hTrH0

/-- **Arbitrary-`|B|` Single-Sector Forcing under Scalar `K` on `supp(ω)`:**
Under scalar `K` on `supp(ω)` (in particular for EVERY flat rank-2 / equal-weight orthonormal
preparation across ALL finite nonempty `|B|`), `H` MUST be supported in a single reached sign
sector: `sectorH H f 1 = 0 ∨ sectorH H f (-1) = 0`! -/
theorem ctx_strict_b2_scalar_K_single_sector_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hScalar : Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) :
    sectorH H f 1 = 0 ∨ sectorH H f (-1) = 0 := by
  by_contra hBoth
  push_neg at hBoth
  exact ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx H hH hd hn hk f hf Ktilde hKh hKsq
    hComm hCompare ε hε hScalar hBoth.1 hBoth.2

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL `11/1000` EXCLUSION — SCALAR `K` WITH TWO-SIGN-ACTIVE `H`
(ZERO `hOrbitSepExit`, ZERO `hStrictII_data`, ARBITRARY FINITE NONEMPTY `|B|`):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_scalar_K_two_sign_active_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hScalarTwoSign : ∀ d : StrictIIContextData ctx,
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) ∧
      sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  obtain ⟨⟨ε, hε, hScalar⟩, hPosActive, hNegActive⟩ := hScalarTwoSign d
  exact (ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx d.H d.hH d.hd d.hn d.hk d.f d.hf
    d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hScalar hPosActive hNegActive).elim

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL `11/1000` EXCLUSION — FLAT RANK-2 / EQUAL-WEIGHT
ORTHONORMAL PREPARATION WITH TWO-SIGN-ACTIVE `H` ACROSS ARBITRARY FINITE NONEMPTY `|B|`
(ZERO `hOrbitSepExit`, ZERO `hStrictII_data`):**
Uses `ctx_flat_rank_two_comparison_uniform_all_bus` (`ComponentsClose.lean:2006`) to derive scalar
`K` on `supp(ω)` automatically from `ω * ω = (1/2) • ω`! -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_flat_rank2_two_sign_active_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (hTwoSign : ∀ d : StrictIIContextData ctx,
      sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  obtain ⟨hPosActive, hNegActive⟩ := hTwoSign d
  have hSq : d.Ktilde * d.Ktilde * ctx.ω.matrix = ctx.ω.matrix := by
    rw [d.hKsq, Matrix.one_mul]
  have hUnif := ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat d.Ktilde d.f d.hKh
    d.hComm hSq d.hCompare hNotB1
  rcases hUnif with hPos | hNeg
  · exact (ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx d.H d.hH d.hd d.hn d.hk d.f d.hf
      d.Ktilde d.hKh d.hKsq d.hComm d.hCompare 1 (Or.inl rfl) (by simpa using hPos)
      hPosActive hNegActive).elim
  · exact (ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx d.H d.hH d.hd d.hn d.hk d.f d.hf
      d.Ktilde d.hKh d.hKsq d.hComm d.hCompare (-1) (Or.inr rfl) (by simpa using hNeg)
      hPosActive hNegActive).elim

/-- **UNCONDITIONAL DIRECT `False` CLOSURE — PRODUCT-UNITARY `T = U_matter ⊗ₖ V_bus` WITH NO
SAME-ORDER `H` EDGES (ARBITRARY FINITE NONEMPTY `|B|`, ARBITRARY RANK `ω`, ARBITRARY `U_matter`,
ZERO `hOrbitSepExit`, ZERO CLOCK ASSUMPTIONS!):**
Applies `ctx.hAnn` at `W = ctx.Tᴴ` (`∈ ctx.G`) to same-order matrix units `E_{r₁, r₀} ∈ Ker_T`,
combining with reached comparison `Z_ord V = c V diag(f)` to prove `V_bus` is monomial, hence
every `compressedEffect ω T r` is diagonal, forcing `H ∈ Ker_T` and contradicting `H ≠ 0`! -/
theorem ctx_strict_b2_false_of_product_unitary_no_same_order_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (U_m : Matter) (V_b : BusMat B)
    (hUm : U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1)
    (hVb : V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1)
    (hTprod : ctx.T = U_m ⊗ₖ V_b)
    (hNoSameOrder : ∀ i j : Label B, i.1 = j.1 → H i j = 0) :
    False := by
  let Zord : BusMat B := Matrix.diagonal (fun r : Label B => physicalSign r.1)
  have hRefEq : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ (V_bᴴ * Zord * V_b) := by
    have hOutEq : outputOrderSign (M := Label B) Prod.fst = (1 : Matter) ⊗ₖ Zord := by
      ext ⟨p1, r1⟩ ⟨p2, r2⟩
      simp only [outputOrderSign, Zord, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hp : p1 = p2 <;> by_cases hr : r1 = r2
      · subst hp; subst hr; rcases r1 with ⟨ra, rb⟩; fin_cases ra <;> simp [physicalSign]
      · simp [hp, hr]
      · simp [hp, hr]
      · simp [hp, hr]
    unfold reachedOrderReflection
    rw [hTprod, hOutEq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUm.1]
  have hCmpProd : ctx.ω.matrix ⊗ₖ (V_bᴴ * Zord * V_b) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have h := hCompare
    rw [hRefEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h
    exact h
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Path, ctx.ω.matrix p₀ p₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    have hTr0 : ctx.ω.matrix.trace = 0 := Finset.sum_eq_zero fun p _ => hall p
    rw [ctx.ω.trace_one] at hTr0
    exact one_ne_zero hTr0
  let c : ℂ := (Ktilde * ctx.ω.matrix) p₀ p₀ / ctx.ω.matrix p₀ p₀
  have hVZV : V_bᴴ * Zord * V_b = c • Matrix.diagonal f := by
    ext i j
    have hEntry := congrFun (congrFun hCmpProd (p₀, i)) (p₀, j)
    simp only [Matrix.kroneckerMap_apply] at hEntry
    simp only [Matrix.smul_apply, smul_eq_mul, c]
    field_simp [hp₀]
    linear_combination hEntry
  have hZV : Zord * V_b = c • (V_b * Matrix.diagonal f) := by
    calc
      Zord * V_b = (V_b * V_bᴴ) * Zord * V_b := by rw [hVb.2, Matrix.one_mul]
      _ = V_b * (V_bᴴ * Zord * V_b) := by simp only [Matrix.mul_assoc]
      _ = V_b * (c • Matrix.diagonal f) := by rw [hVZV]
      _ = c • (V_b * Matrix.diagonal f) := Matrix.mul_smul _ _ _
  have hSameOrderCol (i r₀ r₁ : Label B) (h0 : V_b r₀ i ≠ 0) (h1 : V_b r₁ i ≠ 0) :
      r₀.1 = r₁.1 := by
    have hRow (r : Label B) : physicalSign r.1 * V_b r i = (c * f i) * V_b r i := by
      have h := congrFun (congrFun hZV r) i
      simp only [Zord, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal] at h
      linear_combination h
    have hS0 : physicalSign r₀.1 = c * f i := mul_right_cancel₀ h0 (hRow r₀)
    have hS1 : physicalSign r₁.1 = c * f i := mul_right_cancel₀ h1 (hRow r₁)
    have hEq : physicalSign r₀.1 = physicalSign r₁.1 := hS0.trans hS1.symm
    rcases r₀ with ⟨a0, b0⟩; rcases r₁ with ⟨a1, b1⟩
    fin_cases a0 <;> fin_cases a1 <;> simp [physicalSign] at hEq ⊢
    · norm_num at hEq
    · norm_num at hEq
  have hColAtMostOne (i r₀ r₁ : Label B) (h0 : V_b r₀ i ≠ 0) (h1 : V_b r₁ i ≠ 0) :
      r₀ = r₁ := by
    by_contra hNe
    have hOrdEq : r₀.1 = r₁.1 := hSameOrderCol i r₀ r₁ h0 h1
    let X : BusMat B := Matrix.single r₁ r₀ (1 : ℂ)
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hk X).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.single_apply]
        have hNot : ¬ (r₁ = k ∧ r₀ = k) := fun ⟨ha, hb⟩ => hNe (hb.trans ha.symm)
        simp [hNot]
      · rw [show X = Matrix.single r₁ r₀ (1 : ℂ) from rfl, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul]
        exact hNoSameOrder r₀ r₁ hOrdEq
    have hAnnPop := (ctx.hAnn ctx.Tᴴ (ctx.hG_adj ctx.T ctx.hT_mem) X hXKer).2 i
    rw [show X = Matrix.single r₁ r₀ (1 : ℂ) from rfl, Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul] at hAnnPop
    have hEff : compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ = V_b r₀ i * star (V_b r₁ i) := by
      have hMid : ctx.Tᴴᴴ * ((1 : Matter) ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ =
          (1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ) := by
        rw [Matrix.conjTranspose_conjTranspose, hTprod, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUm.2]
      have hLHS : compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ =
          ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
            ((1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ)) (q, r₀) (p, r₁) := by
        change ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
            (ctx.Tᴴᴴ * ((1 : Matter) ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ) (q, r₀) (p, r₁) = _
        rw [hMid]
      rw [hLHS]
      have hProd :
          (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
              ((1 : Matter) ⊗ₖ (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ)) (q, r₀) (p, r₁)) =
          ctx.ω.matrix.trace * (V_b * Matrix.single i i (1 : ℂ) * V_bᴴ) r₀ r₁ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · simp
      rw [hProd, ctx.ω.trace_one, one_mul]
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · simp
      · intro k _ hki
        have hSum0 : (∑ x : Label B, V_b r₀ x * if i = x ∧ i = k then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [Ne.symm hki]
        rw [hSum0, zero_mul]
      · simp
    rw [hEff] at hAnnPop
    rcases mul_eq_zero.mp hAnnPop with h0z | hSt
    · exact h0 h0z
    · exact h1 (star_eq_zero.mp hSt)
  have hColExists (i : Label B) : ∃ r : Label B, V_b r i ≠ 0 := by
    by_contra hall; push_neg at hall
    have h1 := congrFun (congrFun hVb.1 i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply] at h1
    have h0 : (∑ r : Label B, star (V_b r i) * V_b r i) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [hall r]
    rw [h0] at h1; exact zero_ne_one h1
  choose φ hφ using hColExists
  have hColUnique (i r : Label B) (hr : V_b r i ≠ 0) : r = φ i :=
    hColAtMostOne i r (φ i) hr (hφ i)
  have hφInj : Function.Injective φ := by
    intro i j hij
    by_contra hNe
    have h0 := congrFun (congrFun hVb.1 i) j
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hNe, Matrix.conjTranspose_apply] at h0
    rw [Finset.sum_eq_single (φ i)] at h0
    · rw [hij] at h0
      rcases mul_eq_zero.mp h0 with hA | hB
      · exact hφ i (by rw [hij]; exact star_eq_zero.mp hA)
      · exact hφ j hB
    · intro r _ hr
      have hZero : V_b r i = 0 := by by_contra hNz; exact hr (hColUnique i r hNz)
      simp [hZero]
    · simp
  have hRowAtMostOne (r i j : Label B) (hi : V_b r i ≠ 0) (hj : V_b r j ≠ 0) : i = j := by
    have h1 : r = φ i := hColUnique i r hi
    have h2 : r = φ j := hColUnique j r hj
    exact hφInj (h1.symm.trans h2)
  have hEffDiag (r i j : Label B) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
    rw [compressedEffect_entry_eq_trace_matterBlock]
    have hBlk (k : Label B) : matterBlock ctx.T r k = V_b r k • U_m := by
      ext p q; simp [matterBlock, hTprod, Matrix.kroneckerMap_apply, mul_comm]
    rw [hBlk i, hBlk j, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    by_cases hi : V_b r i = 0
    · simp [hi]
    · have hj : V_b r j = 0 := by by_contra hNz; exact hij (hRowAtMostOne r i j hi hNz)
      simp [hj]
  have hHKer : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hd i]
      · rw [hEffDiag r i j hij, zero_mul]
    · simp only [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
      exact Finset.sum_eq_zero fun i _ => by simp [hd i]
  exact trace_mul_self_ne_zero_of_isHermitian_ne_zero hH hn ((hk H).mp hHKer).2

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL `11/1000` EXCLUSION — PRODUCT UNITARY WITH NO
SAME-ORDER `H` EDGES (ARBITRARY FINITE NONEMPTY `|B|`, ANY `ω`, ANY `U_m`, ZERO `hOrbitSepExit`,
ZERO `hStrictII_data`):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_product_unitary_no_same_order_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (U_m : Matter) (V_b : BusMat (Fin rest))
    (hUm : U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1)
    (hVb : V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1)
    (hTprod : ctx.T = U_m ⊗ₖ V_b)
    (hNoSameOrder : ∀ d : StrictIIContextData ctx,
      ∀ i j : Label (Fin rest), i.1 = j.1 → d.H i j = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  exact (ctx_strict_b2_false_of_product_unitary_no_same_order_H ctx d.H d.hH d.hd d.hn d.hk d.f
    d.Ktilde d.hCompare U_m V_b hUm hVb hTprod (hNoSameOrder d)).elim

/-- **STANDALONE UNCONDITIONAL 2-BUS MODEL-LEVEL `11/1000` EXCLUSION — ALL PRODUCT UNITARIES
`T = U_matter ⊗ₖ V_bus` (ANY RANK `ω`, ANY `U_matter`, ANY `V_bus`, ZERO `hOrbitSepExit`,
ZERO `hStrictII_data`, ZERO `hNoSameOrder`!):**
Automatically discharges `hNoSameOrder` on `Fin 2` from frozen `strict_b2_ii_two_bus_phase_submatching`
(`HeadlineShadowGQuantumB2NativeR2IICloseAll.lean:83`)! -/
theorem quantum_model_strict_b2_r2_ii_two_bus_not_gie_of_product_unitary
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (U_m : Matter) (V_b : BusMat (Fin 2))
    (hUm : U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1)
    (hVb : V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1)
    (hTprod : ctx.T = U_m ⊗ₖ V_b) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  obtain ⟨_, hSub⟩ := strict_b2_ii_two_bus_phase_submatching kappa m hB hG hBg e hOrder ctx hω hT
    d.H d.hH d.hd d.hn d.hk
  have hNoSameOrder : ∀ i j : Label (Fin 2), i.1 = j.1 → d.H i j = 0 := by
    intro i j hij
    by_contra hNe
    obtain ⟨t, _, hCase⟩ := (hSub i j).mp hNe
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hij
  exact (ctx_strict_b2_false_of_product_unitary_no_same_order_H ctx d.H d.hH d.hd d.hn d.hk d.f
    d.Ktilde d.hCompare U_m V_b hUm hVb hTprod hNoSameOrder).elim

/-- **UNIFIED TARGET DECLARATION (`r2_ii_reached_sector_schur_or_signed_defect`):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` on every
extracted strict-B2 Type-II `.quantum` model (ZERO `hStrictII_data`!) via ANY of:
1. **Reached-Order Kraus Schur-Adjugate Positivity (`F_s(z) = det(A_0) B_0 - N_0 adj(A_0) N_0ᴴ ⪰ 0`)**
   across both sign sectors `s ∈ {1, -1}` (valid for singular `ω`, bridged directly into Exit 3 of
   frozen `quantum_model_strict_b2_r2_ii_orbitSep_not_gie`),
2. **Scalar-`K` Two-Sign-Active `H` Direct `False` Closure** (`sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0`),
3. **Product-Unitary No-Same-Order-`H` `T†` Direct `False` Closure**, or
4. **Spelling-Independent `TDAlphabet` Primal-Orbit Cross-Fibre NPT Contradiction**! -/
theorem r2_ii_reached_sector_schur_or_signed_defect
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hSchurOrDefect :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          -- Exit A: Reached-order Kraus Schur form F_s(z) >= 0 in both sectors
          (∀ s : ℂ, (s = 1 ∨ s = -1) →
            ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
              (∑ i, star (z i) * z i = 1) →
              (reachedOrderSchurForm ctx d.Ktilde d.hKh s z).PosSemidef)
          ∨
          -- Exit B: Scalar K on supp(omega) with two-sign-active H (direct False!)
          ((∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) ∧
            sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0)
          ∨
          -- Exit C: Product-unitary T = U_m ⊗ V_b with no same-order H edges (direct False!)
          (∃ (U_m : Matter) (V_b : BusMat (Fin rest)),
            (U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1) ∧
            (V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1) ∧
            ctx.T = U_m ⊗ₖ V_b ∧
            (∀ i j : Label (Fin rest), i.1 = j.1 → d.H i j = 0))
          ∨
          -- Exit D: Spelling-independent TDAlphabet cross-fibre NPT contradiction (direct False!)
          (∃ k₀ : Label (Fin rest),
            (∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label (Fin rest)))),
             ∀ w ∈ coordSubspace ({k₀} : Finset (Label (Fin rest))),
               Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx)) ∧
            ¬ (Classification.partialTranspose
                (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_model_strict_b2_r2_ii_orbitSep_not_gie kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hSchurOrDefect rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx with
    hSchur | ⟨⟨ε, hε, hScal⟩, hPos, hNeg⟩ | ⟨U_m, V_b, hUm, hVb, hTprod, hNoSO⟩ | hTD
  · refine Or.inr (Or.inr (Or.inl fun v hv => ?_))
    have h1 := (shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef
      ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare 1 (Or.inl rfl)).mpr
      (hSchur 1 (Or.inl rfl))
    have h2 := (shiftedMarginPencilSector_posSemidef_all_v_iff_reachedOrderSchurForm_posSemidef
      ctx d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare (-1) (Or.inr rfl)).mpr
      (hSchur (-1) (Or.inr rfl))
    exact ⟨h1 v hv, h2 v hv⟩
  · exact (ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx d.H d.hH d.hd d.hn d.hk d.f d.hf
      d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ε hε hScal hPos hNeg).elim
  · exact (ctx_strict_b2_false_of_product_unitary_no_same_order_H ctx d.H d.hH d.hd d.hn d.hk d.f
      d.Ktilde d.hCompare U_m V_b hUm hVb hTprod hNoSO).elim
  · exact Or.inl hTD

end UnconditionalDirectFalseClosures

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
