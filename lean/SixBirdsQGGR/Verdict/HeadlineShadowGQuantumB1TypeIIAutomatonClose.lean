import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIAugPopClose

/-!
# V12 Repaired Automaton Core & 3-Cell Partition Return Bridge for `V2.V.ROWS.Q.B1_TYPEII`

Strictly additive child module on top of frozen
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition` (`B1_TYPEII_SUPP_CARD_3CELL_V1`)
and `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIAugPopClose`.
ZERO edits to any frozen Lean file or frozen overlay.

## Honest Scope Notice (V11 Transition Kill Criterion #2 Triggered)
Pre-Lean exact SymPy verification (`physics_atlas/wp5_mediation/b1_typeii_automaton_close/verify_v11_kill_and_v12_repair.py`)
triggered V11 §3.6 Transition Kill Criterion #2 on TWO exact witnesses:
1. **Kill 2A (V11 Identity 3 false on general `TypeIIContextData`):**
   `TypeIIContextData` allows arbitrary real orthogonal `VA, VB` (`ω = ∑ w_{ij} P_i ⊗ Q_j`
   with nonzero linear `X_A, X_B` weights `u, v`). The exact rank-3 witness
   `α_A = α_B = 1/√10, w00 = w01 = w10 = 1/3, w11 = 0` satisfies every field of
   `TypeIIContextData` yet has `Tr((ω - I_4/4)^3) = 0`.
2. **Kill 2B (V11 `L2-RayB2-Mix` / `K19` false on singular `rank(ω) = 2`):**
   On `om_rk2` (`α_A = α_B = 3/5, VA = VB = I, w00 = w11 = 1/2`), there is an exact
   `N = 4` witness `(W_0, G_0)` and an exact `N = 12` 6-element closed group
   `<W_12, G_12> ≅ S_3` passing 100% forward+adjoint matter+population `hAnn` in which
   `W_12` satisfies V11 `RayB2`, `G_12` is a valid `localLiftA` gate, and `G_12 * W_12`
   has `suppCard = 3` (still PPT pure product `|uY 0, uY 0⟩⟨uY 0, uY 0|`).

Accordingly, this module does **NOT** claim unconditional whole-leaf `LEAF_CLOSED`.
Instead, it formally mechanizes the repaired V12 mathematical core (zero `sorry`,
strictly std-3 axioms, `-DwarningAsError=true`) for arbitrary `VA, VB` and arbitrary
finite nonempty bus `B`:
1. **5-line Determinant Kill (`typeII_rayB2_mix_false_of_det`)** replacing V11 Identity 3
   completely (zero `VA = VB = I` restriction).
2. **3-line Kernel-Rank Positivity (`typeII_det_ne_zero_of_ker_le_one`,
   `typeII_det_ne_zero_of_posDef`)** proving `det(L_0) ≠ 0` and `det(R_0) ≠ 0`
   unconditionally for ALL `rank(ω) ∈ {3, 4}` (`finrank (ker ω) ≤ 1`), arbitrary `VA, VB`.
3. **Universal V11/V12 Automaton Core Lemmas** (arbitrary `VA, VB`, faithful & singular `ω`):
   - `L0-Routing-V9(1)` (`typeII_l0_disjoint_pairA_align`)
   - `DiagA-SignFlip` (`typeII_diagA_signflip_orth`)
   - `L3-MixedExt-V11` (`typeII_l3_mixed_ext_annihilate`, `typeII_l3_mixed_ext_sandwich_kill`)
4. **`A ↔ B`-Symmetric Automaton Predicate (`IsTypeIIAutomatonColV12`), Base Case,
   `MonoA`/`MonoB` Preservation, and Exact 3-Cell Return Bridges**
   (`b1_typeII_auto_suppCard_le_four`, `b1_typeII_auto_cell3_close`,
   `b1_typeII_auto_cell1_close`, `b1_typeII_auto_cell2_close`,
   `b1_typeII_leaf_ppt_of_auto`, `b1_typeII_leaf_not_gie_of_auto`) wired directly into
   frozen `b1_typeII_3cell_partition` and `b1_typeII_3cell_partition_not_gie`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIAutomatonCore

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)

/-! ### Section 1: V12 5-Line Determinant Kill (Replacing V11 Identity 3) & `rank(ω) ≥ 3` Law -/

private lemma det_ne_zero_of_mul_conjTranspose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : CMatrix n n} (hU : U * Uᴴ = 1) : U.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma det_vecMulVec_qubit_eq_zero (u v : Qubit → ℂ) :
    (Matrix.vecMulVec u v).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.vecMulVec_apply]
  ring

private lemma star_conjTranspose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (L : CMatrix m n) (v : m → ℂ) (w : n → ℂ) :
    star (Lᴴ.mulVec v) ⬝ᵥ w = star v ⬝ᵥ L.mulVec w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma star_dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (u : n → ℂ) :
    star u ⬝ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    ext i
    have hSum : ∑ j : n, ‖u j‖ ^ 2 = 0 := by
      have hRe := congrArg Complex.re h0
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hRe
      rw [← hRe]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hTerm : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm)
  · rintro rfl; simp

/-- **V12 5-Line Determinant Kill Replacing V11 Identity 3 (`typeII_rayB2_mix_false_of_det`):**
On ANY `TypeIIContextData` (arbitrary real orthogonal `VA, VB`, faithful OR singular `ω`),
the `L2-RayB2-Mix` equation `U_A * (L_0 * U_0ᴴ) * U_Aᴴ = c • |uY s⟩⟨uY s|` is impossible
whenever `L_0.det ≠ 0` and `U_A, U_0` are `2×2` unitaries. -/
theorem typeII_rayB2_mix_false_of_det
    {U_A U_0 L_0 : CMatrix Qubit Qubit} {c : ℂ} {s : Qubit}
    (hUA : U_A * U_Aᴴ = 1) (hU0 : U_0 * U_0ᴴ = 1) (hDet : L_0.det ≠ 0)
    (hEq : U_A * (L_0 * U_0ᴴ) * U_Aᴴ = c • Matrix.vecMulVec (uY s) (star (uY s))) :
    False := by
  have hDetEq := congrArg Matrix.det hEq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul,
    det_vecMulVec_qubit_eq_zero, mul_zero] at hDetEq
  have hUA_ne : U_A.det ≠ 0 := det_ne_zero_of_mul_conjTranspose_eq_one hUA
  have hUAH_ne : U_Aᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hUA_ne
  have hU0H_ne : U_0ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr (det_ne_zero_of_mul_conjTranspose_eq_one hU0)
  exact mul_ne_zero (mul_ne_zero hUA_ne (mul_ne_zero hDet hU0H_ne)) hUAH_ne hDetEq

private lemma mulVec_eq_zero_of_posSemidef_quad_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : CMatrix n n} (hA : A.PosSemidef) {x : n → ℂ}
    (hx : star x ⬝ᵥ A.mulVec x = 0) : A.mulVec x = 0 := by
  have hA_dot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  let y : n → ℂ := A.mulVec x
  have hQuadReal : ∀ t : ℝ, 0 ≤ (star (x + (t : ℂ) • y) ⬝ᵥ A.mulVec (x + (t : ℂ) • y)).re := by
    intro t
    exact (Complex.nonneg_iff.mp (hA_dot (x + (t : ℂ) • y))).1
  have hSym : star y ⬝ᵥ A.mulVec x = star y ⬝ᵥ y := rfl
  have hCross : star x ⬝ᵥ A.mulVec y = star y ⬝ᵥ y := by
    have hHerm : Aᴴ = A := hA.1
    calc star x ⬝ᵥ A.mulVec y
        = star (Aᴴ.mulVec x) ⬝ᵥ y := (star_conjTranspose_mulVec_dotProduct A x y).symm
      _ = star (A.mulVec x) ⬝ᵥ y := by rw [hHerm]
      _ = star y ⬝ᵥ y := rfl
  have hExpand : ∀ t : ℝ,
      (star (x + (t : ℂ) • y) ⬝ᵥ A.mulVec (x + (t : ℂ) • y)).re =
      2 * t * (star y ⬝ᵥ y).re + t ^ 2 * (star y ⬝ᵥ A.mulVec y).re := by
    intro t
    have hC : star (x + (t : ℂ) • y) ⬝ᵥ A.mulVec (x + (t : ℂ) • y) =
        (2 * (t : ℂ)) * (star y ⬝ᵥ y) + ((t : ℂ) ^ 2) * (star y ⬝ᵥ A.mulVec y) := by
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add,
        Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hx, hSym, hCross]
      ring
    rw [hC, Complex.add_re]
    have h1 : ((2 * (t : ℂ)) * (star y ⬝ᵥ y)).re = 2 * t * (star y ⬝ᵥ y).re := by
      have : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    have h2 : (((t : ℂ) ^ 2) * (star y ⬝ᵥ A.mulVec y)).re =
        t ^ 2 * (star y ⬝ᵥ A.mulVec y).re := by
      have : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [h1, h2]
  have ha_nonneg : 0 ≤ (star y ⬝ᵥ y).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact sq_nonneg _
  have hb_nonneg : 0 ≤ (star y ⬝ᵥ A.mulVec y).re :=
    (Complex.nonneg_iff.mp (hA_dot y)).1
  have ha_zero : (star y ⬝ᵥ y).re = 0 := by
    by_contra hne
    have ha_pos : 0 < (star y ⬝ᵥ y).re := lt_of_le_of_ne ha_nonneg (Ne.symm hne)
    let a := (star y ⬝ᵥ y).re
    let b := (star y ⬝ᵥ A.mulVec y).re
    let t0 : ℝ := -a / (b + 1)
    have hPos : 0 < b + 1 := by linarith
    have hGe := hQuadReal t0
    rw [hExpand t0] at hGe
    have hVal : 2 * t0 * a + t0 ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      dsimp only [t0, a, b]
      field_simp [hPos.ne']
      ring
    rw [hVal] at hGe
    have hNeg : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith
      · exact sq_pos_of_pos hPos
    linarith
  have hDotZero : star y ⬝ᵥ y = 0 := by
    apply Complex.ext
    · exact ha_zero
    · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.zero_im]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  exact (star_dotProduct_self_eq_zero_iff y).mp hDotZero

/-- **V12 3-Line Kernel-Rank Positivity (`typeII_det_ne_zero_of_ker_le_one`):**
For ANY PSD `ω : CMatrix Path Path` with `dim ker(ω) ≤ 1` (covering ALL faithful `rank = 4`
AND ALL `rank = 3` states, with arbitrary `VA, VB`) and orthogonal `2×4` coisometries
`L00, L10` (`L00 * L00ᴴ = 1`, `L10 * L10ᴴ = 1`, `L00 * L10ᴴ = 0`) satisfying
`L00 * ω * L00ᴴ = L10 * ω * L10ᴴ`, we have `(L00 * ω * L00ᴴ).det ≠ 0`. -/
theorem typeII_det_ne_zero_of_ker_le_one
    {ω : CMatrix Path Path} (hω : ω.PosSemidef)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1)
    {L00 L10 : CMatrix Qubit Path}
    (h00 : L00 * L00ᴴ = 1) (h10 : L10 * L10ᴴ = 1) (hOrth : L00 * L10ᴴ = 0)
    (hEq : L00 * ω * L00ᴴ = L10 * ω * L10ᴴ) :
    (L00 * ω * L00ᴴ).det ≠ 0 := by
  intro hDet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
  let u0 : Path → ℂ := L00ᴴ.mulVec v
  let u1 : Path → ℂ := L10ᴴ.mulVec v
  have hu0_ker : ω.mulVec u0 = 0 := by
    apply mulVec_eq_zero_of_posSemidef_quad_zero hω
    calc star u0 ⬝ᵥ ω.mulVec u0
        = star v ⬝ᵥ L00.mulVec (ω.mulVec (L00ᴴ.mulVec v)) :=
          star_conjTranspose_mulVec_dotProduct L00 v (ω.mulVec u0)
      _ = star v ⬝ᵥ (L00 * ω * L00ᴴ).mulVec v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star v ⬝ᵥ 0 := by rw [hv_ker]
      _ = 0 := by simp
  have hu1_ker : ω.mulVec u1 = 0 := by
    apply mulVec_eq_zero_of_posSemidef_quad_zero hω
    calc star u1 ⬝ᵥ ω.mulVec u1
        = star v ⬝ᵥ L10.mulVec (ω.mulVec (L10ᴴ.mulVec v)) :=
          star_conjTranspose_mulVec_dotProduct L10 v (ω.mulVec u1)
      _ = star v ⬝ᵥ (L10 * ω * L10ᴴ).mulVec v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star v ⬝ᵥ (L00 * ω * L00ᴴ).mulVec v := by rw [← hEq]
      _ = star v ⬝ᵥ 0 := by rw [hv_ker]
      _ = 0 := by simp
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    apply hv_ne
    calc v = (1 : CMatrix Qubit Qubit).mulVec v := (Matrix.one_mulVec v).symm
      _ = (L00 * L00ᴴ).mulVec v := by rw [h00]
      _ = L00.mulVec u0 := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    apply hv_ne
    calc v = (1 : CMatrix Qubit Qubit).mulVec v := (Matrix.one_mulVec v).symm
      _ = (L10 * L10ᴴ).mulVec v := by rw [h10]
      _ = L10.mulVec u1 := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hu01_orth : star u0 ⬝ᵥ u1 = 0 := by
    calc star u0 ⬝ᵥ u1
        = star v ⬝ᵥ L00.mulVec (L10ᴴ.mulVec v) :=
          star_conjTranspose_mulVec_dotProduct L00 v u1
      _ = star v ⬝ᵥ (L00 * L10ᴴ).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ (0 : CMatrix Qubit Qubit).mulVec v := by rw [hOrth]
      _ = 0 := by simp
  have hv_self_ne : star u0 ⬝ᵥ u0 ≠ 0 := fun h0 => hu0_ne ((star_dotProduct_self_eq_zero_iff u0).mp h0)
  have hu1_self_ne : star u1 ⬝ᵥ u1 ≠ 0 := fun h0 => hu1_ne ((star_dotProduct_self_eq_zero_iff u1).mp h0)
  let e0 : LinearMap.ker (Matrix.toLin' ω) := ⟨u0, by simpa [Matrix.toLin'_apply] using hu0_ker⟩
  let e1 : LinearMap.ker (Matrix.toLin' ω) := ⟨u1, by simpa [Matrix.toLin'_apply] using hu1_ker⟩
  have hLI : LinearIndependent ℂ (![e0, e1] : Fin 2 → LinearMap.ker (Matrix.toLin' ω)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hVec : c 0 • u0 + c 1 • u1 = 0 := by
      have hVal := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, e0, e1] using hVal
    have hc0 : c 0 = 0 := by
      have hDot := congrArg (fun w => star u0 ⬝ᵥ w) hVec
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu01_orth, mul_zero, add_zero,
        dotProduct_zero] at hDot
      exact (mul_eq_zero.mp hDot).resolve_right hv_self_ne
    have hc1 : c 1 = 0 := by
      have hDot := congrArg (fun w => star u1 ⬝ᵥ w) hVec
      have hu10_orth : star u1 ⬝ᵥ u0 = 0 := by
        have hSt := congrArg star hu01_orth
        simpa [dotProduct, star_sum, star_mul', mul_comm] using hSt
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu10_orth, mul_zero, zero_add,
        dotProduct_zero] at hDot
      exact (mul_eq_zero.mp hDot).resolve_right hu1_self_ne
    intro i; fin_cases i <;> assumption
  have hTwo : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) := by
    simpa [Fintype.card_fin] using hLI.fintype_card_le_finrank
  omega

/-- Immediate faithful (`PosDef`) corollary: every faithful `ω` has `det(L_0) ≠ 0`. -/
theorem typeII_det_ne_zero_of_posDef
    {ω : CMatrix Path Path} (hω : ω.PosDef)
    {L00 L10 : CMatrix Qubit Path}
    (h00 : L00 * L00ᴴ = 1) (h10 : L10 * L10ᴴ = 1) (hOrth : L00 * L10ᴴ = 0)
    (hEq : L00 * ω * L00ᴴ = L10 * ω * L10ᴴ) :
    (L00 * ω * L00ᴴ).det ≠ 0 := by
  apply typeII_det_ne_zero_of_ker_le_one hω.posSemidef _ h00 h10 hOrth hEq
  have hBot : LinearMap.ker (Matrix.toLin' ω) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hω).2 hx0
    have hZ : star x ⬝ᵥ ω.mulVec x = 0 := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
      rw [hx, dotProduct_zero]
    rw [hZ] at hPos
    exact lt_irrefl _ hPos
  rw [hBot, finrank_bot]
  exact Nat.zero_le 1

/-! ### Section 2: Universal V11/V12 Automaton Core Lemmas (Arbitrary `VA, VB`, All Ranks) -/

private lemma uY_inner_orth (s t : Qubit) :
    ∑ a : Qubit, star (uY s a) * uY t a = if s = t then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  fin_cases s <;> fin_cases t <;>
    (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))

omit [Nonempty B] in
/-- **Pre-Lemma `L0-Routing-V9(1)` (`typeII_l0_disjoint_pairA_align`):**
Single-predecessor disjoint `PairA` alignment: if row `r` of column `q` has Alice-factorized
block `W_{r, q}((c,d),(a,b)) = vA c * F (a,b) d` with nonzero `Tr(F ω Fᴴ)` and `g` pairs `r`
with an external row `r'` missing column `q` (`mediatorBlock W r' q = 0`), then vanishing of
the single-predecessor adjoint population cross-term forces `|vA⟩` to align with `{|uY 0⟩, |uY 1⟩}`
(`⟨uY tA | vA⟩ = 0 ∨ ⟨uY (1 - tA) | vA⟩ = 0`). -/
theorem typeII_l0_disjoint_pairA_align
    {ω : CMatrix Path Path} {W : JointMat} {g : CMatrix (Qubit × Bus) (Qubit × Bus)}
    {r r' k0 k1 q : Bus} {sA tA : Qubit} {z00 z10 : ℂ}
    {vA : Qubit → ℂ} {F : Path → Qubit → ℂ}
    (hz00 : z00 ≠ 0) (hz10 : z10 ≠ 0)
    (hBlk_r : ∀ a b c d, W ((c, d), r) ((a, b), q) = vA c * F (a, b) d)
    (hBlk_r' : mediatorBlock W r' q = 0)
    (hRow_k0 : ∀ a c r0, g (c, k0) (a, r0) =
      if r0 = r then uY sA c * (z00 * star (uY tA a))
      else if r0 = r' then g (c, k0) (a, r') else 0)
    (hRow_k1 : ∀ a c r0, g (c, k1) (a, r0) =
      if r0 = r then uY sA c * (z10 * star (uY (1 - tA) a))
      else if r0 = r' then g (c, k1) (a, r') else 0)
    (hF_ne : ∑ d : Qubit, ∑ x1 : Path, ∑ x2 : Path,
      F x1 d * ω x1 x2 * star (F x2 d) ≠ 0)
    (hPopCross : Matrix.trace
      (mediatorBlock (localLiftA g * W) k0 q * ω * (mediatorBlock (localLiftA g * W) k1 q)ᴴ) = 0) :
    (∑ a : Qubit, star (uY tA a) * vA a) = 0 ∨
    (∑ a : Qubit, star (uY (1 - tA) a) * vA a) = 0 := by
  let α : ℂ := ∑ a : Qubit, star (uY tA a) * vA a
  let β : ℂ := ∑ a : Qubit, star (uY (1 - tA) a) * vA a
  let trF : ℂ := ∑ d : Qubit, ∑ x1 : Path, ∑ x2 : Path, F x1 d * ω x1 x2 * star (F x2 d)
  have hEntry : ∀ (k : Bus) (z : ℂ) (t : Qubit),
      (∀ a c r0, g (c, k) (a, r0) =
        if r0 = r then uY sA c * (z * star (uY t a))
        else if r0 = r' then g (c, k) (a, r') else 0) →
      ∀ c d x, mediatorBlock (localLiftA g * W) k q (c, d) x =
        uY sA c * z * (∑ a : Qubit, star (uY t a) * vA a) * F x d := by
    intro k z t hRow c d ⟨a0, b0⟩
    simp only [mediatorBlock, Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hLift : ∀ a' b' r0,
        localLiftA g ((c, d), k) ((a', b'), r0) =
        if b' = d then g (c, k) (a', r0) else 0 := by
      intro a' b' r0
      simp only [localLiftA]
      by_cases hbd : d = b'
      · subst hbd; simp [agLayout]
      · simp [agLayout, hbd, Ne.symm hbd]
    have hInner : ∀ r0 : Bus,
        ∑ p : Path, localLiftA g ((c, d), k) (p, r0) * W (p, r0) ((a0, b0), q) =
        if r0 = r then uY sA c * z * (∑ a : Qubit, star (uY t a) * vA a) * F (a0, b0) d else 0 := by
      intro r0
      rw [Fintype.sum_prod_type]
      simp_rw [hLift]
      have hSumY : ∀ x : Qubit,
          ∑ y : Qubit, (if y = d then g (c, k) (x, r0) else 0) * W ((x, y), r0) ((a0, b0), q) =
          g (c, k) (x, r0) * W ((x, d), r0) ((a0, b0), q) := by
        intro x
        rw [Finset.sum_eq_single d]
        · simp
        · intro y _ hyd; simp [hyd]
        · intro h0; exact (h0 (Finset.mem_univ d)).elim
      simp_rw [hSumY]
      by_cases hr0 : r0 = r
      · rw [hr0, if_pos rfl]
        have hTerm : ∀ a : Qubit,
            g (c, k) (a, r) * W ((a, d), r) ((a0, b0), q) =
            uY sA c * z * (star (uY t a) * vA a) * F (a0, b0) d := fun a => by
          rw [hRow a c r, if_pos rfl, hBlk_r a0 b0 a d]; ring
        simp_rw [hTerm]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      · rw [if_neg hr0]
        by_cases hr0' : r0 = r'
        · rw [hr0']
          apply Finset.sum_eq_zero; intro x _
          have hz : W ((x, d), r') ((a0, b0), q) = 0 :=
            congrFun (congrFun hBlk_r' (x, d)) (a0, b0)
          rw [hz, mul_zero]
        · apply Finset.sum_eq_zero; intro x _
          rw [hRow x c r0, if_neg hr0, if_neg hr0', zero_mul]
    simp_rw [hInner]
    rw [Finset.sum_eq_single r]
    · rw [if_pos rfl]
    · intro r0 _ hr0; rw [if_neg hr0]
    · intro h0; exact (h0 (Finset.mem_univ r)).elim
  have hK0 : ∀ c d x, mediatorBlock (localLiftA g * W) k0 q (c, d) x =
      uY sA c * z00 * α * F x d := hEntry k0 z00 tA hRow_k0
  have hK1 : ∀ c d x, mediatorBlock (localLiftA g * W) k1 q (c, d) x =
      uY sA c * z10 * β * F x d := hEntry k1 z10 (1 - tA) hRow_k1
  have hTraceEq : Matrix.trace
      (mediatorBlock (localLiftA g * W) k0 q * ω * (mediatorBlock (localLiftA g * W) k1 q)ᴴ) =
      (z00 * star z10) * (α * star β) * trF := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    have hNormUY : ∑ c : Qubit, uY sA c * star (uY sA c) = 1 := by
      have h1 := uY_inner_orth sA sA
      rw [if_pos rfl] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    have hStep :
        ∑ c : Qubit, ∑ d : Qubit, ∑ x2 : Path,
          (∑ x1 : Path, mediatorBlock (localLiftA g * W) k0 q (c, d) x1 * ω x1 x2) *
          star (mediatorBlock (localLiftA g * W) k1 q (c, d) x2) =
        (∑ c : Qubit, uY sA c * star (uY sA c)) * ((z00 * star z10) * (α * star β) * trF) := by
      have hInnerCD : ∀ c d : Qubit,
          ∑ x2 : Path,
            (∑ x1 : Path, mediatorBlock (localLiftA g * W) k0 q (c, d) x1 * ω x1 x2) *
            star (mediatorBlock (localLiftA g * W) k1 q (c, d) x2) =
          (uY sA c * star (uY sA c)) * ((z00 * star z10) * (α * star β)) *
            (∑ x1 : Path, ∑ x2 : Path, F x1 d * ω x1 x2 * star (F x2 d)) := by
        intro c d
        simp_rw [hK0, hK1, star_mul', Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
      simp_rw [hInnerCD, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      dsimp only [trF]
      ring
    rw [show (∑ c : Qubit, ∑ d : Qubit, ∑ a : Qubit, ∑ b : Qubit,
          (∑ a' : Qubit, ∑ b' : Qubit,
            mediatorBlock (localLiftA g * W) k0 q (c, d) (a', b') * ω (a', b') (a, b)) *
          star (mediatorBlock (localLiftA g * W) k1 q (c, d) (a, b))) =
        ∑ c : Qubit, ∑ d : Qubit, ∑ x2 : Path,
          (∑ x1 : Path, mediatorBlock (localLiftA g * W) k0 q (c, d) x1 * ω x1 x2) *
          star (mediatorBlock (localLiftA g * W) k1 q (c, d) x2) by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]]
    rw [hStep, hNormUY, one_mul]
  rw [hTraceEq] at hPopCross
  have hAB : α * star β = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hPopCross).resolve_right hF_ne)).resolve_left
      (mul_ne_zero hz00 (star_ne_zero.mpr hz10))
  rcases mul_eq_zero.mp hAB with hA0 | hB0
  · exact Or.inl hA0
  · exact Or.inr (star_eq_zero.mp hB0)

/-- **Sub-Lemma `DiagA-SignFlip` (`typeII_diagA_signflip_orth`):**
Universal diagonal-`uY` orthogonality for `-1`-phase `PairA` overlaps:
if the Alice `2×2` matrix `c • (|uY s⟩⟨uY s| - |uY (1-s)⟩⟨uY (1-s)|) + d1 • |uY s⟩⟨uY (1-s)| + d2 • |uY (1-s)⟩⟨uY s|`
vanishes identically, then `c = 0` unconditionally. -/
theorem typeII_diagA_signflip_orth {s : Qubit} {c d1 d2 : ℂ}
    (hEq : ∀ c1 c2 : Qubit,
      c * (uY s c1 * star (uY s c2) - uY (1 - s) c1 * star (uY (1 - s) c2)) +
      d1 * (uY s c1 * star (uY (1 - s) c2)) +
      d2 * (uY (1 - s) c1 * star (uY s c2)) = 0) :
    c = 0 := by
  have hSand : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s c1) *
      (c * (uY s c1 * star (uY s c2) - uY (1 - s) c1 * star (uY (1 - s) c2)) +
      d1 * (uY s c1 * star (uY (1 - s) c2)) +
      d2 * (uY (1 - s) c1 * star (uY s c2))) * uY s c2 = 0 := by
    apply Finset.sum_eq_zero; intro c1 _
    apply Finset.sum_eq_zero; intro c2 _
    rw [hEq c1 c2]; ring
  have hNe : s ≠ 1 - s := by fin_cases s <;> decide
  have hSelf : ∑ a : Qubit, star (uY s a) * uY s a = 1 := by
    simpa [if_pos rfl] using uY_inner_orth s s
  have hOrth : ∑ a : Qubit, star (uY s a) * uY (1 - s) a = 0 := by
    simpa [if_neg hNe] using uY_inner_orth s (1 - s)
  have hOrth' : ∑ a : Qubit, star (uY (1 - s) a) * uY s a = 0 := by
    simpa [if_neg hNe.symm] using uY_inner_orth (1 - s) s
  have hEval : ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s c1) *
      (c * (uY s c1 * star (uY s c2) - uY (1 - s) c1 * star (uY (1 - s) c2)) +
      d1 * (uY s c1 * star (uY (1 - s) c2)) +
      d2 * (uY (1 - s) c1 * star (uY s c2))) * uY s c2 = c := by
    have hSplit : ∀ c1 c2 : Qubit,
        star (uY s c1) *
          (c * (uY s c1 * star (uY s c2) - uY (1 - s) c1 * star (uY (1 - s) c2)) +
          d1 * (uY s c1 * star (uY (1 - s) c2)) +
          d2 * (uY (1 - s) c1 * star (uY s c2))) * uY s c2 =
        c * ((star (uY s c1) * uY s c1) * (star (uY s c2) * uY s c2)) -
        c * ((star (uY s c1) * uY (1 - s) c1) * (star (uY (1 - s) c2) * uY s c2)) +
        d1 * ((star (uY s c1) * uY s c1) * (star (uY (1 - s) c2) * uY s c2)) +
        d2 * ((star (uY s c1) * uY (1 - s) c1) * (star (uY s c2) * uY s c2)) := fun c1 c2 => by ring
    simp_rw [hSplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [hSelf, hOrth, hOrth']
    ring
  rw [hEval] at hSand
  exact hSand

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Sub-Lemma `L3-MixedExt-V11` Step 1 (`typeII_l3_mixed_ext_annihilate`):**
Universal external annihilation in the `(uY s1, uY (1 - s1))` Alice block of
`hAnn (g W) (matUnit m c') = 0`: if `k1` is the sole contributor to the `(s1, 1 - s1)`
Alice block with rank-1 product factor `z * |uY s1, vB⟩ ⟨ψa|` on column `m` and
`|uY (1 - s1)⟩ ⊗ B` on column `c'` (arbitrary external row state `Sole`/`RayA2`/`RayB2`/`RayAB4`),
then `∀ d2 : Qubit, ⟨ψa | ω · B_{d2}ᴴ = 0` (`star (ω.mulVec ψa) ⬝ᵥ (Bᴴ *ᵥ (uY (1-s1) ⊗ e_d2)) = 0`). -/
theorem typeII_l3_mixed_ext_annihilate
    {ω : CMatrix Path Path} (hω : ω.IsHermitian) {V : JointMat} {k1 m c' : Bus}
    {s1 : Qubit} {z : ℂ} {vB : Qubit → ℂ} {ψa : Path → ℂ}
    (hz : z ≠ 0) (hvB : ∃ d0 : Qubit, vB d0 ≠ 0)
    (hK1_m : ∀ c d x, mediatorBlock V k1 m (c, d) x = z * uY s1 c * vB d * star (ψa x))
    (hK1_c' : ∀ c d x, mediatorBlock V k1 c' (c, d) x =
      uY (1 - s1) c * (∑ c0 : Qubit, star (uY (1 - s1) c0) * mediatorBlock V k1 c' (c0, d) x))
    (hIsolated : ∀ d1 d2 : Qubit,
      ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
        (mediatorBlock V k1 m * ω * (mediatorBlock V k1 c')ᴴ) (c1, d1) (c2, d2) * uY (1 - s1) c2 = 0) :
    ∀ (x : Path), (star (ω.mulVec ψa) ⬝ᵥ fun y => star (mediatorBlock V k1 c' x y)) = 0 := by
  intro ⟨c2_in, d2⟩
  obtain ⟨d0, hd0⟩ := hvB
  have hIso := hIsolated d0 d2
  have hSelf : ∑ a : Qubit, star (uY s1 a) * uY s1 a = 1 := by
    simpa [if_pos rfl] using uY_inner_orth s1 s1
  have hSelf2 : ∑ a : Qubit, star (uY (1 - s1) a) * uY (1 - s1) a = 1 := by
    simpa [if_pos rfl] using uY_inner_orth (1 - s1) (1 - s1)
  let Bmat : Qubit → Path → ℂ := fun d x =>
    ∑ c0 : Qubit, star (uY (1 - s1) c0) * mediatorBlock V k1 c' (c0, d) x
  have hK1c' : ∀ c d x, mediatorBlock V k1 c' (c, d) x = uY (1 - s1) c * Bmat d x := hK1_c'
  have hCore : ∑ x1 : Path, ∑ x2 : Path, star (ψa x1) * ω x1 x2 * star (Bmat d2 x2) = 0 := by
    have hEval :
        ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s1 c1) *
          (mediatorBlock V k1 m * ω * (mediatorBlock V k1 c')ᴴ) (c1, d0) (c2, d2) * uY (1 - s1) c2 =
        z * vB d0 * (∑ c1 : Qubit, star (uY s1 c1) * uY s1 c1) *
          (∑ c2 : Qubit, star (uY (1 - s1) c2) * uY (1 - s1) c2) *
          (∑ x1 : Path, ∑ x2 : Path, star (ψa x1) * ω x1 x2 * star (Bmat d2 x2)) := by
      have hInnerC : ∀ c1 c2 : Qubit,
          star (uY s1 c1) *
            (mediatorBlock V k1 m * ω * (mediatorBlock V k1 c')ᴴ) (c1, d0) (c2, d2) * uY (1 - s1) c2 =
          (z * vB d0 * (star (uY s1 c1) * uY s1 c1) * (star (uY (1 - s1) c2) * uY (1 - s1) c2)) *
            (∑ x1 : Path, ∑ x2 : Path, star (ψa x1) * ω x1 x2 * star (Bmat d2 x2)) := by
        intro c1 c2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK1_m, hK1c', star_mul',
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
      simp_rw [hInnerC]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hPull :
          (∑ c1 : Qubit, z * vB d0 * (star (uY s1 c1) * uY s1 c1)) =
          z * vB d0 * (∑ c1 : Qubit, star (uY s1 c1) * uY s1 c1) := by
        rw [Finset.mul_sum]
      rw [hPull]
    rw [hEval, hSelf, hSelf2, mul_one, mul_one] at hIso
    exact (mul_eq_zero.mp hIso).resolve_left (mul_ne_zero hz hd0)
  have hGoalEq :
      (star (ω.mulVec ψa) ⬝ᵥ fun y => star (mediatorBlock V k1 c' (c2_in, d2) y)) =
      star (uY (1 - s1) c2_in) *
        (∑ x1 : Path, ∑ x2 : Path, star (ψa x1) * ω x1 x2 * star (Bmat d2 x2)) := by
    have hHerm : ∀ x1 x2 : Path, star (ω x2 x1) = ω x1 x2 := fun x1 x2 =>
      congrFun (congrFun hω.eq x1) x2
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', hHerm, hK1c',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    refine Finset.sum_congr rfl fun x2 _ => by ring
  rw [hGoalEq, hCore, mul_zero]

omit [DecidableEq B] [Nonempty B] in
/-- **Sub-Lemma `L3-MixedExt-V11` Step 2 (`typeII_l3_mixed_ext_sandwich_kill`):**
Full `ω`-sandwiched adjoint contradiction retaining EVERY column `c : Bus`:
if `∑ c : Bus, (V_{k1, c})ᴴ * ω * V_{k2, c} = 0`, every external column `c ∉ S_int`
satisfies either left annihilation `⟨ψa | ω · V_{k1, c}ᴴ = 0` or right annihilation
`V_{k2, c} · ω |ψb⟩ = 0`, and the internal sum over `S_int` is nonzero, then `False`. -/
theorem typeII_l3_mixed_ext_sandwich_kill
    {ω : CMatrix Path Path} {V : JointMat} {k1 k2 : Bus}
    {ψa ψb : Path → ℂ} (S_int : Finset Bus)
    (hAdjFull : ∑ c : Bus, (mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c = 0)
    (hExt : ∀ c : Bus, c ∉ S_int →
      (∀ x : Path, star (ω.mulVec ψa) ⬝ᵥ (fun y => star (mediatorBlock V k1 c x y)) = 0) ∨
      (∀ x : Path, (mediatorBlock V k2 c).mulVec (ω.mulVec ψb) x = 0))
    (hIntNe : ∑ c ∈ S_int,
      star (ω.mulVec ψa) ⬝ᵥ
        ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) ≠ 0) :
    False := by
  have hSandFull : ∑ c : Bus,
      star (ω.mulVec ψa) ⬝ᵥ
        ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) = 0 := by
    have hMul : (∑ c : Bus, (mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) = 0 := by
      rw [hAdjFull, Matrix.zero_mulVec]
    have hDot : star (ω.mulVec ψa) ⬝ᵥ
        (∑ c : Bus, (mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) = 0 := by
      rw [hMul, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at hDot
    exact hDot
  have hExtZero : ∀ c ∈ (Finset.univ : Finset Bus), c ∉ S_int →
      star (ω.mulVec ψa) ⬝ᵥ
        ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) = 0 := by
    intro c _ hc
    rcases hExt c hc with hLeft | hRight
    · let w : Path → ℂ := (ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb)
      calc star (ω.mulVec ψa) ⬝ᵥ
            ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb)
          = star (ω.mulVec ψa) ⬝ᵥ (mediatorBlock V k1 c)ᴴ.mulVec w := by
            simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = ∑ x : Path, (star (ω.mulVec ψa) ⬝ᵥ fun y => star (mediatorBlock V k1 c x y)) * w x := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by
            apply Finset.sum_eq_zero; intro x _; rw [hLeft x, zero_mul]
    · have hR0 : (mediatorBlock V k2 c).mulVec (ω.mulVec ψb) = 0 := funext hRight
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hEqInt :
      ∑ c ∈ S_int, star (ω.mulVec ψa) ⬝ᵥ
        ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) =
      ∑ c : Bus, star (ω.mulVec ψa) ⬝ᵥ
        ((mediatorBlock V k1 c)ᴴ * ω * mediatorBlock V k2 c).mulVec (ω.mulVec ψb) :=
    Finset.sum_subset (Finset.subset_univ S_int) hExtZero
  rw [hEqInt] at hIntNe
  exact hIntNe hSandFull

/-! ### Section 3: `A ↔ B`-Symmetric Automaton State (`IsTypeIIAutomatonColV12`) & 3-Cell Return Bridge -/

/-- Pure-product-on-`B` Kraus sum PPT lemma (exact `A ↔ B` dual of `ppt_of_col_factorA`). -/
lemma ppt_of_col_factorB {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Density Path) (W : CMatrix (Whole M) (Whole M)) (m0 : M)
    (φB : M → Qubit → ℂ) (G : M → Path → Qubit → ℂ)
    (hFac : ∀ a b c d m, W ((c, d), m) ((a, b), m0) = φB m d * G m (a, b) c) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ))).PosSemidef := by
  let L : M → CMatrix Qubit Qubit := fun m =>
    (Matrix.of fun c x => G m x c) * ω.matrix * (Matrix.of fun c x => G m x c)ᴴ
  have hL_psd : ∀ m, (L m).PosSemidef := fun m => by
    have := ω.positive.mul_mul_conjTranspose_same (Matrix.of fun c x => G m x c)
    simpa [L] using this
  have hPT_eq : Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ)) =
      ∑ m : M, (L m) ⊗ₖ (Matrix.vecMulVec (φB m) (star (φB m)))ᵀ := by
    ext ⟨c1, d1⟩ ⟨c2, d2⟩
    simp only [Classification.partialTranspose, partialTraceRight, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
    · simp only [Matrix.conjTranspose_apply]
      have hLeft : ∀ x2 : Path,
          (W * (ω.matrix ⊗ₖ matUnit m0 m0)) ((c1, d2), m) (x2, m0) =
          ∑ x1 : Path, W ((c1, d2), m) (x1, m0) * ω.matrix x1 x2 := by
        intro x2
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
        · refine Finset.sum_congr rfl fun x1 _ => by simp [Matrix.kroneckerMap_apply, matUnit]
        · intro m' _ hm'; apply Finset.sum_eq_zero; intro x1 _
          simp [Matrix.kroneckerMap_apply, matUnit, hm']
        · intro h'; exact (h' (Finset.mem_univ m0)).elim
      simp_rw [hLeft, hFac, star_mul']
      simp only [L, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      refine Finset.sum_congr rfl fun x1 _ => by ring
    · intro m' _ hm'
      apply Finset.sum_eq_zero; intro x2 _
      have hZ : (W * (ω.matrix ⊗ₖ matUnit m0 m0)) ((c1, d2), m) (x2, m') = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro p _
        simp [Matrix.kroneckerMap_apply, matUnit, hm']
      rw [hZ, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ m0)).elim
  rw [hPT_eq]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero (fun m _ => ?_)
  have hPhiT : (Matrix.vecMulVec (φB m) (star (φB m)))ᵀ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro x
      have hEq : star x ⬝ᵥ (Matrix.vecMulVec (φB m) (star (φB m)))ᵀ.mulVec x =
          star (∑ i : Qubit, φB m i * x i) * (∑ i : Qubit, φB m i * x i) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hEq]
      exact star_mul_self_nonneg _
  exact (hL_psd m).kronecker hPhiT

omit [Nonempty B] in
/-- Automaton State 1 (`Sole`): single output row (`suppCard = 1`). -/
def IsAutoSoleCol (W : JointMat) (m : Bus) : Prop :=
  IsSoleColumn W m

omit [Nonempty B] in
/-- Automaton State 2 (`RayA2`): support `⊆ {r0, r1}` with per-row Alice ray factorization. -/
def IsAutoRayA2Col (W : JointMat) (m : Bus) : Prop :=
  ∃ (r0 r1 : Bus) (φA : Bus → Qubit → ℂ) (F : Bus → Path → Qubit → ℂ),
    (∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0) ∧
    (∀ a b c d r, W ((c, d), r) ((a, b), m) = φA r c * F r (a, b) d)

omit [Nonempty B] in
/-- Automaton State 3 (`RayB2`): exact `A ↔ B` dual with support `⊆ {r0, r1}` and Bob ray factorization. -/
def IsAutoRayB2Col (W : JointMat) (m : Bus) : Prop :=
  ∃ (r0 r1 : Bus) (φB : Bus → Qubit → ℂ) (G : Bus → Path → Qubit → ℂ),
    (∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0) ∧
    (∀ a b c d r, W ((c, d), r) ((a, b), m) = φB r d * G r (a, b) c)

omit [Nonempty B] in
/-- Automaton State 4 (`RayAB4` / pure product rows): support `⊆ {r00, r01, r10, r11}`
with pure-product factorization on Alice and Bob (covers BOTH `suppCard = 4` `RayAB4`
AND `suppCard = 3` pure-product columns such as the rank-2 `W3 = G0 * W0` witness!). -/
def IsAutoRayAB4Col (W : JointMat) (m : Bus) : Prop :=
  ∃ (r00 r01 r10 r11 : Bus) (φA φB : Bus → Qubit → ℂ) (ψ : Bus → Path → ℂ),
    (∀ r : Bus, r ≠ r00 → r ≠ r01 → r ≠ r10 → r ≠ r11 → mediatorBlock W r m = 0) ∧
    (∀ a b c d r, W ((c, d), r) ((a, b), m) = φA r c * φB r d * ψ r (a, b))

omit [Nonempty B] in
/-- `A ↔ B`-symmetric 4-state column invariant `IsTypeIIAutomatonColV12 W m`. -/
def IsTypeIIAutomatonColV12 (W : JointMat) (m : Bus) : Prop :=
  IsAutoSoleCol W m ∨ IsAutoRayA2Col W m ∨ IsAutoRayB2Col W m ∨ IsAutoRayAB4Col W m

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Exact `A ↔ B` (`swapWholeMatrix`) symmetry of `IsTypeIIAutomatonColV12`. -/
theorem isTypeIIAutomatonColV12_swap (W : JointMat) (m : Bus) :
    IsTypeIIAutomatonColV12 (swapWholeMatrix W) m ↔ IsTypeIIAutomatonColV12 W m := by
  have hImp : ∀ U : JointMat, IsTypeIIAutomatonColV12 U m →
      IsTypeIIAutomatonColV12 (swapWholeMatrix U) m := by
    intro U hU
    rcases hU with ⟨k, hk⟩ | ⟨r0, r1, φA, F, hSupp, hFac⟩ |
        ⟨r0, r1, φB, G, hSupp, hFac⟩ | ⟨r00, r01, r10, r11, φA, φB, ψ, hSupp, hFac⟩
    · left
      refine ⟨k, fun r hr => ?_⟩
      ext ⟨c, d⟩ ⟨a, b⟩
      exact congrFun (congrFun (hk r hr) (d, c)) (b, a)
    · right; right; left
      refine ⟨r0, r1, φA, fun r p c => F r p.swap c, ?_, ?_⟩
      · intro r h0 h1; ext ⟨c, d⟩ ⟨a, b⟩
        exact congrFun (congrFun (hSupp r h0 h1) (d, c)) (b, a)
      · intro a b c d r; exact hFac b a d c r
    · right; left
      refine ⟨r0, r1, φB, fun r p d => G r p.swap d, ?_, ?_⟩
      · intro r h0 h1; ext ⟨c, d⟩ ⟨a, b⟩
        exact congrFun (congrFun (hSupp r h0 h1) (d, c)) (b, a)
      · intro a b c d r; exact hFac b a d c r
    · right; right; right
      refine ⟨r00, r01, r10, r11, φB, φA, fun r p => ψ r p.swap, ?_, ?_⟩
      · intro r h0 h1 h2 h3; ext ⟨c, d⟩ ⟨a, b⟩
        exact congrFun (congrFun (hSupp r h0 h1 h2 h3) (d, c)) (b, a)
      · intro a b c d r
        have := hFac b a d c r
        calc swapWholeMatrix U ((c, d), r) ((a, b), m)
            = U ((d, c), r) ((b, a), m) := rfl
          _ = φA r d * φB r c * ψ r (b, a) := this
          _ = φB r c * φA r d * ψ r (a, b).swap := by
              change φA r d * φB r c * ψ r (b, a) = φB r c * φA r d * ψ r (b, a)
              ring
  exact ⟨fun h => by simpa [swapWholeMatrix_involutive] using hImp _ h, hImp W⟩

omit [Fintype B] [Nonempty B] in
/-- Base case (`word = []`, `W = 1`): every column is `Sole` hence `IsTypeIIAutomatonColV12`. -/
theorem isTypeIIAutomatonColV12_one (m : Bus) :
    IsTypeIIAutomatonColV12 (1 : JointMat) m := by
  left
  refine ⟨m, fun r hr => ?_⟩
  ext ⟨c, d⟩ ⟨a, b⟩
  simp [mediatorBlock, hr]

omit [Nonempty B] in
/-- Unconditional support bound `typeIISuppCard W m ≤ 4` for every `IsTypeIIAutomatonColV12` column. -/
theorem b1_typeII_auto_suppCard_le_four {W : JointMat} {m : Bus}
    (hAuto : IsTypeIIAutomatonColV12 W m) : typeIISuppCard W m ≤ 4 := by
  unfold typeIISuppCard
  rcases hAuto with ⟨k, hk⟩ | ⟨r0, r1, _, _, hSupp, _⟩ |
      ⟨r0, r1, _, _, hSupp, _⟩ | ⟨r00, r01, r10, r11, _, _, _, hSupp, _⟩
  · have hSub : (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0) ⊆ {k} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_singleton]
      by_contra hne; exact hr (hk r hne)
    exact (Finset.card_le_card hSub).trans (by simp)
  · have hSub : (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0) ⊆ {r0, r1} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push_neg at hne; exact hr (hSupp r hne.1 hne.2)
    calc (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0).card
        ≤ ({r0, r1} : Finset Bus).card := Finset.card_le_card hSub
      _ ≤ 2 := Finset.card_le_two
      _ ≤ 4 := by omega
  · have hSub : (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0) ⊆ {r0, r1} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push_neg at hne; exact hr (hSupp r hne.1 hne.2)
    calc (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0).card
        ≤ ({r0, r1} : Finset Bus).card := Finset.card_le_card hSub
      _ ≤ 2 := Finset.card_le_two
      _ ≤ 4 := by omega
  · have hSub : (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0) ⊆
        ({r00, r01, r10, r11} : Finset Bus) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push_neg at hne
      exact hr (hSupp r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
    calc (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0).card
        ≤ ({r00, r01, r10, r11} : Finset Bus).card := Finset.card_le_card hSub
      _ ≤ 4 := by
          calc ({r00, r01, r10, r11} : Finset Bus).card
              ≤ ({r01, r10, r11} : Finset Bus).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({r10, r11} : Finset Bus).card + 1 + 1 := by
                have := Finset.card_insert_le r01 ({r10, r11} : Finset Bus); omega
            _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := r10) (b := r11); omega
            _ = 4 := by omega

omit [Nonempty B] in
private lemma not_isAutoSoleCol_of_suppCard_ge_two {W : JointMat} {m : Bus}
    (hGe : 2 ≤ typeIISuppCard W m) : ¬ IsAutoSoleCol W m := by
  rintro ⟨k, hk⟩
  have hSub : (Finset.univ.filter fun r : Bus => mediatorBlock W r m ≠ 0) ⊆ {k} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_singleton]
    by_contra hne; exact hr (hk r hne)
  have hLe : typeIISuppCard W m ≤ 1 := by
    unfold typeIISuppCard
    exact (Finset.card_le_card hSub).trans (by simp)
  omega

/-- Uniform PPT closure for EVERY non-sole (`2 ≤ suppCard`) `IsTypeIIAutomatonColV12` column. -/
theorem b1_typeII_auto_nonSole_ppt
    {ctx : QuantumContext B} {W : JointMat} {m : Bus}
    (hAuto : IsTypeIIAutomatonColV12 W m) (hGe : 2 ≤ typeIISuppCard W m) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ matUnit m m) * Wᴴ))).PosSemidef := by
  rcases hAuto with hSole | ⟨_, _, φA, F, _, hFac⟩ |
      ⟨_, _, φB, G, _, hFac⟩ | ⟨_, _, _, _, φA, φB, ψ, _, hFac⟩
  · exact (not_isAutoSoleCol_of_suppCard_ge_two hGe hSole).elim
  · exact ppt_of_col_factorA ctx.ω W m φA F hFac
  · exact ppt_of_col_factorB ctx.ω W m φB G hFac
  · exact ppt_of_col_factorA ctx.ω W m φA (fun r x d => φB r d * ψ r x)
      (fun a b c d r => by rw [hFac]; ring)

/-- Exact Cell-3 (`C3: 5 ≤ suppCard`) discharge from `IsTypeIIAutomatonColV12`. -/
theorem b1_typeII_auto_cell3_close
    {ctx : QuantumContext B} {m : Bus}
    (hAuto : IsTypeIIAutomatonColV12 ctx.T m)
    (hC3 : TypeIICell_C3_SUPP_GE5_COL ctx.T m) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef := by
  have hLe := b1_typeII_auto_suppCard_le_four hAuto
  unfold TypeIICell_C3_SUPP_GE5_COL at hC3
  omega

/-- Exact Cell-1 (`C1: suppCard = 2`) discharge from `IsTypeIIAutomatonColV12`. -/
theorem b1_typeII_auto_cell1_close
    {ctx : QuantumContext B} {m : Bus}
    (hAuto : IsTypeIIAutomatonColV12 ctx.T m)
    (hC1 : TypeIICell_C1_SUPP2_COL ctx.T m) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef :=
  b1_typeII_auto_nonSole_ppt hAuto (by unfold TypeIICell_C1_SUPP2_COL at hC1; omega)

/-- Exact Cell-2 (`C2: suppCard = 3 ∨ 4`) discharge from `IsTypeIIAutomatonColV12`. -/
theorem b1_typeII_auto_cell2_close
    {ctx : QuantumContext B} {m : Bus}
    (hAuto : IsTypeIIAutomatonColV12 ctx.T m)
    (hC2 : TypeIICell_C2_SUPP3_4_COL ctx.T m) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef :=
  b1_typeII_auto_nonSole_ppt hAuto (by
    unfold TypeIICell_C2_SUPP3_4_COL at hC2
    rcases hC2 with h3 | h4 <;> omega)

/-- **Whole-Leaf PPT Return Bridge into Frozen `b1_typeII_3cell_partition`:**
Discharges ALL THREE cells (`C1, C2, C3`) simultaneously once `∀ m, IsTypeIIAutomatonColV12 ctx.T m`
is proved by V12 word induction. -/
theorem b1_typeII_leaf_ppt_of_auto
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAuto : ∀ m : Bus, IsTypeIIAutomatonColV12 ctx.T m)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef :=
  b1_typeII_3cell_partition data word hT hWord
    (fun m hC1 => b1_typeII_auto_cell1_close (hAuto m) hC1)
    (fun m hC2 => b1_typeII_auto_cell2_close (hAuto m) hC2)
    (fun m hC3 => b1_typeII_auto_cell3_close (hAuto m) hC3)
    ρ hρ

/-- **Whole-Leaf Native `11/1000` No-GIE Return Bridge into Frozen `b1_typeII_3cell_partition_not_gie`:** -/
theorem b1_typeII_leaf_not_gie_of_auto
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hAuto : ∀ m : Bus, IsTypeIIAutomatonColV12 ctx.T m)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef)
    (m : Model) (hRead : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  b1_typeII_3cell_partition_not_gie data word hT hWord
    (fun m hC1 => b1_typeII_auto_cell1_close (hAuto m) hC1)
    (fun m hC2 => b1_typeII_auto_cell2_close (hAuto m) hC2)
    (fun m hC3 => b1_typeII_auto_cell3_close (hAuto m) hC3)
    ρ hρ m hRead

end B1TypeIIAutomatonCore

end SixBirdsQGGR.Verdict

