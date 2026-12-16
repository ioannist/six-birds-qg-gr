import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch

/-! # Strict B2 Rank-3 Repair & Foundations (`HeadlineShadowGQuantumB2R3Repair.lean`)

Provides the repaired foundations consumed by `HeadlineShadowGQuantumB2R3Full.lean` without
modifying frozen `HeadlineShadowGQuantumB2R3.lean` or `HeadlineShadowGQuantumB2R4.lean`:

1. **Section 1 — Codex's 4-Line Pauli-Kernel Fix (`theorem_R3_3_pauli_kernel_pure_choi`):**
   Replaces the `hTwirlX`/`hTwirlY` hypotheses in `B2R3.theorem_R3_3_pauli_sum_pure_choi` using
   ONLY the literal Pauli-representation relations (`U k ^ 2 = 1`, `{U j, U k} = 0` for `j ≠ k`,
   `U 0 * U 1 = I • U 2`) via a unit vector `v` in the joint kernel of `x · (·)` and `y · (·)`.
2. **Section 2 — Exact `r = 3` Normal Form & `R3BlockFamily` Extraction from `QuantumContext B`:**
   Proves `reducedA_r3_posDef`, `r3_exists_indefinite_kernel_frame`, and constructs
   `r3BlockFamily_of_ctx_localA` directly from literal `ctx : QuantumContext B`.
3. **Section 3 — Complete Equatorial One-Site Reductions (Cases 1, 2, 3) Without `hTwirlX`/`hTwirlY`.**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Codex's 4-Line Pauli-Kernel Fix (Replacing `hTwirlX`/`hTwirlY`) -/

section PauliKernelRepair

/-- Exact `2 × 2` Pauli multiplication identities. -/
lemma pauliX_mul_pauliX : pauliX * pauliX = (1 : CMatrix Qubit Qubit) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliY : pauliY * pauliY = (1 : CMatrix Qubit Qubit) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliZ : pauliZ * pauliZ = (1 : CMatrix Qubit Qubit) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_herm : pauliX.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]

lemma pauliY_herm : pauliY.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY]

lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]

/-- Standard linear map `v ↦ v₀ X + v₁ Y + v₂ Z` from `ℝ³` to traceless Hermitian `2 × 2` matrices. -/
def pauliVec (v : Fin 3 → ℝ) : CMatrix Qubit Qubit :=
  (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ

lemma pauliVec_herm (v : Fin 3 → ℝ) : (pauliVec v).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, pauliX, pauliY, pauliZ]

lemma pauliVec_mul (u v : Fin 3 → ℝ) :
    pauliVec u * pauliVec v =
      ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) +
      Complex.I • pauliVec (vec3Cross u v) := by
  ext a b
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    (simp [pauliVec, pauliX, pauliY, pauliZ, vec3Dot, vec3Cross, Matrix.mul_apply, Fin.sum_univ_two]
     ring_nf; simp [Complex.I_sq]; ring)

/-- **Repaired Theorem R3.3 (Codex 4-Line Pauli-Kernel Proof — ZERO `hTwirlX`/`hTwirlY`):**
Let `V` be ANY nonempty finite multiplicity space, `x y : Fin 3 → ℝ`, and `A : Fin 3 → CMatrix V V`
such that the three operators
`U k := (x k : ℂ) • (pauliX ⊗ₖ 1) + (y k : ℂ) • (pauliY ⊗ₖ 1) + (pauliZ ⊗ₖ A k)`
satisfy the literal Pauli-representation algebra:
- `U k * U k = 1` for all `k : Fin 3`,
- `U j * U k + U k * U j = 0` for all `j ≠ k`,
- `U 0 * U 1 = Complex.I • U 2`.
Then:
1. `vec3Dot x x = 1 ∧ vec3Dot y y = 1 ∧ vec3Dot x y = 0`,
2. For EVERY `k : Fin 3`, **`A k = ((vec3Cross x y k : ℝ) : ℂ) • (1 : CMatrix V V)`**!

*Proof (Codex 4 lines):*
Pick unit `v ∈ ℝ³` orthogonal to both `x` and `y` (`exists_unit_orth_two`), and complete to an
oriented ONB `(v, w₁, w₂)` (`exists_oriented_onb_of_unit`). Then `U(v) = Z ⊗ A(v)` with `A(v)^2 = 1`.
For `w ∈ {w₁, w₂}`, `U(v) U(w) = i U(v × w)` has zero `I₂`-block, forcing `A(v) A(w) = 0`, hence
`A(w) = 0`. Then `U(w₁)^2 = U(w₂)^2 = 1` and `{U(w₁), U(w₂)} = 0` make the `2 × 2` matrix
`[[x·w₁, y·w₁], [x·w₂, y·w₂]]` orthogonal, giving `x, y` orthonormal in `ℝ³`, and matching the
`X, Y` blocks of `U(v) U(w₁) = i U(w₂)` forces `A(v) = ((x × y) · v) • 1`, hence `A k = (x × y)_k • 1`! -/
theorem theorem_R3_3_pauli_kernel_pure_choi {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (x y : Fin 3 → ℝ) (A : Fin 3 → CMatrix V V)
    (hSq :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      ∀ k : Fin 3, U k * U k = 1)
    (hAnti :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      ∀ j k : Fin 3, j ≠ k → U j * U k + U k * U j = 0)
    (hOrient :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      U 0 * U 1 = Complex.I • U 2) :
    vec3Dot x x = 1 ∧ vec3Dot y y = 1 ∧ vec3Dot x y = 0 ∧
    (∀ k : Fin 3, A k = ((vec3Cross x y k : ℝ) : ℂ) • (1 : CMatrix V V)) := by
  let I_V : CMatrix V V := 1
  let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
    (x k : ℂ) • (pauliX ⊗ₖ I_V) + (y k : ℂ) • (pauliY ⊗ₖ I_V) + (pauliZ ⊗ₖ A k)
  let Uv : (Fin 3 → ℝ) → CMatrix (Qubit × V) (Qubit × V) := fun u =>
    (u 0 : ℂ) • U 0 + (u 1 : ℂ) • U 1 + (u 2 : ℂ) • U 2
  let Av : (Fin 3 → ℝ) → CMatrix V V := fun u =>
    (u 0 : ℂ) • A 0 + (u 1 : ℂ) • A 1 + (u 2 : ℂ) • A 2
  -- Linear form `Uv u = (x·u)(X⊗1) + (y·u)(Y⊗1) + Z⊗Av(u)`
  have hUv_eq : ∀ u : Fin 3 → ℝ,
      Uv u = ((vec3Dot x u : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
             ((vec3Dot y u : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
             (pauliZ ⊗ₖ Av u) := by
    intro u
    ext ⟨a1, v1⟩ ⟨a2, v2⟩
    simp only [Uv, U, Av, vec3Dot, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
    push_cast; ring
  -- Derive all six oriented pairwise products `U j * U k` from `hSq`, `hAnti`, `hOrient`:
  have hU10 : U 1 * U 0 = (-Complex.I) • U 2 := by
    have hA := hAnti 0 1 (by decide)
    have hO : U 0 * U 1 = Complex.I • U 2 := hOrient
    change U 0 * U 1 + U 1 * U 0 = 0 at hA
    rw [hO] at hA
    have h1 := eq_neg_of_add_eq_zero_right hA
    simpa [neg_smul] using h1
  have hU12 : U 1 * U 2 = Complex.I • U 0 := by
    have hO : U 0 * U 1 = Complex.I • U 2 := hOrient
    calc U 1 * U 2 = (-Complex.I) • (U 1 * (Complex.I • U 2)) := by
            rw [Matrix.mul_smul, smul_smul]; simp
      _ = (-Complex.I) • (U 1 * (U 0 * U 1)) := by rw [← hO]
      _ = (-Complex.I) • ((U 1 * U 0) * U 1) := by rw [Matrix.mul_assoc]
      _ = (-Complex.I) • (-(U 0 * U 1) * U 1) := by
            have hA : U 1 * U 0 = -(U 0 * U 1) := eq_neg_of_add_eq_zero_right (hAnti 0 1 (by decide))
            rw [hA]
      _ = (-Complex.I) • (-(U 0 * (U 1 * U 1))) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = Complex.I • U 0 := by
            have h11 : U 1 * U 1 = 1 := hSq 1
            rw [h11, Matrix.mul_one, smul_neg, neg_smul, neg_neg]
  have hU21 : U 2 * U 1 = (-Complex.I) • U 0 := by
    have hA := hAnti 1 2 (by decide)
    change U 1 * U 2 + U 2 * U 1 = 0 at hA
    rw [hU12] at hA
    simpa [neg_smul] using eq_neg_of_add_eq_zero_right hA
  have hU20 : U 2 * U 0 = Complex.I • U 1 := by
    have hO : U 0 * U 1 = Complex.I • U 2 := hOrient
    calc U 2 * U 0 = (-Complex.I) • ((Complex.I • U 2) * U 0) := by
            rw [Matrix.smul_mul, smul_smul]; simp
      _ = (-Complex.I) • ((U 0 * U 1) * U 0) := by rw [← hO]
      _ = (-Complex.I) • (U 0 * (U 1 * U 0)) := by rw [Matrix.mul_assoc]
      _ = (-Complex.I) • (U 0 * (-(U 0 * U 1))) := by
            have hA : U 1 * U 0 = -(U 0 * U 1) := eq_neg_of_add_eq_zero_right (hAnti 0 1 (by decide))
            rw [hA]
      _ = (-Complex.I) • (-((U 0 * U 0) * U 1)) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = Complex.I • U 1 := by
            have h00 : U 0 * U 0 = 1 := hSq 0
            rw [h00, Matrix.one_mul, smul_neg, neg_smul, neg_neg]
  have hU02 : U 0 * U 2 = (-Complex.I) • U 1 := by
    have hA := hAnti 0 2 (by decide)
    change U 0 * U 2 + U 2 * U 0 = 0 at hA
    rw [hU20] at hA
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left hA
  -- Bilinear Pauli product identity: `Uv u * Uv w = (u·w) • 1 + i • Uv (u × w)`!
  have hUv_mul : ∀ u w : Fin 3 → ℝ,
      Uv u * Uv w = ((vec3Dot u w : ℝ) : ℂ) • (1 : CMatrix (Qubit × V) (Qubit × V)) +
        Complex.I • Uv (vec3Cross u w) := by
    intro u w
    have h00 : U 0 * U 0 = 1 := hSq 0
    have h11 : U 1 * U 1 = 1 := hSq 1
    have h22 : U 2 * U 2 = 1 := hSq 2
    have h01 : U 0 * U 1 = Complex.I • U 2 := hOrient
    simp only [Uv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h11, h22, h01, hU10, hU12, hU21, hU20, hU02, smul_smul]
    ext a b
    simp only [vec3Dot, vec3Cross, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; ring
  -- Step 1: Pick unit `v` orthogonal to both `x` and `y`, and complete to oriented ONB `(v, w₁, w₂)`!
  obtain ⟨v, hv_unit, hv_x, hv_y⟩ := exists_unit_orth_two x y
  obtain ⟨w₁, w₂, hONB⟩ := exists_oriented_onb_of_unit v hv_unit
  -- `Uv v = Z ⊗ Av(v)`
  have hUv_v : Uv v = pauliZ ⊗ₖ Av v := by
    rw [hUv_eq v, hv_x, hv_y]; simp
  -- Step 2: `Av(v)^2 = 1` from `Uv(v)^2 = 1`!
  have hAv_sq : Av v * Av v = 1 := by
    have h1 := hUv_mul v v
    have hCross : vec3Cross v v = 0 := by
      ext k; fin_cases k <;> simp [vec3Cross] <;> ring
    have hUv0 : Uv 0 = 0 := by simp [Uv]
    rw [hv_unit, hCross, hUv0, smul_zero, add_zero, Complex.ofReal_one, one_smul,
      hUv_v, ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliZ] at h1
    ext i j
    have hij := congrFun (congrFun h1 (0, i)) (0, j)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using hij
  -- Step 3: For ANY `w ⊥ v`, comparing `(0, i), (0, j)` and `(1, i), (1, j)` of `Uv v * Uv w = i • Uv (v × w)`
  -- kills `Av v * Av w = 0`, hence `Av w = 0`, AND extracts `(x·w) Av v = (y·(v×w)) • 1` & `(y·w) Av v = -(x·(v×w)) • 1`!
  have hOrth_step : ∀ w : Fin 3 → ℝ, vec3Dot v w = 0 →
      Av w = 0 ∧
      ((vec3Dot x w : ℝ) : ℂ) • Av v = ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) • I_V ∧
      ((vec3Dot y w : ℝ) : ℂ) • Av v = ((-(vec3Dot x (vec3Cross v w)) : ℝ) : ℂ) • I_V := by
    intro w hvw
    have hEq := hUv_mul v w
    rw [hvw, Complex.ofReal_zero, zero_smul, zero_add, hUv_v, hUv_eq w, hUv_eq (vec3Cross v w)] at hEq
    -- Expand LHS `((Z ⊗ Av v) * ((x·w)(X⊗1) + (y·w)(Y⊗1) + Z⊗Av w))`:
    have hLHS : (pauliZ ⊗ₖ Av v) *
          (((vec3Dot x w : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
           ((vec3Dot y w : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
           (pauliZ ⊗ₖ Av w)) =
        ((Complex.I * (vec3Dot x w : ℂ)) • (pauliY ⊗ₖ Av v) +
         (-Complex.I * (vec3Dot y w : ℂ)) • (pauliX ⊗ₖ Av v)) +
        ((1 : CMatrix Qubit Qubit) ⊗ₖ (Av v * Av w)) := by
      simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
        pauliZ_mul_pauliX, pauliZ_mul_pauliY, pauliZ_mul_pauliZ, Matrix.mul_one,
        Matrix.smul_kronecker, smul_smul, I_V]
      ext ⟨a1, v1⟩ ⟨a2, v2⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hLHS] at hEq
    -- (a) Identity block `(0,0) + (1,1)` of `hEq`: `2 (Av v * Av w) = 0 → Av w = 0`!
    have hAvAw0 : Av v * Av w = 0 := by
      ext i j
      have h00 := congrFun (congrFun hEq (0, i)) (0, j)
      have h11 := congrFun (congrFun hEq (1, i)) (1, j)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, smul_eq_mul, neg_mul] at h00 h11
      have hSum : (2 : ℂ) * (Av v * Av w) i j = 0 := by linear_combination h00 + h11
      exact (mul_eq_zero.mp hSum).resolve_left (by norm_num)
    have hAw0 : Av w = 0 := by
      calc Av w = (Av v * Av v) * Av w := by rw [hAv_sq, Matrix.one_mul]
        _ = Av v * (Av v * Av w) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hAvAw0, Matrix.mul_zero]
    -- (b) Off-diagonal blocks `(0, 1)` and `(1, 0)` of `hEq`:
    have h01 : ∀ i j : V,
        ((vec3Dot x w : ℝ) : ℂ) * Av v i j - Complex.I * ((vec3Dot y w : ℝ) : ℂ) * Av v i j =
        Complex.I * ((vec3Dot x (vec3Cross v w) : ℝ) : ℂ) * I_V i j +
          ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j := by
      intro i j
      have h := congrFun (congrFun hEq (0, i)) (1, j)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul,
        smul_eq_mul, neg_mul] at h
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination h + ((vec3Dot x w : ℝ) : ℂ) * Av v i j * hI2 -
        ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j * hI2
    have h10 : ∀ i j : V,
        -(((vec3Dot x w : ℝ) : ℂ) * Av v i j) - Complex.I * ((vec3Dot y w : ℝ) : ℂ) * Av v i j =
        Complex.I * ((vec3Dot x (vec3Cross v w) : ℝ) : ℂ) * I_V i j -
          ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j := by
      intro i j
      have h := congrFun (congrFun hEq (1, i)) (0, j)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, one_mul,
        smul_eq_mul, neg_mul] at h
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination h - ((vec3Dot x w : ℝ) : ℂ) * Av v i j * hI2 +
        ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j * hI2
    refine ⟨hAw0, ?_, ?_⟩
    · ext i j
      have hsub : (2 : ℂ) * (((vec3Dot x w : ℝ) : ℂ) * Av v i j) =
          (2 : ℂ) * (((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j) := by
        linear_combination h01 i j - h10 i j
      have h1 : ((vec3Dot x w : ℝ) : ℂ) * Av v i j =
          ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j := by
        have := sub_eq_zero.mpr hsub
        have hfac : (2 : ℂ) * (((vec3Dot x w : ℝ) : ℂ) * Av v i j -
            ((vec3Dot y (vec3Cross v w) : ℝ) : ℂ) * I_V i j) = 0 := by linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by norm_num))
      simpa only [Matrix.smul_apply, smul_eq_mul] using h1
    · ext i j
      have hadd : (2 : ℂ) * Complex.I * (((vec3Dot y w : ℝ) : ℂ) * Av v i j) =
          (2 : ℂ) * Complex.I * (-((vec3Dot x (vec3Cross v w) : ℝ) : ℂ) * I_V i j) := by
        linear_combination -(h01 i j + h10 i j)
      have h1 : ((vec3Dot y w : ℝ) : ℂ) * Av v i j =
          -((vec3Dot x (vec3Cross v w) : ℝ) : ℂ) * I_V i j := by
        have h2Ine : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        have hfac : (2 : ℂ) * Complex.I * (((vec3Dot y w : ℝ) : ℂ) * Av v i j +
            ((vec3Dot x (vec3Cross v w) : ℝ) : ℂ) * I_V i j) = 0 := by linear_combination hadd
        exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left h2Ine)).trans (by ring)
      simpa only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg, neg_mul] using h1
  -- Apply `hOrth_step` to `w₁` and `w₂`!
  obtain ⟨hAw1, hXw1, hYw1⟩ := hOrth_step w₁ hONB.2.2.2.1
  obtain ⟨hAw2, hXw2, hYw2⟩ := hOrth_step w₂ hONB.2.2.2.2.1
  have hCross_vw1 : vec3Cross v w₁ = w₂ := hONB.2.2.2.2.2.2.symm
  rw [hCross_vw1] at hXw1 hYw1
  -- Step 4: Orthonormality of `(x·w₁, y·w₁)` and `(x·w₂, y·w₂)` from `Uv(w₁)^2 = Uv(w₂)^2 = 1`, `{Uv(w₁), Uv(w₂)} = 0`!
  let v0 : V := Classical.arbitrary V
  have hNorm_w : ∀ w : Fin 3 → ℝ, vec3Dot w w = 1 → Av w = 0 →
      vec3Dot x w ^ 2 + vec3Dot y w ^ 2 = 1 := by
    intro w hww hAw0
    have hEq := hUv_mul w w
    have hCross0 : vec3Cross w w = 0 := by ext k; fin_cases k <;> simp [vec3Cross] <;> ring
    have hUv0 : Uv 0 = 0 := by simp [Uv]
    rw [hww, hCross0, hUv0, smul_zero, add_zero, Complex.ofReal_one, one_smul,
      hUv_eq w, hAw0, Matrix.kronecker_zero, add_zero] at hEq
    have h00 := congrFun (congrFun hEq (0, v0)) (0, v0)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, pauliX_mul_pauliX, pauliY_mul_pauliY, pauliX_mul_pauliY,
      pauliY_mul_pauliX, I_V, Matrix.smul_kronecker, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Fin.isValue,
      smul_eq_mul, mul_one] at h00
    have hR : ((vec3Dot x w ^ 2 + vec3Dot y w ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      push_cast; linear_combination h00
    exact Complex.ofReal_injective hR
  have hN1 : vec3Dot x w₁ ^ 2 + vec3Dot y w₁ ^ 2 = 1 := hNorm_w w₁ hONB.2.1 hAw1
  have hN2 : vec3Dot x w₂ ^ 2 + vec3Dot y w₂ ^ 2 = 1 := hNorm_w w₂ hONB.2.2.1 hAw2
  have hOrth12 : vec3Dot x w₁ * vec3Dot x w₂ + vec3Dot y w₁ * vec3Dot y w₂ = 0 := by
    have h12 := hUv_mul w₁ w₂
    have h21 := hUv_mul w₂ w₁
    have hCross21 : vec3Cross w₂ w₁ = -vec3Cross w₁ w₂ := by
      ext k; fin_cases k <;> simp [vec3Cross] <;> ring
    have hUv_neg : Uv (-vec3Cross w₁ w₂) = -Uv (vec3Cross w₁ w₂) := by
      ext a b; simp [Uv]; ring
    have hAdd : Uv w₁ * Uv w₂ + Uv w₂ * Uv w₁ = 0 := by
      rw [h12, h21, hONB.2.2.2.2.2.1, vec3Dot_comm w₂ w₁, hONB.2.2.2.2.2.1,
        hCross21, hUv_neg, smul_neg]
      simp
    rw [hUv_eq w₁, hUv_eq w₂, hAw1, hAw2, Matrix.kronecker_zero, add_zero, add_zero] at hAdd
    have h00 := congrFun (congrFun hAdd (0, v0)) (0, v0)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, pauliX_mul_pauliX, pauliY_mul_pauliY, pauliX_mul_pauliY,
      pauliY_mul_pauliX, I_V, Matrix.smul_kronecker, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Fin.isValue,
      smul_eq_mul, mul_one, Matrix.zero_apply] at h00
    have hR : ((2 * (vec3Dot x w₁ * vec3Dot x w₂ + vec3Dot y w₁ * vec3Dot y w₂) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h00
    have hR' : 2 * (vec3Dot x w₁ * vec3Dot x w₂ + vec3Dot y w₁ * vec3Dot y w₂) = 0 :=
      Complex.ofReal_eq_zero.mp hR
    linarith
  -- From `2 × 2` row orthonormality, get column orthonormality in 3 lines:
  let a := vec3Dot x w₁
  let b := vec3Dot y w₁
  let c := vec3Dot x w₂
  let d := vec3Dot y w₂
  have hCol : a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 := by
    have ha1 : a ^ 2 + b ^ 2 = 1 := hN1
    have ha2 : c ^ 2 + d ^ 2 = 1 := hN2
    have ha3 : a * c + b * d = 0 := hOrth12
    have hSumSq : (a ^ 2 + c ^ 2 - 1) ^ 2 + (a * b + c * d) ^ 2 = 0 := by
      linear_combination (a ^ 2 + c ^ 2 - 1) * (ha1 + ha2) - (a ^ 2 + b ^ 2 - 1) * ha2 + (a * c + b * d) * ha3
    have h1_sq : (a ^ 2 + c ^ 2 - 1) ^ 2 = 0 := by
      linarith only [hSumSq, sq_nonneg (a ^ 2 + c ^ 2 - 1), sq_nonneg (a * b + c * d)]
    have h3_sq : (a * b + c * d) ^ 2 = 0 := by
      linarith only [hSumSq, sq_nonneg (a ^ 2 + c ^ 2 - 1), sq_nonneg (a * b + c * d)]
    have h1 : a ^ 2 + c ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1_sq)
    have h2 : b ^ 2 + d ^ 2 = 1 := by linarith only [ha1, ha2, h1]
    have h3 : a * b + c * d = 0 := sq_eq_zero_iff.mp h3_sq
    exact ⟨h1, h2, h3⟩
  -- Parseval on oriented ONB `(v, w₁, w₂)` gives `x·x = 1`, `y·y = 1`, `x·y = 0`!
  have hParseval : ∀ u₁ u₂ : Fin 3 → ℝ,
      vec3Dot u₁ u₂ = vec3Dot u₁ v * vec3Dot u₂ v + vec3Dot u₁ w₁ * vec3Dot u₂ w₁ +
        vec3Dot u₁ w₂ * vec3Dot u₂ w₂ := by
    intro u₁ u₂
    have hD1 := isOrientedONB_decomp hONB u₁
    have hD2 := isOrientedONB_decomp hONB u₂
    conv_lhs => rw [hD1, hD2]
    simp only [vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
      hONB.1, hONB.2.1, hONB.2.2.1, hONB.2.2.2.1, hONB.2.2.2.2.1, hONB.2.2.2.2.2.1]
    rw [vec3Dot_comm w₁ v, hONB.2.2.2.1, vec3Dot_comm w₂ v, hONB.2.2.2.2.1,
      vec3Dot_comm w₂ w₁, hONB.2.2.2.2.2.1]
    ring
  have hxx : vec3Dot x x = 1 := by rw [hParseval x x, hv_x]; linarith [hCol.1]
  have hyy : vec3Dot y y = 1 := by rw [hParseval y y, hv_y]; linarith [hCol.2.1]
  have hxy : vec3Dot x y = 0 := by rw [hParseval x y, hv_x, hv_y]; linarith [hCol.2.2]
  -- Step 5: Compute `Av v = (a * d - b * c) • I_V` cleanly without case-splitting!
  have hAv_scalar : Av v = ((a * d - b * c : ℝ) : ℂ) • I_V := by
    have h1 := congrArg (fun M => ((a : ℝ) : ℂ) • M) hXw1
    have h2 := congrArg (fun M => ((b : ℝ) : ℂ) • M) hYw1
    have hAdd : (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) • Av v = ((a * d - b * c : ℝ) : ℂ) • I_V := by
      ext i j
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.smul_apply, smul_eq_mul, a, b, c, d, Complex.ofReal_neg] at e1 e2 ⊢
      push_cast
      linear_combination e1 + e2
    rw [show a ^ 2 + b ^ 2 = 1 from hN1, Complex.ofReal_one, one_smul] at hAdd
    exact hAdd
  -- Verify `vec3Cross x y = (a * d - b * c) • v`!
  have hCross_xy : vec3Cross x y = (a * d - b * c) • v := by
    have hx_d := isOrientedONB_decomp hONB x
    have hy_d := isOrientedONB_decomp hONB y
    rw [hv_x, zero_smul, zero_add] at hx_d
    rw [hv_y, zero_smul, zero_add] at hy_d
    have hW12 : vec3Cross w₁ w₂ = v := (isOrientedONB_cycle hONB).2.2.2.2.2.2.symm
    have hx0 : x 0 = a * w₁ 0 + c * w₂ 0 := congrFun hx_d 0
    have hx1 : x 1 = a * w₁ 1 + c * w₂ 1 := congrFun hx_d 1
    have hx2 : x 2 = a * w₁ 2 + c * w₂ 2 := congrFun hx_d 2
    have hy0 : y 0 = b * w₁ 0 + d * w₂ 0 := congrFun hy_d 0
    have hy1 : y 1 = b * w₁ 1 + d * w₂ 1 := congrFun hy_d 1
    have hy2 : y 2 = b * w₁ 2 + d * w₂ 2 := congrFun hy_d 2
    have hw0 : w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1 = v 0 := congrFun hW12 0
    have hw1 : w₁ 2 * w₂ 0 - w₁ 0 * w₂ 2 = v 1 := congrFun hW12 1
    have hw2 : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 = v 2 := congrFun hW12 2
    ext k
    fin_cases k
    · change x 1 * y 2 - x 2 * y 1 = (a * d - b * c) * v 0
      rw [hx1, hx2, hy1, hy2, ← hw0]; ring
    · change x 2 * y 0 - x 0 * y 2 = (a * d - b * c) * v 1
      rw [hx0, hx2, hy0, hy2, ← hw1]; ring
    · change x 0 * y 1 - x 1 * y 0 = (a * d - b * c) * v 2
      rw [hx0, hx1, hy0, hy1, ← hw2]; ring
  -- Step 6: Recover `A k = (vec3Cross x y k) • 1` by decomposing the `k`-th standard basis vector in `(v, w₁, w₂)`!
  refine ⟨hxx, hyy, hxy, fun k => ?_⟩
  let ek : Fin 3 → ℝ := fun j => if j = k then 1 else 0
  have hAv_ek : Av ek = A k := by
    fin_cases k <;> ext i j <;> simp [Av, ek]
  have hDecomp := isOrientedONB_decomp hONB ek
  have hAv_add : ∀ u₁ u₂ : Fin 3 → ℝ, Av (u₁ + u₂) = Av u₁ + Av u₂ := by
    intro u₁ u₂; ext i j
    simp only [Av, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hAv_smul : ∀ (s : ℝ) (u : Fin 3 → ℝ), Av (s • u) = (s : ℂ) • Av u := by
    intro s u; ext i j
    simp only [Av, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    push_cast; ring
  have hDot_ek : ∀ u : Fin 3 → ℝ, vec3Dot ek u = u k := by
    intro u; fin_cases k <;> simp [vec3Dot, ek]
  calc A k = Av ek := hAv_ek.symm
    _ = Av (vec3Dot ek v • v + vec3Dot ek w₁ • w₁ + vec3Dot ek w₂ • w₂) := by rw [← hDecomp]
    _ = ((vec3Dot ek v : ℝ) : ℂ) • Av v + ((vec3Dot ek w₁ : ℝ) : ℂ) • Av w₁ +
          ((vec3Dot ek w₂ : ℝ) : ℂ) • Av w₂ := by
        rw [hAv_add, hAv_add, hAv_smul, hAv_smul, hAv_smul]
    _ = ((v k : ℝ) : ℂ) • (((a * d - b * c : ℝ) : ℂ) • I_V) := by
        rw [hAw1, hAw2, smul_zero, smul_zero, add_zero, add_zero, hDot_ek, hAv_scalar]
    _ = ((vec3Cross x y k : ℝ) : ℂ) • (1 : CMatrix V V) := by
        rw [hCross_xy, smul_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_comm, I_V]

end PauliKernelRepair

/-! ### Section 2: Exact `r = 3` Normal Form & `R3BlockFamily` Extraction from `QuantumContext B` -/

section R3NormalFormAndBlockFamily

/-- Complex `A`-slice `sliceA_r3 ω O_B := Tr_B(ω (I_A ⊗ O_B))` on `Qubit = Fin 2`.
Definitionally identical to `HeadlineShadowGQuantumB1.sliceA` and `B2R4.sliceA_r4`. -/
def sliceA_r3 (ω : CMatrix Path Path) (O : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b1 : Qubit, ∑ b2 : Qubit, ω (a1, b1) (a2, b2) * O b2 b1

/-- Linear map `O_B ↦ sliceA_r3 ω O_B`. -/
def sliceALinear_r3 (ω : CMatrix Path Path) :
    CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Qubit Qubit where
  toFun := sliceA_r3 ω
  map_add' := fun O₁ O₂ => by
    ext a1 a2; simp only [sliceA_r3, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c O => by
    ext a1 a2
    simp only [sliceA_r3, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- Operator-Schmidt `A`-slice subspace `S_A^ω := range (sliceALinear_r3 ω)`.
Definitionally identical to `B1.sliceSubspaceA` and `B2R4.sliceSubspaceA_r4`. -/
def sliceSubspaceA_r3 (ω : CMatrix Path Path) : Submodule ℂ (CMatrix Qubit Qubit) :=
  LinearMap.range (sliceALinear_r3 ω)

/-- Reduced density matrix on `A`: `reducedA_r3 ω = Tr_B(ω)`. -/
def reducedA_r3 (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b : Qubit, ω (a1, b) (a2, b)

lemma reducedA_r3_eq_sliceA_one (ω : CMatrix Path Path) :
    reducedA_r3 ω = sliceA_r3 ω 1 := by
  ext a1 a2
  simp only [reducedA_r3, sliceA_r3, Matrix.one_apply]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single b1]
  · simp
  · intro b2 _ hb2; simp [hb2]
  · intro h; exact (h (Finset.mem_univ b1)).elim

lemma reducedA_r3_trace_one (ω : Density Path) : Matrix.trace (reducedA_r3 ω.matrix) = 1 := by
  have hTr := ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, reducedA_r3] at hTr ⊢
  rw [Fintype.sum_prod_type] at hTr
  exact hTr

lemma reducedA_r3_posSemidef (ω : Density Path) : (reducedA_r3 ω.matrix).PosSemidef := by
  have hH : (reducedA_r3 ω.matrix).IsHermitian := by
    rw [Matrix.IsHermitian]; ext a1 a2
    simp only [Matrix.conjTranspose_apply, reducedA_r3, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ω.positive.isHermitian.eq (a1, b)) (a2, b)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hEq : star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v =
      ∑ b : Qubit, star (fun p : Path => if p.2 = b then v p.1 else 0) ⬝ᵥ
        ω.matrix.mulVec (fun p : Path => if p.2 = b then v p.1 else 0) := by
    have hTerm : ∀ b : Qubit,
        star (fun p : Path => if p.2 = b then v p.1 else 0) ⬝ᵥ
          ω.matrix.mulVec (fun p : Path => if p.2 = b then v p.1 else 0) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (v a1) * (ω.matrix (a1, b) (a2, b) * v a2) := by
      intro b
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [if_pos rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single b]
        · simp
        · intro b2 _ hb2; simp [hb2]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro b1 _ hb1; simp [hb1]
      · intro h; exact (h (Finset.mem_univ b)).elim
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    conv_rhs => arg 2; ext a1; rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, reducedA_r3]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hEq]
  exact Finset.sum_nonneg fun b _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 _

/-- Any two-qubit density matrix `ω` with `2 ≤ finrank (sliceSubspaceA_r3 ω.matrix)` has
strictly positive definite `reducedA_r3 ω.matrix`! -/
lemma reducedA_r3_posDef_of_finrank_ge2 (ω : Density Path)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ω.matrix)) :
    ∀ v : Qubit → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v).re := by
  intro v hv
  have hPSD := reducedA_r3_posSemidef ω
  have hNN : 0 ≤ (star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 v)).1
  rcases lt_or_eq_of_le hNN with hlt | heq
  · exact hlt
  · exfalso
    -- Since `v^* ω_A v = 0`, for each `b : Qubit`, `(v ⊗ e_b)^* ω (v ⊗ e_b) = 0`, hence `ω (v ⊗ e_b) = 0`!
    have hVec0 : ∀ b : Qubit, ω.matrix.mulVec (fun p : Path => if p.2 = b then v p.1 else 0) = 0 := by
      intro b
      let vb : Path → ℂ := fun p => if p.2 = b then v p.1 else 0
      have hQuadB : ∀ b' : Qubit, 0 ≤ (star (fun p : Path => if p.2 = b' then v p.1 else 0) ⬝ᵥ
          ω.matrix.mulVec (fun p : Path => if p.2 = b' then v p.1 else 0)).re := fun b' =>
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 _)).1
      have hSumEq : (star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v).re =
          ∑ b' : Qubit, (star (fun p : Path => if p.2 = b' then v p.1 else 0) ⬝ᵥ
            ω.matrix.mulVec (fun p : Path => if p.2 = b' then v p.1 else 0)).re := by
        have hEqC : star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v =
            ∑ b' : Qubit, star (fun p : Path => if p.2 = b' then v p.1 else 0) ⬝ᵥ
              ω.matrix.mulVec (fun p : Path => if p.2 = b' then v p.1 else 0) := by
          have hTerm : ∀ b' : Qubit,
              star (fun p : Path => if p.2 = b' then v p.1 else 0) ⬝ᵥ
                ω.matrix.mulVec (fun p : Path => if p.2 = b' then v p.1 else 0) =
              ∑ a1 : Qubit, ∑ a2 : Qubit, star (v a1) * (ω.matrix (a1, b') (a2, b') * v a2) := by
            intro b'
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single b']
            · rw [if_pos rfl, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.mul_sum, Finset.sum_eq_single b']
              · simp
              · intro b2 _ hb2; simp [hb2]
              · intro h; exact (h (Finset.mem_univ b')).elim
            · intro b1 _ hb1; simp [hb1]
            · intro h; exact (h (Finset.mem_univ b')).elim
          simp_rw [hTerm]
          rw [Finset.sum_comm]
          conv_rhs => arg 2; ext a1; rw [Finset.sum_comm]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, reducedA_r3]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [hEqC, Complex.re_sum]
      have hQuad0 : (star vb ⬝ᵥ ω.matrix.mulVec vb).re = 0 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hQuadB b')).mp (hSumEq.symm.trans heq.symm)
        exact h0 b (Finset.mem_univ b)
      -- By PSD Cauchy-Schwarz: if `vb^* ω vb = 0`, then `ω * vb = 0`!
      ext p
      by_contra hne
      let w : Path → ℂ := ω.matrix.mulVec vb
      let z : ℂ := w p
      have hz_ne : z ≠ 0 := hne
      -- Test `u(t) = t • vb - star z • e_p` for large `t : ℝ`:
      -- `u^* ω u = t^2 * 0 - 2 t |z|^2 + |z|^2 ω_{pp} < 0`!
      have hPoly : ∀ t : ℝ, 0 ≤ -2 * t * Complex.normSq z + Complex.normSq z * (ω.matrix p p).re := by
        intro t
        let u : Path → ℂ := fun q => (t : ℂ) * vb q - (if q = p then z else 0)
        have hU := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 u)).1
        have hRe0 : (star vb ⬝ᵥ ω.matrix.mulVec vb) = 0 := by
          have hC := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 vb
          apply Complex.ext
          · exact hQuad0
          · exact (Complex.nonneg_iff.mp hC).2.symm
        have hEp : star (fun q => if q = p then z else 0) ⬝ᵥ ω.matrix.mulVec vb = (Complex.normSq z : ℂ) := by
          simp only [dotProduct, Pi.star_apply]
          rw [Finset.sum_eq_single p]
          · simp only [ite_true]; change star z * z = _; rw [mul_comm, Complex.star_def, Complex.mul_conj]
          · intro q _ hq; simp [hq]
          · intro h; exact (h (Finset.mem_univ p)).elim
        have hHermW : star vb ⬝ᵥ ω.matrix.mulVec (fun q => if q = p then z else 0) = (Complex.normSq z : ℂ) := by
          have h1 : star vb ⬝ᵥ ω.matrix.mulVec (fun q => if q = p then z else 0) =
              star (star (fun q => if q = p then z else 0) ⬝ᵥ ω.matrix.mulVec vb) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            have hH := congrFun (congrFun ω.positive.isHermitian.eq s) r
            simp only [Matrix.conjTranspose_apply] at hH
            rw [← hH]; ring
          rw [h1, hEp]; simp
        have hDiagP : star (fun q => if q = p then z else 0) ⬝ᵥ
            ω.matrix.mulVec (fun q => if q = p then z else 0) = (Complex.normSq z : ℂ) * ω.matrix p p := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [Finset.sum_eq_single p]
          · simp only [ite_true]
            rw [Finset.sum_eq_single p]
            · simp only [ite_true]
              have hN : star z * z = (Complex.normSq z : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj]
              linear_combination ω.matrix p p * hN
            · intro q _ hq; simp [hq]
            · intro h; exact (h (Finset.mem_univ p)).elim
          · intro q _ hq; simp [hq]
          · intro h; exact (h (Finset.mem_univ p)).elim
        have hExp : star u ⬝ᵥ ω.matrix.mulVec u =
            ((t ^ 2 : ℝ) : ℂ) * (star vb ⬝ᵥ ω.matrix.mulVec vb) -
            (t : ℂ) * (star vb ⬝ᵥ ω.matrix.mulVec (fun q => if q = p then z else 0)) -
            (t : ℂ) * (star (fun q => if q = p then z else 0) ⬝ᵥ ω.matrix.mulVec vb) +
            star (fun q => if q = p then z else 0) ⬝ᵥ ω.matrix.mulVec (fun q => if q = p then z else 0) := by
          have hLin : ∀ (x₁ x₂ y₁ y₂ : Path → ℂ),
              star (fun q => x₁ q - x₂ q) ⬝ᵥ ω.matrix.mulVec (fun q => y₁ q - y₂ q) =
              star x₁ ⬝ᵥ ω.matrix.mulVec y₁ - star x₁ ⬝ᵥ ω.matrix.mulVec y₂ -
              star x₂ ⬝ᵥ ω.matrix.mulVec y₁ + star x₂ ⬝ᵥ ω.matrix.mulVec y₂ := by
            intro x₁ x₂ y₁ y₂
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sub, mul_sub, sub_mul,
              Finset.sum_sub_distrib]
            ring
          have hSmul : ∀ (c : ℂ) (x y : Path → ℂ),
              star (fun q => c * x q) ⬝ᵥ ω.matrix.mulVec y = star c * (star x ⬝ᵥ ω.matrix.mulVec y) ∧
              star x ⬝ᵥ ω.matrix.mulVec (fun q => c * y q) = c * (star x ⬝ᵥ ω.matrix.mulVec y) := by
            intro c x y; constructor
            · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul', Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          have h1 := hLin (fun q => (t : ℂ) * vb q) (fun q => if q = p then z else 0)
            (fun q => (t : ℂ) * vb q) (fun q => if q = p then z else 0)
          rw [h1, (hSmul (t : ℂ) vb _).1, (hSmul (t : ℂ) vb _).2, (hSmul (t : ℂ) vb _).1,
            (hSmul (t : ℂ) _ vb).2]
          simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        rw [hExp, hRe0, hEp, hHermW, hDiagP] at hU
        simp only [mul_zero, zero_sub, Complex.add_re, Complex.sub_re, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hU
        linarith
      have hNz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
      have hContra := hPoly ((ω.matrix p p).re / 2 + 1)
      nlinarith
    -- Consequently, every `Y ∈ sliceSubspaceA_r3 ω.matrix` satisfies `Y.mulVec v = 0` AND `v^* Y = 0`,
    -- hence `sliceSubspaceA_r3 ω.matrix` has dimension `≤ 1`, contradicting `2 ≤ finrank`!
    have hKillR : ∀ Y ∈ sliceSubspaceA_r3 ω.matrix, Y.mulVec v = 0 := by
      rintro Y ⟨O, rfl⟩
      ext a1
      simp only [sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk, sliceA_r3, Matrix.mulVec,
        dotProduct, Pi.zero_apply]
      have hSwap : ∑ a2 : Qubit, (∑ b1 : Qubit, ∑ b2 : Qubit, ω.matrix (a1, b1) (a2, b2) * O b2 b1) * v a2 =
          ∑ b1 : Qubit, ∑ b2 : Qubit, O b2 b1 * (∑ a2 : Qubit, ω.matrix (a1, b1) (a2, b2) * v a2) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => by ring
      rw [hSwap]
      refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => ?_
      have h0 := congrFun (hVec0 b2) (a1, b1)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h0
      have hEq0 : ∑ a2 : Qubit, ω.matrix (a1, b1) (a2, b2) * v a2 = 0 := by
        have h1 : ∑ a2 : Qubit, ∑ b' : Qubit,
            ω.matrix (a1, b1) (a2, b') * (if b' = b2 then v a2 else 0) =
            ∑ a2 : Qubit, ω.matrix (a1, b1) (a2, b2) * v a2 := by
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single b2]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact (h (Finset.mem_univ b2)).elim
        rw [← h1]; exact h0
      rw [hEq0, mul_zero]
    have hKillL : ∀ Y ∈ sliceSubspaceA_r3 ω.matrix, Y.vecMul (star v) = 0 := by
      rintro Y ⟨O, rfl⟩
      have hHerm : (sliceA_r3 ω.matrix O)ᴴ = sliceA_r3 ω.matrix Oᴴ := by
        ext a1 a2
        simp only [Matrix.conjTranspose_apply, sliceA_r3, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
        have hH := congrFun (congrFun ω.positive.isHermitian.eq (a1, b1)) (a2, b2)
        simp only [Matrix.conjTranspose_apply] at hH
        rw [hH]
      have hR := hKillR (sliceA_r3 ω.matrix Oᴴ) ⟨Oᴴ, rfl⟩
      ext a2
      have h0 := congrArg star (congrFun hR a2)
      rw [← hHerm] at h0
      simpa [sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, Matrix.mulVec,
        dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm] using h0
    -- Construct orthogonal vector `w := (![-star (v 1), star (v 0)])`, so `Y = c • |w⟩⟨w|` for every `Y ∈ sliceSubspaceA_r3`!
    let w : Qubit → ℂ := ![-(star (v 1)), star (v 0)]
    let M0 : CMatrix Qubit Qubit := fun a1 a2 => w a1 * star (w a2)
    have hSub : sliceSubspaceA_r3 ω.matrix ≤ Submodule.span ℂ ({M0} : Set (CMatrix Qubit Qubit)) := by
      intro Y hY
      rw [Submodule.mem_span_singleton]
      have hR0 := congrFun (hKillR Y hY) 0
      have hR1 := congrFun (hKillR Y hY) 1
      have hL0 := congrFun (hKillL Y hY) 0
      have hL1 := congrFun (hKillL Y hY) 1
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Pi.zero_apply] at hR0 hR1 hL0 hL1
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro h1; exact hv (funext fun a => by fin_cases a <;> assumption)
        have hv1s : star (v 1) ≠ 0 := star_ne_zero.mpr hv1
        rw [hv0, mul_zero, zero_add] at hR0 hR1
        rw [hv0, star_zero, zero_mul, zero_add] at hL0 hL1
        have hY01 : Y 0 1 = 0 := (mul_eq_zero.mp hR0).resolve_right hv1
        have hY11 : Y 1 1 = 0 := (mul_eq_zero.mp hR1).resolve_right hv1
        have hY10 : Y 1 0 = 0 := (mul_eq_zero.mp hL0).resolve_left hv1s
        refine ⟨Y 0 0 / (star (v 1) * v 1), ?_⟩
        ext a1 a2
        have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
        have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
          simp only [Matrix.smul_apply, smul_eq_mul, M0, w, Matrix.cons_val_zero,
            Matrix.cons_val_one, star_neg, star_star, hv0, star_zero, hY01, hY10, hY11,
            mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, neg_zero]
        field_simp [hv1, hv1s]
      · have hv0s : star (v 0) ≠ 0 := star_ne_zero.mpr hv0
        refine ⟨Y 1 1 / (star (v 0) * v 0), ?_⟩
        ext a1 a2
        have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
        have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
          simp only [Matrix.smul_apply, smul_eq_mul, M0, w, Matrix.cons_val_zero,
            Matrix.cons_val_one, star_neg, star_star, neg_mul, mul_neg]
        · field_simp [hv0, hv0s]
          linear_combination v 1 * hL1 - star (v 0) * hR0
        · field_simp [hv0, hv0s]
          linear_combination -hL1
        · field_simp [hv0, hv0s]
          linear_combination -hR1
        · field_simp [hv0, hv0s]
    have hLe1 : Module.finrank ℂ (sliceSubspaceA_r3 ω.matrix) ≤ 1 := by
      have hRg : Submodule.span ℂ ({M0} : Set (CMatrix Qubit Qubit)) =
          LinearMap.range (LinearMap.toSpanSingleton ℂ (CMatrix Qubit Qubit) M0) := by
        ext X; simp [Submodule.mem_span_singleton]
      calc Module.finrank ℂ (sliceSubspaceA_r3 ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ ({M0} : Set (CMatrix Qubit Qubit))) :=
            Submodule.finrank_mono hSub
        _ = Module.finrank ℂ (LinearMap.range (LinearMap.toSpanSingleton ℂ (CMatrix Qubit Qubit) M0)) := by
            rw [hRg]
        _ ≤ Module.finrank ℂ ℂ := LinearMap.finrank_range_le _
        _ = 1 := Module.finrank_self ℂ
    omega

/-- Swap-invariance of `finrank (sliceSubspaceA_r3 ω)`: operator-Schmidt rank on `A` equals
operator-Schmidt rank on `B`! -/
lemma finrank_sliceSubspaceA_r3_swap (ω : CMatrix Path Path) :
    Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ω)) =
    Module.finrank ℂ (sliceSubspaceA_r3 ω) := by
  let M : CMatrix (Qubit × Qubit) (Qubit × Qubit) := fun p q => ω (p.1, q.2) (p.2, q.1)
  let e : CMatrix Qubit Qubit ≃ₗ[ℂ] ((Qubit × Qubit) → ℂ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun f a1 a2 => f (a1, a2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eT : CMatrix Qubit Qubit ≃ₗ[ℂ] ((Qubit × Qubit) → ℂ) :=
    { toFun := fun A p => A p.2 p.1
      invFun := fun f a1 a2 => f (a2, a1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : ∀ O : CMatrix Qubit Qubit, e (sliceALinear_r3 ω O) = M.mulVec (e O) := by
    intro O; ext ⟨a1, a2⟩
    simp only [e, sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk, sliceA_r3, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, M, LinearEquiv.coe_mk]
    rw [Finset.sum_comm]
  have h2 : ∀ O : CMatrix Qubit Qubit, eT (sliceALinear_r3 (swapPathMatrix ω) O) = Mᵀ.mulVec (eT O) := by
    intro O; ext ⟨b1, b2⟩
    simp only [eT, sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk, sliceA_r3, swapPathMatrix,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_prod_type, M, LinearEquiv.coe_mk]
  have hRk1 : Module.finrank ℂ (sliceSubspaceA_r3 ω) = Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
    have hComp : e.toLinearMap.comp (sliceALinear_r3 ω) = M.mulVecLin.comp e.toLinearMap := by
      ext O p; exact congrFun (h1 O) p
    have hRg : LinearMap.range (M.mulVecLin.comp e.toLinearMap) = LinearMap.range M.mulVecLin := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [← hRg, ← hComp, LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq e (sliceSubspaceA_r3 ω)).symm
  have hRk2 : Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ω)) =
      Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) := by
    have hComp : eT.toLinearMap.comp (sliceALinear_r3 (swapPathMatrix ω)) =
        Mᵀ.mulVecLin.comp eT.toLinearMap := by
      ext O p; exact congrFun (h2 O) p
    have hRg : LinearMap.range (Mᵀ.mulVecLin.comp eT.toLinearMap) = LinearMap.range Mᵀ.mulVecLin := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [← hRg, ← hComp, LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq eT (sliceSubspaceA_r3 (swapPathMatrix ω))).symm
  rw [hRk1, hRk2]
  exact Matrix.rank_transpose M

/-- Exact existence of a nonzero Hermitian orthogonal complement `N_A` for any `r = 3` two-qubit
density `ω`: there exist a `2 × 2` unitary `UA` and a real eigenvalue `lamA ∈ [-1, 0)` such that
conjugating `A` by `UA` aligns `ker(Φ_ω^*)` with `diag(1, lamA)`. -/
theorem r3_exists_indefinite_kernel_A (ω : Density Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ω.matrix) = 3) :
    ∃ (UA : CMatrix Qubit Qubit) (lamA : ℝ),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ -1 ≤ lamA ∧ lamA < 0 ∧
      (∀ (Y : CMatrix Qubit Qubit), Y ∈ sliceSubspaceA_r3 ω.matrix →
        (UA * Y * UAᴴ) 0 0 + (lamA : ℂ) * (UA * Y * UAᴴ) 1 1 = 0) := by
  -- Step 1: Exhibit a nonzero `N : CMatrix Qubit Qubit` orthogonal to `sliceSubspaceA_r3 ω.matrix`
  -- under Hilbert-Schmidt pairing `Y ↦ Tr(Nᴴ * Y)`.
  have hDim4 : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
    rw [Module.finrank_matrix]; simp
  let S := sliceSubspaceA_r3 ω.matrix
  -- `S` is a proper submodule (`finrank S = 3 < 4`), so there exists a nonzero linear functional vanishing on `S`.
  have hNeTop : S ≠ ⊤ := by
    intro hT
    have := congrArg (fun T : Submodule ℂ (CMatrix Qubit Qubit) => Module.finrank ℂ T) hT
    dsimp only at this
    rw [finrank_top, hDim4] at this
    exact absurd (hr3.symm.trans this) (by decide)
  obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hNeTop)
  -- Represent `φ` as `Y ↦ Tr(N * Y)` via `N a2 a1 := φ (Matrix.single a1 a2 1)`:
  let N : CMatrix Qubit Qubit := fun a2 a1 => φ (Matrix.single a1 a2 (1 : ℂ))
  have hφ_eq : ∀ Y : CMatrix Qubit Qubit, φ Y = Matrix.trace (N * Y) := by
    intro Y
    have hY : Y = ∑ a1 : Qubit, ∑ a2 : Qubit, Y a1 a2 • Matrix.single a1 a2 (1 : ℂ) := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro k _ hk
        exact Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, N]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => mul_comm _ _
  have hN_ne : N ≠ 0 := by
    intro h0; apply hφ_ne; ext Y
    rw [hφ_eq Y, h0, Matrix.zero_mul, Matrix.trace_zero]; rfl
  have hN_orth : ∀ Y ∈ S, Matrix.trace (N * Y) = 0 := fun Y hY => by
    rw [← hφ_eq Y]; exact hφ_zero hY
  -- Step 2: `S` is closed under `ᴴ`, so BOTH `N + Nᴴ` and `I • (N - Nᴴ)` are Hermitian and orthogonal to `S`!
  have hS_adj : ∀ Y ∈ S, Yᴴ ∈ S := by
    rintro Y ⟨O, rfl⟩
    refine ⟨Oᴴ, ?_⟩
    ext a1 a2
    simp only [sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk, sliceA_r3, Matrix.conjTranspose_apply,
      star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
    have hH := congrFun (congrFun ω.positive.isHermitian.eq (a1, b2)) (a2, b1)
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]
  have hNadj_orth : ∀ Y ∈ S, Matrix.trace (Nᴴ * Y) = 0 := fun Y hY => by
    have h1 := congrArg star (hN_orth Yᴴ (hS_adj Y hY))
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm] at h1
    simpa using h1
  let H1 : CMatrix Qubit Qubit := N + Nᴴ
  let H2 : CMatrix Qubit Qubit := Complex.I • (N - Nᴴ)
  have hH1_herm : H1.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [H1, Matrix.conjTranspose_add, add_comm]
  have hH2_herm : H2.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_I]; ring
  have hExNH : ∃ NH : CMatrix Qubit Qubit, NH.IsHermitian ∧ NH ≠ 0 ∧ ∀ Y ∈ S, Matrix.trace (NH * Y) = 0 := by
    by_cases h1 : H1 = 0
    · refine ⟨H2, hH2_herm, ?_, fun Y hY => ?_⟩
      · intro h2; apply hN_ne
        have hN2 : (2 : ℂ) • N = 0 := by
          ext a b
          have e1 := congrFun (congrFun h1 a) b
          have e2 := congrFun (congrFun h2 a) b
          simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply] at e1 e2 ⊢
          have hSub : N a b - Nᴴ a b = 0 := (mul_eq_zero.mp e2).resolve_left Complex.I_ne_zero
          linear_combination e1 + hSub
        ext a b
        have e := congrFun (congrFun hN2 a) b
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
        exact (mul_eq_zero.mp e).resolve_left (by norm_num)
      · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
          hN_orth Y hY, hNadj_orth Y hY, sub_self, smul_zero]
    · exact ⟨H1, hH1_herm, h1, fun Y hY => by
        rw [Matrix.add_mul, Matrix.trace_add, hN_orth Y hY, hNadj_orth Y hY, add_zero]⟩
  obtain ⟨NH, hNH_herm, hNH_ne, hNH_orth⟩ := hExNH
  -- Step 3: Diagonalize `NH` via spectral theorem!
  let Q : CMatrix Qubit Qubit := (hNH_herm.eigenvectorUnitary : CMatrix Qubit Qubit)
  let μ : Qubit → ℝ := hNH_herm.eigenvalues
  have hQ_u : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 :=
    ⟨by simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hNH_herm.eigenvectorUnitary,
     by simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hNH_herm.eigenvectorUnitary⟩
  have hSpec : NH = Q * Matrix.diagonal (fun a => (μ a : ℂ)) * Qᴴ := by
    simpa only [Q, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hNH_herm.spectral_theorem
  have hDiagOrth : ∀ Y ∈ S, (μ 0 : ℂ) * (Qᴴ * Y * Q) 0 0 + (μ 1 : ℂ) * (Qᴴ * Y * Q) 1 1 = 0 := by
    intro Y hY
    have h0 := hNH_orth Y hY
    rw [hSpec] at h0
    have hTr : Matrix.trace (Q * Matrix.diagonal (fun a => (μ a : ℂ)) * Qᴴ * Y) =
        Matrix.trace (Matrix.diagonal (fun a => (μ a : ℂ)) * (Qᴴ * Y * Q)) := by
      calc Matrix.trace (Q * Matrix.diagonal (fun a => (μ a : ℂ)) * Qᴴ * Y)
          = Matrix.trace (Q * (Matrix.diagonal (fun a => (μ a : ℂ)) * (Qᴴ * Y))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal (fun a => (μ a : ℂ)) * (Qᴴ * Y) * Q) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal (fun a => (μ a : ℂ)) * (Qᴴ * Y * Q)) := by
              simp only [Matrix.mul_assoc]
    rw [hTr] at h0
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two] using h0
  -- Step 4: Test on `reducedA_r3 ω.matrix ∈ S` (strictly positive definite!) → `μ 0` and `μ 1` have opposite nonzero signs!
  have hPosDef := reducedA_r3_posDef_of_finrank_ge2 ω (by omega)
  have hDiagPos : ∀ a : Qubit, 0 < ((Qᴴ * reducedA_r3 ω.matrix * Q) a a).re := by
    intro a
    let v : Qubit → ℂ := fun i => Q i a
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hQ_u.1 a) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hZ : ∑ i : Qubit, star (Q i a) * Q i a = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi0 : Q i a = 0 := congrFun h0 i
          rw [hi0, mul_zero]
      exact zero_ne_one (hZ.symm.trans h1)
    have hEq : (Qᴴ * reducedA_r3 ω.matrix * Q) a a = star v ⬝ᵥ (reducedA_r3 ω.matrix).mulVec v := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, v, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]; exact hPosDef v hv_ne
  have hRedMem : reducedA_r3 ω.matrix ∈ S := ⟨1, (reducedA_r3_eq_sliceA_one ω.matrix).symm⟩
  have hRedEq := congrArg Complex.re (hDiagOrth (reducedA_r3 ω.matrix) hRedMem)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hRedEq
  have hμ_ne : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNH_ne; rw [hSpec]
    have hD0 : Matrix.diagonal (fun a : Qubit => (μ a : ℂ)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h.1, h.2]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  have hμ0_ne : μ 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at hRedEq
    have h1 := (mul_eq_zero.mp hRedEq).resolve_right (hDiagPos 1).ne'
    exact hμ_ne.elim (fun ha => ha h0) (fun hb => hb h1)
  have hμ1_ne : μ 1 ≠ 0 := by
    intro h1; rw [h1, zero_mul, add_zero] at hRedEq
    have h0 := (mul_eq_zero.mp hRedEq).resolve_right (hDiagPos 0).ne'
    exact hμ_ne.elim (fun ha => ha h0) (fun hb => hb h1)
  have hOppSign : μ 0 * μ 1 < 0 := by
    have hp0 := hDiagPos 0
    have hp1 := hDiagPos 1
    have h1 : μ 0 * μ 1 * ((Qᴴ * reducedA_r3 ω.matrix * Q) 1 1).re =
        -(μ 0 ^ 2 * ((Qᴴ * reducedA_r3 ω.matrix * Q) 0 0).re) := by
      linear_combination μ 0 * hRedEq
    have hNeg : μ 0 * μ 1 * ((Qᴴ * reducedA_r3 ω.matrix * Q) 1 1).re < 0 := by
      nlinarith [sq_pos_of_ne_zero hμ0_ne]
    nlinarith
  -- Step 5: Pick `UA = Qᴴ` if `|μ 1| ≤ |μ 0|`, else `UA = pauliX * Qᴴ`, so `lamA ∈ [-1, 0)`!
  by_cases hLe : |μ 1| ≤ |μ 0|
  · refine ⟨Qᴴ, μ 1 / μ 0, ⟨by simpa using hQ_u.2, by simpa using hQ_u.1⟩, ?_, ?_, ?_⟩
    · have habs : |μ 1 / μ 0| ≤ 1 := by rw [abs_div]; exact (div_le_one (abs_pos.mpr hμ0_ne)).mpr hLe
      exact (abs_le.mp habs).1
    · exact div_neg_iff.mpr (by
        rcases lt_or_gt_of_ne hμ0_ne with h0 | h0
        · left; exact ⟨by nlinarith, h0⟩
        · right; exact ⟨by nlinarith, h0⟩)
    · intro Y hY
      have h0 := hDiagOrth Y hY
      rw [Matrix.conjTranspose_conjTranspose]
      have hμ0c : (μ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0_ne
      have hFac : (μ 0 : ℂ) * ((Qᴴ * Y * Q) 0 0 + ((μ 1 / μ 0 : ℝ) : ℂ) * (Qᴴ * Y * Q) 1 1) = 0 := by
        push_cast; field_simp [hμ0c]; linear_combination h0
      exact (mul_eq_zero.mp hFac).resolve_left hμ0c
  · push_neg at hLe
    let UA : CMatrix Qubit Qubit := pauliX * Qᴴ
    have hUA_u : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 := by
      have hXH : pauliXᴴ = pauliX := pauliX_herm.eq
      constructor
      · calc UAᴴ * UA = Q * (pauliX * pauliX) * Qᴴ := by
              simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH, Matrix.mul_assoc]
          _ = 1 := by rw [pauliX_mul_pauliX, Matrix.mul_one, hQ_u.2]
      · calc UA * UAᴴ = pauliX * (Qᴴ * Q) * pauliX := by
              simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH, Matrix.mul_assoc]
          _ = 1 := by rw [hQ_u.1, Matrix.mul_one, pauliX_mul_pauliX]
    refine ⟨UA, μ 0 / μ 1, hUA_u, ?_, ?_, ?_⟩
    · have habs : |μ 0 / μ 1| ≤ 1 := by rw [abs_div]; exact (div_le_one (abs_pos.mpr hμ1_ne)).mpr hLe.le
      exact (abs_le.mp habs).1
    · exact div_neg_iff.mpr (by
        rcases lt_or_gt_of_ne hμ1_ne with h1 | h1
        · left; exact ⟨by nlinarith, h1⟩
        · right; exact ⟨by nlinarith, h1⟩)
    · intro Y hY
      have h0 := hDiagOrth Y hY
      have hSwap0 : (UA * Y * UAᴴ) 0 0 = (Qᴴ * Y * Q) 1 1 := by
        have hXH : pauliXᴴ = pauliX := pauliX_herm.eq
        have hEq : UA * Y * UAᴴ = pauliX * (Qᴴ * Y * Q) * pauliX := by
          simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH, Matrix.mul_assoc]
        rw [hEq]
        generalize Qᴴ * Y * Q = Z
        simp [pauliX, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      have hSwap1 : (UA * Y * UAᴴ) 1 1 = (Qᴴ * Y * Q) 0 0 := by
        have hXH : pauliXᴴ = pauliX := pauliX_herm.eq
        have hEq : UA * Y * UAᴴ = pauliX * (Qᴴ * Y * Q) * pauliX := by
          simp only [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH, Matrix.mul_assoc]
        rw [hEq]
        generalize Qᴴ * Y * Q = Z
        simp [pauliX, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hSwap0, hSwap1]
      have hμ1c : (μ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ1_ne
      have hFac : (μ 1 : ℂ) * ((Qᴴ * Y * Q) 1 1 + ((μ 0 / μ 1 : ℝ) : ℂ) * (Qᴴ * Y * Q) 0 0) = 0 := by
        push_cast; field_simp [hμ1c]; linear_combination h0
      exact (mul_eq_zero.mp hFac).resolve_left hμ1c

private lemma sum_prod_outer {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    (∑ x : α × β, f x) = ∑ a : α, ∑ b : β, f (a, b) :=
  Fintype.sum_prod_type f

/-- Local-unitary conjugation `(UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ` preserves `PosSemidef` of
`Classification.partialTranspose`. -/
theorem partialTranspose_conj_local_posSemidef (UA UB : CMatrix Qubit Qubit)
    (R : CMatrix Path Path) (hPT : (Classification.partialTranspose R).PosSemidef) :
    (Classification.partialTranspose ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ)).PosSemidef := by
  let M : CMatrix Path Path := UA ⊗ₖ UB.map star
  have hEq : Classification.partialTranspose ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ) =
      M * Classification.partialTranspose R * Mᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, M, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.map_apply, star_mul', star_star, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring
  rw [hEq]
  exact hPT.mul_mul_conjTranspose_same M

/-- Conjugate a `2`-qubit density `ω` by local unitaries `UA ⊗ₖ UB`. -/
def densityConjLocalAB (ω : Density Path) (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) : Density Path where
  matrix := (UA ⊗ₖ UB) * ω.matrix * (UA ⊗ₖ UB)ᴴ
  positive := ω.positive.mul_mul_conjTranspose_same (UA ⊗ₖ UB)
  trace_one := by
    have hU : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_kronecker_one]
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ω.trace_one]

/-- Local-unitary conjugation of a `LocalLetter B` by `(UA, UB)`. -/
def localLetterConjAB {B : Type*} [Fintype B] [DecidableEq B]
    (UA UB : CMatrix Qubit Qubit) : LocalLetter B → LocalLetter B
  | .siteA U => .siteA ((UA ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * U *
      (UA ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ)
  | .siteB U => .siteB ((UB ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * U *
      (UB ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ)

lemma localLetterConjAB_toMatrix {B : Type*} [Fintype B] [DecidableEq B]
    (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (l : LocalLetter B) :
    (localLetterConjAB UA UB l).toMatrix =
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * l.toMatrix *
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ := by
  let M := Qubit × B
  cases l with
  | siteA U =>
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [localLetterConjAB, LocalLetter.toMatrix,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [sum_prod_outer (α := Qubit) (β := Qubit × B), sum_prod_outer (α := Path) (β := Qubit × B),
      sum_prod_outer (α := Qubit) (β := Qubit),
      HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
    have hLHS :
        (if b1 = b2 then
          ∑ a1', ∑ m1' : M, (∑ a0, ∑ m0 : M,
            UA a1 a0 * (if m1 = m0 then 1 else 0) * U (a0, m0) (a1', m1')) *
            star (UA a2 a1' * (if m2 = m1' then 1 else 0))
        else 0) =
        if b1 = b2 then ∑ a1', ∑ a0, UA a1 a0 * U (a0, m1) (a1', m2) * star (UA a2 a1') else 0 := by
      split_ifs with hb
      · refine Finset.sum_congr rfl fun a1' _ => ?_
        rw [Finset.sum_eq_single m2]
        · simp only [ite_true, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [Finset.sum_eq_single m1]
          · simp
          · intro m0 _ hm0; simp [Ne.symm hm0]
          · intro h; exact (h (Finset.mem_univ m1)).elim
        · intro m1' _ hm1'; simp [Ne.symm hm1']
        · intro h; exact (h (Finset.mem_univ m2)).elim
      · rfl
    have hRHS :
        (∑ a1', ∑ b1', ∑ m1' : M,
          (∑ a0, ∑ b0, ∑ m0 : M,
            UA a1 a0 * UB b1 b0 * (if m1 = m0 then 1 else 0) *
              (if b0 = b1' then U (a0, m0) (a1', m1') else 0)) *
          star (UA a2 a1' * UB b2 b1' * (if m2 = m1' then 1 else 0))) =
        (∑ b1', UB b1 b1' * star (UB b2 b1')) *
          ∑ a1', ∑ a0, UA a1 a0 * U (a0, m1) (a1', m2) * star (UA a2 a1') := by
      have hStep1 : ∀ a1' b1',
          (∑ m1' : M, (∑ a0, ∑ b0, ∑ m0 : M,
            UA a1 a0 * UB b1 b0 * (if m1 = m0 then 1 else 0) *
              (if b0 = b1' then U (a0, m0) (a1', m1') else 0)) *
            star (UA a2 a1' * UB b2 b1' * (if m2 = m1' then 1 else 0))) =
          (UB b1 b1' * star (UB b2 b1')) *
            ∑ a0, UA a1 a0 * U (a0, m1) (a1', m2) * star (UA a2 a1') := by
        intro a1' b1'
        rw [Finset.sum_eq_single m2]
        · simp only [ite_true, mul_one, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [Finset.sum_eq_single b1']
          · simp only [ite_true]
            rw [Finset.sum_eq_single m1]
            · simp only [ite_true, mul_one]; ring
            · intro m0 _ hm0; simp [Ne.symm hm0]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          · intro b0 _ hb0
            exact Finset.sum_eq_zero fun m0 _ => by simp [hb0]
          · intro h; exact (h (Finset.mem_univ b1')).elim
        · intro m1' _ hm1'; simp [Ne.symm hm1']
        · intro h; exact (h (Finset.mem_univ m2)).elim
      simp_rw [hStep1]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hUB_id : (∑ b1' : Qubit, UB b1 b1' * star (UB b2 b1')) = if b1 = b2 then 1 else 0 := by
      have h := congrFun (congrFun hUB.2 b1) b2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [hLHS, hRHS, hUB_id]
    split_ifs <;> simp
  | siteB U =>
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [localLetterConjAB, LocalLetter.toMatrix,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [sum_prod_outer (α := Qubit) (β := Qubit × B), sum_prod_outer (α := Path) (β := Qubit × B),
      sum_prod_outer (α := Qubit) (β := Qubit),
      HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
    have hLHS :
        (if a1 = a2 then
          ∑ b1', ∑ m1' : M, (∑ b0, ∑ m0 : M,
            UB b1 b0 * (if m1 = m0 then 1 else 0) * U (b0, m0) (b1', m1')) *
            star (UB b2 b1' * (if m2 = m1' then 1 else 0))
        else 0) =
        if a1 = a2 then ∑ b1', ∑ b0, UB b1 b0 * U (b0, m1) (b1', m2) * star (UB b2 b1') else 0 := by
      split_ifs with ha
      · refine Finset.sum_congr rfl fun b1' _ => ?_
        rw [Finset.sum_eq_single m2]
        · simp only [ite_true, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b0 _ => ?_
          rw [Finset.sum_eq_single m1]
          · simp
          · intro m0 _ hm0; simp [Ne.symm hm0]
          · intro h; exact (h (Finset.mem_univ m1)).elim
        · intro m1' _ hm1'; simp [Ne.symm hm1']
        · intro h; exact (h (Finset.mem_univ m2)).elim
      · rfl
    have hRHS :
        (∑ a1', ∑ b1', ∑ m1' : M,
          (∑ a0, ∑ b0, ∑ m0 : M,
            UA a1 a0 * UB b1 b0 * (if m1 = m0 then 1 else 0) *
              (if a0 = a1' then U (b0, m0) (b1', m1') else 0)) *
          star (UA a2 a1' * UB b2 b1' * (if m2 = m1' then 1 else 0))) =
        (∑ a1', UA a1 a1' * star (UA a2 a1')) *
          ∑ b1', ∑ b0, UB b1 b0 * U (b0, m1) (b1', m2) * star (UB b2 b1') := by
      have hStep1 : ∀ a1' b1',
          (∑ m1' : M, (∑ a0, ∑ b0, ∑ m0 : M,
            UA a1 a0 * UB b1 b0 * (if m1 = m0 then 1 else 0) *
              (if a0 = a1' then U (b0, m0) (b1', m1') else 0)) *
            star (UA a2 a1' * UB b2 b1' * (if m2 = m1' then 1 else 0))) =
          (UA a1 a1' * star (UA a2 a1')) *
            ∑ b0, UB b1 b0 * U (b0, m1) (b1', m2) * star (UB b2 b1') := by
        intro a1' b1'
        rw [Finset.sum_eq_single m2]
        · simp only [ite_true, mul_one, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_eq_single a1']
          · refine Finset.sum_congr rfl fun b0 _ => ?_
            rw [Finset.sum_eq_single m1]
            · simp only [ite_true, mul_one]; ring
            · intro m0 _ hm0; simp [Ne.symm hm0]
            · intro h; exact (h (Finset.mem_univ m1)).elim
          · intro a0 _ ha0
            exact Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun m0 _ => by simp [ha0]
          · intro h; exact (h (Finset.mem_univ a1')).elim
        · intro m1' _ hm1'; simp [Ne.symm hm1']
        · intro h; exact (h (Finset.mem_univ m2)).elim
      simp_rw [hStep1, ← Finset.mul_sum, ← Finset.sum_mul]
    have hUA_id : (∑ a1' : Qubit, UA a1 a1' * star (UA a2 a1')) = if a1 = a2 then 1 else 0 := by
      have h := congrFun (congrFun hUA.2 a1) a2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [hLHS, hRHS, hUA_id]
    split_ifs <;> simp

lemma localCircuit_conjAB {B : Type*} [Fintype B] [DecidableEq B]
    (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (word : List (LocalLetter B)) :
    localCircuit (word.map (localLetterConjAB UA UB)) =
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * localCircuit word *
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ := by
  let V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
    (UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    constructor
    · simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    · simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  induction word with
  | nil =>
    simp only [List.map_nil, localCircuit, Matrix.mul_one]
    exact hV_unit.2.symm
  | cons l s ih =>
    simp only [List.map_cons, localCircuit, ih, localLetterConjAB_toMatrix UA UB hUA hUB l]
    change (V * localCircuit s * Vᴴ) * (V * l.toMatrix * Vᴴ) = V * (localCircuit s * l.toMatrix) * Vᴴ
    calc (V * localCircuit s * Vᴴ) * (V * l.toMatrix * Vᴴ)
        = V * localCircuit s * (Vᴴ * V) * l.toMatrix * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (localCircuit s * l.toMatrix) * Vᴴ := by rw [hV_unit.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Local-unitary conjugation of a `QuantumContext B` by `(UA ⊗ₖ UB) ⊗ₖ 1_M`. Preserves ALL
`QuantumContext B` fields, the EXACT shadow kernel (hence exact same `H`), `finrank (sliceSubspaceA_r3)`,
and `IsPPT` of every word output marginal! -/
def ctxConjLocalAB_r3 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) :
    QuantumContext B :=
  let M := Qubit × B
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let V : CMatrix (Whole M) (Whole M) := U ⊗ₖ 1
  have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
    ⟨by simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, hUA.1, hUB.1, Matrix.one_kronecker_one],
     by simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, hUA.2, hUB.2, Matrix.one_kronecker_one]⟩
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 :=
    ⟨by simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, hU_unit.1, Matrix.one_mul, Matrix.one_kronecker_one],
     by simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, hU_unit.2, Matrix.one_mul, Matrix.one_kronecker_one]⟩
  have hConj_pt : ∀ (W : CMatrix (Whole M) (Whole M))
      (X : CMatrix M M),
      partialTraceRight ((V * W * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * (V * W * Vᴴ)ᴴ) =
      U * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) * Uᴴ := by
    intro W X
    have hInner : (V * W * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * (V * W * Vᴴ)ᴴ =
        V * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) * Vᴴ := by
      have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X = V * (ctx.ω.matrix ⊗ₖ X) * Vᴴ := by
        simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hK]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul,
          ← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
    rw [hInner]
    generalize W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ = Z
    ext p1 p2
    simp only [partialTraceRight, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [sum_prod_outer (α := Path) (β := M)]
    have hL : ∀ m : M,
        (∑ q2, ∑ m2 : M, (∑ q1, ∑ m1 : M, U p1 q1 * (if m = m1 then 1 else 0) * Z (q1, m1) (q2, m2)) *
          star (U p2 q2 * (if m = m2 then 1 else 0))) =
        ∑ q2, ∑ q1, U p1 q1 * Z (q1, m) (q2, m) * star (U p2 q2) := by
      intro m
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.sum_eq_single m]
      · simp only [ite_true, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_eq_single m]
        · simp
        · intro m1 _ hm1; simp [Ne.symm hm1]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · intro m2 _ hm2; simp [Ne.symm hm2]
      · intro h; exact (h (Finset.mem_univ m)).elim
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hConj_ce : ∀ (W : CMatrix (Whole M) (Whole M))
      (X : CMatrix M M) (j : M),
      Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) (V * W * Vᴴ) j * X) =
      Matrix.trace (compressedEffect ctx.ω.matrix W j * X) := by
    intro W X j
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
    have hInner : (V * W * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * (V * W * Vᴴ)ᴴ =
        V * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) * Vᴴ := by
      have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X = V * (ctx.ω.matrix ⊗ₖ X) * Vᴴ := by
        simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hK]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul,
          ← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
    rw [hInner]
    generalize W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ = Z
    have hDiag : ∀ p : Path,
        (V * Z * Vᴴ) (p, j) (p, j) =
        ∑ q2, ∑ q1, U p q1 * Z (q1, j) (q2, j) * star (U p q2) := by
      intro p
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      simp_rw [sum_prod_outer (α := Path) (β := M)]
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro m1 _ hm1; simp [Ne.symm hm1]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro m2 _ hm2; simp [Ne.symm hm2]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simp_rw [hDiag]
    let Zj : CMatrix Path Path := fun q1 q2 => Z (q1, j) (q2, j)
    have hEq1 : (∑ p, ∑ q2, ∑ q1, U p q1 * Z (q1, j) (q2, j) * star (U p q2)) =
        Matrix.trace (U * Zj * Uᴴ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Zj]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q2 _ => by
        rw [Finset.sum_mul]
    rw [hEq1, Matrix.trace_mul_cycle, hU_unit.1, Matrix.one_mul]
    rfl
  { ω := densityConjLocalAB ctx.ω UA UB hUA hUB
    hSep := by
      obtain ⟨n, p, α, β, hp, hsum, hω⟩ := ctx.hSep
      refine ⟨n, p, fun i => ⟨UA * (α i).matrix * UAᴴ, (α i).positive.mul_mul_conjTranspose_same UA,
        by rw [Matrix.trace_mul_cycle, hUA.1, Matrix.one_mul, (α i).trace_one]⟩,
        fun i => ⟨UB * (β i).matrix * UBᴴ, (β i).positive.mul_mul_conjTranspose_same UB,
        by rw [Matrix.trace_mul_cycle, hUB.1, Matrix.one_mul, (β i).trace_one]⟩, hp, hsum, ?_⟩
      change U * ctx.ω.matrix * Uᴴ = _
      rw [hω]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [U, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    LA := fun c => UA * ctx.LA c * UAᴴ
    LB := fun c => UB * ctx.LB c * UBᴴ
    hLA_unit := fun c =>
      ⟨by
        calc (UA * ctx.LA c * UAᴴ)ᴴ * (UA * ctx.LA c * UAᴴ)
            = UA * (ctx.LA c)ᴴ * (UAᴴ * UA) * ctx.LA c * UAᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UA * ((ctx.LA c)ᴴ * ctx.LA c) * UAᴴ := by rw [hUA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLA_unit c).1, Matrix.mul_one, hUA.2],
       by
        calc (UA * ctx.LA c * UAᴴ) * (UA * ctx.LA c * UAᴴ)ᴴ
            = UA * ctx.LA c * (UAᴴ * UA) * (ctx.LA c)ᴴ * UAᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UA * (ctx.LA c * (ctx.LA c)ᴴ) * UAᴴ := by rw [hUA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLA_unit c).2, Matrix.mul_one, hUA.2]⟩
    hLB_unit := fun c =>
      ⟨by
        calc (UB * ctx.LB c * UBᴴ)ᴴ * (UB * ctx.LB c * UBᴴ)
            = UB * (ctx.LB c)ᴴ * (UBᴴ * UB) * ctx.LB c * UBᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UB * ((ctx.LB c)ᴴ * ctx.LB c) * UBᴴ := by rw [hUB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLB_unit c).1, Matrix.mul_one, hUB.2],
       by
        calc (UB * ctx.LB c * UBᴴ) * (UB * ctx.LB c * UBᴴ)ᴴ
            = UB * ctx.LB c * (UBᴴ * UB) * (ctx.LB c)ᴴ * UBᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UB * (ctx.LB c * (ctx.LB c)ᴴ) * UBᴴ := by rw [hUB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(ctx.hLB_unit c).2, Matrix.mul_one, hUB.2]⟩
    hLA_sim := by
      obtain ⟨Q, hQ1, hQ2, hQeq⟩ := ctx.hLA_sim
      refine ⟨UA * Q * UAᴴ, ?_, ?_, ?_⟩
      · calc (UA * Q * UAᴴ)ᴴ * (UA * Q * UAᴴ)
            = UA * Qᴴ * (UAᴴ * UA) * Q * UAᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UA * (Qᴴ * Q) * UAᴴ := by rw [hUA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hUA.2]
      · calc (UA * Q * UAᴴ) * (UA * Q * UAᴴ)ᴴ
            = UA * Q * (UAᴴ * UA) * Qᴴ * UAᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UA * (Q * Qᴴ) * UAᴴ := by rw [hUA.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ2, Matrix.mul_one, hUA.2]
      · rw [hQeq]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul,
            ← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
    hLB_sim := by
      obtain ⟨Q, hQ1, hQ2, hQeq⟩ := ctx.hLB_sim
      refine ⟨UB * Q * UBᴴ, ?_, ?_, ?_⟩
      · calc (UB * Q * UBᴴ)ᴴ * (UB * Q * UBᴴ)
            = UB * Qᴴ * (UBᴴ * UB) * Q * UBᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UB * (Qᴴ * Q) * UBᴴ := by rw [hUB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hUB.2]
      · calc (UB * Q * UBᴴ) * (UB * Q * UBᴴ)ᴴ
            = UB * Q * (UBᴴ * UB) * Qᴴ * UBᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = UB * (Q * Qᴴ) * UBᴴ := by rw [hUB.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ2, Matrix.mul_one, hUB.2]
      · rw [hQeq]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul,
            ← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
    hTO_not_prop := by
      constructor
      · intro μ hEq; apply ctx.hTO_not_prop.1 μ
        calc ctx.LA 0 = UAᴴ * (UA * ctx.LA 0 * UAᴴ) * UA := by
                simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
                rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
          _ = UAᴴ * (μ • (UA * ctx.LA 1 * UAᴴ)) * UA := by rw [hEq]
          _ = μ • ctx.LA 1 := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hUA.1, Matrix.mul_one]
                rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
      · intro μ hEq; apply ctx.hTO_not_prop.2 μ
        calc ctx.LB 0 = UBᴴ * (UB * ctx.LB 0 * UBᴴ) * UB := by
                simp only [Matrix.mul_assoc, hUB.1, Matrix.mul_one]
                rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
          _ = UBᴴ * (μ • (UB * ctx.LB 1 * UBᴴ)) * UB := by rw [hEq]
          _ = μ • ctx.LB 1 := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hUB.1, Matrix.mul_one]
                rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
    hTO_not_same_ray_A := by
      intro u τ hτ hω hSame
      apply ctx.hTO_not_same_ray_A (fun i => UAᴴ.mulVec (u i)) (fun i => UBᴴ * τ i * UB)
        (fun i => by
          have h := (hτ i).mul_mul_conjTranspose_same UBᴴ
          simpa only [Matrix.conjTranspose_conjTranspose] using h)
      · have hEq : ctx.ω.matrix = Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U := by
          simp only [Matrix.mul_assoc, hU_unit.1, Matrix.mul_one]
          rw [← Matrix.mul_assoc Uᴴ U, hU_unit.1, Matrix.one_mul]
        have hω' : U * ctx.ω.matrix * Uᴴ = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := hω
        rw [hEq, hω', Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1
        ext a1 a2
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, star_sum, star_mul', star_star, Matrix.conjTranspose_apply, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      · intro i
        obtain ⟨μ, hμ⟩ := hSame i
        refine ⟨μ, ?_⟩
        have h1 := congrArg (UAᴴ.mulVec ·) hμ
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
        have hL0 : UAᴴ * (UA * ctx.LA 0 * UAᴴ) = ctx.LA 0 * UAᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
        have hL1 : UAᴴ * (UA * ctx.LA 1 * UAᴴ) = ctx.LA 1 * UAᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
        rw [hL0, hL1] at h1
        simpa only [Matrix.mulVec_mulVec] using h1
    hTO_not_same_ray_B := by
      intro σ v hσ hω hSame
      apply ctx.hTO_not_same_ray_B (fun i => UAᴴ * σ i * UA) (fun i => UBᴴ.mulVec (v i))
        (fun i => by
          have h := (hσ i).mul_mul_conjTranspose_same UAᴴ
          simpa only [Matrix.conjTranspose_conjTranspose] using h)
      · have hEq : ctx.ω.matrix = Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U := by
          simp only [Matrix.mul_assoc, hU_unit.1, Matrix.mul_one]
          rw [← Matrix.mul_assoc Uᴴ U, hU_unit.1, Matrix.one_mul]
        have hω' : U * ctx.ω.matrix * Uᴴ = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) := hω
        rw [hEq, hω', Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1
        ext b1 b2
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, star_sum, star_mul', star_star, Matrix.conjTranspose_apply, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      · intro i
        obtain ⟨μ, hμ⟩ := hSame i
        refine ⟨μ, ?_⟩
        have h1 := congrArg (UBᴴ.mulVec ·) hμ
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
        have hL0 : UBᴴ * (UB * ctx.LB 0 * UBᴴ) = ctx.LB 0 * UBᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
        have hL1 : UBᴴ * (UB * ctx.LB 1 * UBᴴ) = ctx.LB 1 * UBᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
        rw [hL0, hL1] at h1
        simpa only [Matrix.mulVec_mulVec] using h1
    G := { W | Vᴴ * W * V ∈ ctx.G }
    hG_unit := by
      intro W hW
      have h0 := ctx.hG_unit _ hW
      have h1 : Wᴴ * W = 1 := by
        calc Wᴴ * W = V * (Vᴴ * Wᴴ * V) * (Vᴴ * W * V) * Vᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc V Vᴴ, hV_unit.2, Matrix.one_mul,
                  ← Matrix.mul_assoc V Vᴴ, hV_unit.2, Matrix.one_mul,
                  Matrix.mul_one]
          _ = V * ((Vᴴ * W * V)ᴴ * (Vᴴ * W * V)) * Vᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [h0.1, Matrix.mul_one, hV_unit.2]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    hG_one := by
      change Vᴴ * 1 * V ∈ ctx.G
      rw [Matrix.mul_one, hV_unit.1]; exact ctx.hG_one
    hG_mul := by
      intro W₁ h₁ W₂ h₂
      change Vᴴ * (W₁ * W₂) * V ∈ ctx.G
      have hEq : Vᴴ * (W₁ * W₂) * V = (Vᴴ * W₁ * V) * (Vᴴ * W₂ * V) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ, hV_unit.2, Matrix.one_mul]
      rw [hEq]; exact ctx.hG_mul _ h₁ _ h₂
    hG_adj := by
      intro W hW
      change Vᴴ * Wᴴ * V ∈ ctx.G
      have hEq : Vᴴ * Wᴴ * V = (Vᴴ * W * V)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hEq]; exact ctx.hG_adj _ hW
    hD_mem := by
      change Vᴴ * sharedTemporalOp (B := B) (fun c => UA * ctx.LA c * UAᴴ)
        (fun c => UB * ctx.LB c * UBᴴ) * V ∈ ctx.G
      have hEq : Vᴴ * sharedTemporalOp (B := B) (fun c => UA * ctx.LA c * UAᴴ)
          (fun c => UB * ctx.LB c * UBᴴ) * V = sharedTemporalOp (B := B) ctx.LA ctx.LB := by
        simp only [sharedTemporalOp, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [V, U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        congr 1
        · congr 1
          · simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
            rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
          · simp only [Matrix.mul_assoc, hUB.1, Matrix.mul_one]
            rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
      rw [hEq]; exact ctx.hD_mem
    T := V * ctx.T * Vᴴ
    hT_mem := by
      change Vᴴ * (V * ctx.T * Vᴴ) * V ∈ ctx.G
      have hEq : Vᴴ * (V * ctx.T * Vᴴ) * V = ctx.T := by
        simp only [Matrix.mul_assoc, hV_unit.1, Matrix.mul_one]
        rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
      rw [hEq]; exact ctx.hT_mem
    hAnn := by
      intro W hW X hX
      have hX' : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        refine ⟨fun j => ?_, hX.2⟩
        have h0 : Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) (V * ctx.T * Vᴴ) j * X) = 0 := hX.1 j
        rwa [hConj_ce ctx.T X j] at h0
      have hW_eq : W = V * (Vᴴ * W * V) * Vᴴ := by
        simp only [Matrix.mul_assoc, hV_unit.2, Matrix.mul_one]
        rw [← Matrix.mul_assoc V Vᴴ, hV_unit.2, Matrix.one_mul]
      have h0 := ctx.hAnn (Vᴴ * W * V) hW X hX'
      refine ⟨?_, fun j => ?_⟩
      · conv_lhs => rw [hW_eq]
        change partialTraceRight ((V * (Vᴴ * W * V) * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) *
          (V * (Vᴴ * W * V) * Vᴴ)ᴴ) = 0
        rw [hConj_pt (Vᴴ * W * V) X, h0.1, Matrix.mul_zero, Matrix.zero_mul]
      · conv_lhs => rw [hW_eq]
        change Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) (V * (Vᴴ * W * V) * Vᴴ) j * X) = 0
        rw [hConj_ce (Vᴴ * W * V) X j]
        exact h0.2 j }

/-- Exact properties of `ctxConjLocalAB_r3`: same shadow kernel (same `H` and `¬ IsDiagonalB1`),
same `finrank (sliceSubspaceA_r3)`, conjugated word in `ctx'.G`, and locally-unitarily conjugated
output marginal. -/
theorem ctxConjLocalAB_r3_props {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) :
    let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
    (∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔ InQuantumShadowKernel ctx.ω.matrix ctx.T X) ∧
    (¬ IsDiagonalB1 ctx → ¬ IsDiagonalB1 ctx') ∧
    Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) ∧
    (∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
      UAᴴ * Y * UA ∈ sliceSubspaceA_r3 ctx.ω.matrix) ∧
    (∀ Z : CMatrix Qubit Qubit, Z ∈ sliceSubspaceA_r3 ctx'.swap.ω.matrix ↔
      UBᴴ * Z * UB ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix) ∧
    (∀ (word : List (LocalLetter B)), (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
      (∀ l' ∈ word.map (localLetterConjAB UA UB), l'.toMatrix ∈ ctx'.G) ∧
      ∀ ρM : CMatrix (Qubit × B) (Qubit × B),
        partialTraceRight (localCircuit (word.map (localLetterConjAB UA UB)) *
          (ctx'.ω.matrix ⊗ₖ ρM) * (localCircuit (word.map (localLetterConjAB UA UB)))ᴴ) =
        (UA ⊗ₖ UB) * partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) *
          (UA ⊗ₖ UB)ᴴ) := by
  intro ctx'
  let M := Qubit × B
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let V : CMatrix (Whole M) (Whole M) := U ⊗ₖ 1
  have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
    ⟨by simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, hUA.1, hUB.1, Matrix.one_kronecker_one],
     by simp only [U, Matrix.conjTranspose_kronecker]
        rw [← Matrix.mul_kronecker_mul, hUA.2, hUB.2, Matrix.one_kronecker_one]⟩
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 :=
    ⟨by simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, hU_unit.1, Matrix.one_mul, Matrix.one_kronecker_one],
     by simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        rw [← Matrix.mul_kronecker_mul, hU_unit.2, Matrix.one_mul, Matrix.one_kronecker_one]⟩
  have hCE_eq : ∀ j : M,
      compressedEffect ctx'.ω.matrix ctx'.T j = compressedEffect ctx.ω.matrix ctx.T j := by
    intro j
    have hTrEq : ∀ X : CMatrix M M,
        Matrix.trace (compressedEffect ctx'.ω.matrix ctx'.T j * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix ctx.T j * X) := by
      intro X
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hInner : ctx'.T * (ctx'.ω.matrix ⊗ₖ X) * ctx'.Tᴴ =
          V * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Vᴴ := by
        change (V * ctx.T * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * (V * ctx.T * Vᴴ)ᴴ = _
        have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X = V * (ctx.ω.matrix ⊗ₖ X) * Vᴴ := by
          simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hK]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
      rw [hInner]
      generalize ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ = Z
      let Zj : CMatrix Path Path := fun q1 q2 => Z (q1, j) (q2, j)
      have hDiag : ∀ p : Path,
          (V * Z * Vᴴ) (p, j) (p, j) = (U * Zj * Uᴴ) p p := by
        intro p
        simp only [V, Zj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        change (∑ x : Path × M, (∑ y : Path × M,
          U p y.1 * (if j = y.2 then 1 else 0) * Z y x) *
          star (U p x.1 * (if j = x.2 then 1 else 0))) =
          ∑ x : Path, (∑ y : Path, U p y * Z (y, j) (x, j)) * star (U p x)
        simp_rw [sum_prod_outer (α := Path) (β := M)]
        refine Finset.sum_congr rfl fun q2 _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [ite_true, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro m1 _ hm1; simp [Ne.symm hm1]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · intro m2 _ hm2; simp [Ne.symm hm2]
        · intro h; exact (h (Finset.mem_univ j)).elim
      simp_rw [hDiag]
      change Matrix.trace (U * Zj * Uᴴ) = Matrix.trace Zj
      rw [Matrix.trace_mul_cycle, hU_unit.1, Matrix.one_mul]
    ext r c
    have h := hTrEq (matUnit c r)
    rwa [trace_mul_matUnit, trace_mul_matUnit] at h
  have hSliceA : ∀ O : CMatrix Qubit Qubit,
      sliceA_r3 ctx'.ω.matrix O = UA * sliceA_r3 ctx.ω.matrix (UBᴴ * O * UB) * UAᴴ := by
    intro O
    ext a1 a2
    change ∑ b1 : Qubit, ∑ b2 : Qubit, (U * ctx.ω.matrix * Uᴴ) (a1, b1) (a2, b2) * O b2 b1 = _
    simp only [U, sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, star_mul', Fin.sum_univ_two]
    ring
  have hSliceB : ∀ O : CMatrix Qubit Qubit,
      sliceA_r3 ctx'.swap.ω.matrix O = UB * sliceA_r3 ctx.swap.ω.matrix (UAᴴ * O * UA) * UBᴴ := by
    intro O
    ext b1 b2
    change ∑ a1 : Qubit, ∑ a2 : Qubit,
      swapPathMatrix (U * ctx.ω.matrix * Uᴴ) (b1, a1) (b2, a2) * O a2 a1 =
      (UB * sliceA_r3 (swapPathMatrix ctx.ω.matrix) (UAᴴ * O * UA) * UBᴴ) b1 b2
    simp only [U, sliceA_r3, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, star_mul', Fin.sum_univ_two]
    ring
  have hMemA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
      UAᴴ * Y * UA ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    intro Y; constructor
    · rintro ⟨O, rfl⟩
      refine ⟨UBᴴ * O * UB, ?_⟩
      change sliceA_r3 ctx.ω.matrix (UBᴴ * O * UB) = UAᴴ * sliceA_r3 ctx'.ω.matrix O * UA
      rw [hSliceA O]
      simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
    · rintro ⟨O, hO⟩
      refine ⟨UB * O * UBᴴ, ?_⟩
      change sliceA_r3 ctx'.ω.matrix (UB * O * UBᴴ) = Y
      rw [hSliceA (UB * O * UBᴴ)]
      have hOB : UBᴴ * (UB * O * UBᴴ) * UB = O := by
        simp only [Matrix.mul_assoc, hUB.1, Matrix.mul_one]
        rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
      rw [hOB]
      have hO' : sliceA_r3 ctx.ω.matrix O = UAᴴ * Y * UA := hO
      rw [hO']
      simp only [Matrix.mul_assoc, hUA.2, Matrix.mul_one]
      rw [← Matrix.mul_assoc UA UAᴴ, hUA.2, Matrix.one_mul]
  have hMemB : ∀ Z : CMatrix Qubit Qubit, Z ∈ sliceSubspaceA_r3 ctx'.swap.ω.matrix ↔
      UBᴴ * Z * UB ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := by
    intro Z; constructor
    · rintro ⟨O, rfl⟩
      refine ⟨UAᴴ * O * UA, ?_⟩
      change sliceA_r3 ctx.swap.ω.matrix (UAᴴ * O * UA) = UBᴴ * sliceA_r3 ctx'.swap.ω.matrix O * UB
      rw [hSliceB O]
      simp only [Matrix.mul_assoc, hUB.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc UBᴴ UB, hUB.1, Matrix.one_mul]
    · rintro ⟨O, hO⟩
      refine ⟨UA * O * UAᴴ, ?_⟩
      change sliceA_r3 ctx'.swap.ω.matrix (UA * O * UAᴴ) = Z
      rw [hSliceB (UA * O * UAᴴ)]
      have hOA : UAᴴ * (UA * O * UAᴴ) * UA = O := by
        simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
        rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
      rw [hOA]
      have hO' : sliceA_r3 ctx.swap.ω.matrix O = UBᴴ * Z * UB := hO
      rw [hO']
      simp only [Matrix.mul_assoc, hUB.2, Matrix.mul_one]
      rw [← Matrix.mul_assoc UB UBᴴ, hUB.2, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, hMemA, hMemB, ?_⟩
  · intro X
    constructor <;> intro hX <;> refine ⟨fun j => ?_, hX.2⟩
    · rw [← hCE_eq j]; exact hX.1 j
    · rw [hCE_eq j]; exact hX.1 j
  · intro hNotB1 hB1'
    apply hNotB1
    rw [isDiagonalB1_iff_effects_diag] at hB1' ⊢
    intro k i j hij
    rw [← hCE_eq k]
    exact hB1' k i j hij
  · let φ : CMatrix Qubit Qubit ≃ₗ[ℂ] CMatrix Qubit Qubit :=
      { toFun := fun Y => UA * Y * UAᴴ
        invFun := fun Y => UAᴴ * Y * UA
        left_inv := fun Y => by
          simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
          rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
        right_inv := fun Y => by
          simp only [Matrix.mul_assoc, hUA.2, Matrix.mul_one]
          rw [← Matrix.mul_assoc UA UAᴴ, hUA.2, Matrix.one_mul]
        map_add' := fun Y₁ Y₂ => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c Y => by simp }
    have hMap : Submodule.map φ.toLinearMap (sliceSubspaceA_r3 ctx.ω.matrix) =
        sliceSubspaceA_r3 ctx'.ω.matrix := by
      ext Y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨Y₀, hY₀, rfl⟩
        rw [hMemA]
        change UAᴴ * (UA * Y₀ * UAᴴ) * UA ∈ _
        have hEq : UAᴴ * (UA * Y₀ * UAᴴ) * UA = Y₀ := by
          simp only [Matrix.mul_assoc, hUA.1, Matrix.mul_one]
          rw [← Matrix.mul_assoc UAᴴ UA, hUA.1, Matrix.one_mul]
        rwa [hEq]
      · intro hY
        refine ⟨UAᴴ * Y * UA, (hMemA Y).mp hY, ?_⟩
        change UA * (UAᴴ * Y * UA) * UAᴴ = Y
        simp only [Matrix.mul_assoc, hUA.2, Matrix.mul_one]
        rw [← Matrix.mul_assoc UA UAᴴ, hUA.2, Matrix.one_mul]
    rw [← hMap]
    exact LinearEquiv.finrank_map_eq φ (sliceSubspaceA_r3 ctx.ω.matrix)
  · intro word hWord
    refine ⟨?_, ?_⟩
    · intro l' hl'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      rw [localLetterConjAB_toMatrix UA UB hUA hUB l]
      change Vᴴ * (V * l.toMatrix * Vᴴ) * V ∈ ctx.G
      have hEq : Vᴴ * (V * l.toMatrix * Vᴴ) * V = l.toMatrix := by
        simp only [Matrix.mul_assoc, hV_unit.1, Matrix.mul_one]
        rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
      rw [hEq]; exact hWord l hl
    · intro ρM
      rw [localCircuit_conjAB UA UB hUA hUB word]
      have hInner : (V * localCircuit word * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ ρM) *
          (V * localCircuit word * Vᴴ)ᴴ =
          V * (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) * Vᴴ := by
        have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ ρM = V * (ctx.ω.matrix ⊗ₖ ρM) * Vᴴ := by
          simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hK]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit.1, Matrix.one_mul]
      change partialTraceRight ((V * localCircuit word * Vᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ ρM) *
        (V * localCircuit word * Vᴴ)ᴴ) = _
      rw [hInner]
      generalize localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ = Z
      ext p1 p2
      simp only [partialTraceRight, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hL : ∀ m : M,
          (∑ x : Path × M, (∑ y : Path × M, U p1 y.1 * (if m = y.2 then 1 else 0) * Z y x) *
            star (U p2 x.1 * (if m = x.2 then 1 else 0))) =
          ∑ q2, ∑ q1, U p1 q1 * Z (q1, m) (q2, m) * star (U p2 q2) := by
        intro m
        simp_rw [sum_prod_outer (α := Path) (β := M)]
        refine Finset.sum_congr rfl fun q2 _ => ?_
        rw [Finset.sum_eq_single m]
        · simp only [ite_true, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_eq_single m]
          · simp
          · intro m1 _ hm1; simp [Ne.symm hm1]
          · intro h; exact (h (Finset.mem_univ m)).elim
        · intro m2 _ hm2; simp [Ne.symm hm2]
        · intro h; exact (h (Finset.mem_univ m)).elim
      change (∑ m : M, ∑ x : Path × M, (∑ y : Path × M, U p1 y.1 * (if m = y.2 then 1 else 0) * Z y x) *
            star (U p2 x.1 * (if m = x.2 then 1 else 0))) = _
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by simp [U, Matrix.kroneckerMap_apply]

/-- **Simultaneous `r = 3` Indefinite-Kernel Frame (`N_A = diag(1, lamA), N_B = diag(1, lamB)`):**
For ANY `r = 3` `QuantumContext B`, there exist local `2×2` unitaries `UA, UB` and reals
`lamA, lamB ∈ [-1, 0)` such that in the locally conjugated context `ctx' = ctxConjLocalAB_r3 ctx UA UB`,
the `A`-slice subspace is EXACTLY `{Y | Y 0 0 + lamA * Y 1 1 = 0}` and the `B`-slice subspace is
EXACTLY `{Z | Z 0 0 + lamB * Z 1 1 = 0}`! -/
theorem r3_exists_indefinite_kernel_frame {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3) :
    ∃ (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
      (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) (lamA lamB : ℝ),
      -1 ≤ lamA ∧ lamA < 0 ∧ -1 ≤ lamB ∧ lamB < 0 ∧
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      (∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + (lamA : ℂ) * Y 1 1 = 0) ∧
      (∀ Z : CMatrix Qubit Qubit, Z ∈ sliceSubspaceA_r3 ctx'.swap.ω.matrix ↔
        Z 0 0 + (lamB : ℂ) * Z 1 1 = 0) := by
  obtain ⟨UA, lamA, hUA, hlamA_ge, hlamA_lt, hKerA⟩ := r3_exists_indefinite_kernel_A ctx.ω hr3
  have hr3B : Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) = 3 := by
    change Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix)) = 3
    rw [finrank_sliceSubspaceA_r3_swap, hr3]
  obtain ⟨UB, lamB, hUB, hlamB_ge, hlamB_lt, hKerB⟩ := r3_exists_indefinite_kernel_A ctx.swap.ω hr3B
  refine ⟨UA, UB, hUA, hUB, lamA, lamB, hlamA_ge, hlamA_lt, hlamB_ge, hlamB_lt, ?_⟩
  intro ctx'
  have hProps := ctxConjLocalAB_r3_props ctx UA UB hUA hUB
  -- Helper: any 3-dimensional subspace of `M_2(ℂ)` contained in the kernel of a nonzero linear
  -- functional `Y ↦ Y 0 0 + lam * Y 1 1` is EQUAL to that kernel!
  have hEqKer : ∀ (S : Submodule ℂ (CMatrix Qubit Qubit)) (lam : ℝ),
      Module.finrank ℂ S = 3 →
      (∀ Y ∈ S, Y 0 0 + (lam : ℂ) * Y 1 1 = 0) →
      ∀ Y : CMatrix Qubit Qubit, Y ∈ S ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0 := by
    intro S lam hRk hSub
    let φ : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
      { toFun := fun Y => Y 0 0 + (lam : ℂ) * Y 1 1
        map_add' := fun Y₁ Y₂ => by simp only [Matrix.add_apply]; ring
        map_smul' := fun c Y => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hLe : S ≤ LinearMap.ker φ := fun Y hY => hSub Y hY
    have hSurj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; intro z _
      refine ⟨Matrix.single 0 0 z, ?_⟩
      simp [φ]
    have hRN := LinearMap.finrank_range_add_finrank_ker φ
    have hDim4 : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
      rw [Module.finrank_matrix]; simp
    have hRkRg : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      rw [hSurj, finrank_top, Module.finrank_self]
    have hRkKer : Module.finrank ℂ (LinearMap.ker φ) = 3 := by omega
    have hEq : S = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hLe (by rw [hRk, hRkKer])
    intro Y; rw [hEq]; rfl
  constructor
  · refine hEqKer (sliceSubspaceA_r3 ctx'.ω.matrix) lamA (by rw [hProps.2.2.1, hr3]) ?_
    intro Y hY
    have hY0 := (hProps.2.2.2.1 Y).mp hY
    have h0 := hKerA (UAᴴ * Y * UA) hY0
    have hEq : UA * (UAᴴ * Y * UA) * UAᴴ = Y := by
      simp only [Matrix.mul_assoc, hUA.2, Matrix.mul_one]
      rw [← Matrix.mul_assoc UA UAᴴ, hUA.2, Matrix.one_mul]
    rwa [hEq] at h0
  · have hr3B' : Module.finrank ℂ (sliceSubspaceA_r3 ctx'.swap.ω.matrix) = 3 := by
      change Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx'.ω.matrix)) = 3
      rw [finrank_sliceSubspaceA_r3_swap, hProps.2.2.1, hr3]
    refine hEqKer (sliceSubspaceA_r3 ctx'.swap.ω.matrix) lamB hr3B' ?_
    intro Z hZ
    have hZ0 := (hProps.2.2.2.2.1 Z).mp hZ
    have h0 := hKerB (UBᴴ * Z * UB) hZ0
    have hEq : UB * (UBᴴ * Z * UB) * UBᴴ = Z := by
      simp only [Matrix.mul_assoc, hUB.2, Matrix.mul_one]
      rw [← Matrix.mul_assoc UB UBᴴ, hUB.2, Matrix.one_mul]
    rwa [hEq] at h0

/-- **Exact `r = 3` Slice-to-`L_ℂ(H)` Bridge:** For ANY `ctx : QuantumContext B` with Strict-B2 `H`,
ANY `g` with `localLiftA g ∈ ctx.G`, ANY `Y ∈ sliceSubspaceA_r3 ctx.ω.matrix`, and ANY `M_A`,
the `Y`-weighted partial trace `m2, m1 ↦ ∑ a1 a2, Y a1 a2 * (gᴴ (M_A ⊗ₖ 1) g) (a2, m2) (a1, m1)`
lies in `InStrictB2L H`! -/
theorem r3_localA_slice_in_L_complex {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (Y : CMatrix Qubit Qubit) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (MA : CMatrix Qubit Qubit) :
    InStrictB2L H (fun m2 m1 =>
      ∑ a1 : Qubit, ∑ a2 : Qubit,
        Y a1 a2 * (gᴴ * (MA ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a2, m2) (a1, m1)) := by
  let M := Qubit × B
  obtain ⟨OB, rfl⟩ := hY
  let K : CMatrix M M := fun m2 m1 =>
    ∑ a1 : Qubit, ∑ a2 : Qubit,
      sliceA_r3 ctx.ω.matrix OB a1 a2 * (gᴴ * (MA ⊗ₖ (1 : CMatrix M M)) * g) (a2, m2) (a1, m1)
  apply mem_L_complex_of_ann_kern H hDiag hNe K
  intro X hXd hTrH
  have hAnn0 := (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
  have hTr0 : Matrix.trace ((MA ⊗ₖ OB) *
      partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)) = 0 := by
    rw [hAnn0, Matrix.mul_zero, Matrix.trace_zero]
  have hEq : Matrix.trace (K * X) =
      Matrix.trace ((MA ⊗ₖ OB) *
        partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)) := by
    have hLHS : Matrix.trace (K * X) =
        ∑ m2 : M, ∑ m1 : M, ∑ a1', ∑ a2', ∑ b1, ∑ b2, ∑ a2, ∑ a1, ∑ m : M,
          MA a2 a1 * OB b2 b1 * g (a1, m) (a1', m1) * ctx.ω.matrix (a1', b1) (a2', b2) *
            X m1 m2 * (gᴴ) (a2', m2) (a2, m) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, K, sliceA_r3]
      refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2' _ => ?_
      have hU : (gᴴ * (MA ⊗ₖ (1 : CMatrix M M)) * g) (a2', m2) (a1', m1) =
          ∑ a2, ∑ a1, ∑ m : M, (gᴴ) (a2', m2) (a2, m) * MA a2 a1 * g (a1, m) (a1', m1) := by
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        change (∑ x : Qubit × M, (∑ y : Qubit × M, (gᴴ) (a2', m2) y * (MA y.1 x.1 * (if y.2 = x.2 then 1 else 0))) *
            g x (a1', m1)) = _
        simp_rw [sum_prod_outer (α := Qubit) (β := M)]
        have hStep : ∀ a1 (m : M),
            (∑ a2, ∑ m' : M, (gᴴ) (a2', m2) (a2, m') * (MA a2 a1 * (if m' = m then 1 else 0))) *
              g (a1, m) (a1', m1) =
            ∑ a2, (gᴴ) (a2', m2) (a2, m) * MA a2 a1 * g (a1, m) (a1', m1) := by
          intro a1 m
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [ite_true, mul_one, mul_assoc]
          · intro m' _ hm'; simp [hm']
          · intro h; exact (h (Finset.mem_univ m)).elim
        simp_rw [hStep]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      change ((∑ b1, ∑ b2, ctx.ω.matrix (a1', b1) (a2', b2) * OB b2 b1) *
        (gᴴ * (MA ⊗ₖ (1 : CMatrix M M)) * g) (a2', m2) (a1', m1)) * X m1 m2 = _
      rw [hU]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun m _ => by ring
    have hRHS : Matrix.trace ((MA ⊗ₖ OB) *
          partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)) =
        ∑ a2, ∑ b2, ∑ a1, ∑ b1, ∑ m : M, ∑ a2', ∑ m2 : M, ∑ a1', ∑ m1 : M,
          MA a2 a1 * OB b2 b1 * g (a1, m) (a1', m1) * ctx.ω.matrix (a1', b1) (a2', b2) *
            X m1 m2 * (gᴴ) (a2', m2) (a2, m) := by
      have hEntry : ∀ a1 b1 a2 b2 (m : M),
          (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) ((a1, b1), m) ((a2, b2), m) =
          ∑ a2', ∑ m2 : M, ∑ a1', ∑ m1 : M,
            g (a1, m) (a1', m1) * ctx.ω.matrix (a1', b1) (a2', b2) * X m1 m2 * (gᴴ) (a2', m2) (a2, m) := by
        intro a1 b1 a2 b2 m
        simp only [Matrix.mul_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose,
          Matrix.kroneckerMap_apply]
        simp_rw [sum_prod_outer (α := Path) (β := Qubit × B), sum_prod_outer (α := Qubit) (β := Qubit),
          HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
        refine Finset.sum_congr rfl fun a2' _ => ?_
        rw [Finset.sum_eq_single b2]
        · simp only [ite_true]
          refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1' _ => ?_
          rw [Finset.sum_eq_single b1]
          · simp only [ite_true, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m1 _ => by ring
          · intro b1' _ hb1'
            exact Finset.sum_eq_zero fun m1 _ => by simp [Ne.symm hb1']
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · intro b2' _ hb2'
          exact Finset.sum_eq_zero fun m2 _ => by simp [hb2']
        · intro h; exact (h (Finset.mem_univ b2)).elim
      generalize hW : localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ = W
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        partialTraceRight]
      simp_rw [sum_prod_outer (α := Qubit) (β := Qubit)]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ =>
        Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hW, hEntry a1 b1 a2 b2 m]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2' _ => Finset.sum_congr rfl fun m2 _ =>
        Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun m1 _ => by ring
    rw [hLHS, hRHS]
    let f : M → M → Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → M → ℂ :=
      fun m2 m1 a1' a2' b1 b2 a2 a1 m =>
        MA a2 a1 * OB b2 b1 * g (a1, m) (a1', m1) * ctx.ω.matrix (a1', b1) (a2', b2) *
          X m1 m2 * (gᴴ) (a2', m2) (a2, m)
    change ∑ m2 : M, ∑ m1 : M, ∑ a1', ∑ a2', ∑ b1, ∑ b2, ∑ a2, ∑ a1, ∑ m : M, f m2 m1 a1' a2' b1 b2 a2 a1 m =
      ∑ a2, ∑ b2, ∑ a1, ∑ b1, ∑ m : M, ∑ a2', ∑ m2 : M, ∑ a1', ∑ m1 : M, f m2 m1 a1' a2' b1 b2 a2 a1 m
    let T1 := M × M × Qubit × Qubit × Qubit × Qubit × Qubit × Qubit × M
    let T2 := Qubit × Qubit × Qubit × Qubit × M × Qubit × M × Qubit × M
    let e : T1 ≃ T2 :=
      { toFun := fun ⟨m2, m1, a1', a2', b1, b2, a2, a1, m⟩ => ⟨a2, b2, a1, b1, m, a2', m2, a1', m1⟩
        invFun := fun ⟨a2, b2, a1, b1, m, a2', m2, a1', m1⟩ => ⟨m2, m1, a1', a2', b1, b2, a2, a1, m⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hS1 : (∑ x : T1, f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) =
        ∑ m2 : M, ∑ m1 : M, ∑ a1', ∑ a2', ∑ b1, ∑ b2, ∑ a2, ∑ a1, ∑ m : M, f m2 m1 a1' a2' b1 b2 a2 a1 m := by
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]
    have hS2 : (∑ y : T2, f y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.1 y.2.1 y.1 y.2.2.1 y.2.2.2.2.1) =
        ∑ a2, ∑ b2, ∑ a1, ∑ b1, ∑ m : M, ∑ a2', ∑ m2 : M, ∑ a1', ∑ m1 : M, f m2 m1 a1' a2' b1 b2 a2 a1 m := by
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_prod_outer]
    rw [← hS1, ← hS2]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hEq, hTr0]

/-- **Literal `QuantumContext B` → `R3BlockFamily (Qubit × B) H lamA` Extraction:**
In the `N_A = diag(1, lamA)` frame, EVERY `A`-local gate `g` (`localLiftA g ∈ ctx.G`) directly
produces a complete `R3BlockFamily (Qubit × B) H lamA` whose `(A, B, E)` blocks are the EXACT
`2×2` blocks of `gᴴ * (pauliVec v ⊗ₖ 1) * g`! -/
noncomputable def r3BlockFamily_of_ctx_localA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lamA : ℝ)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    { F : R3BlockFamily (Qubit × B) H lamA //
      (∀ v m1 m2, F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (0, m1) (0, m2)) ∧
      (∀ v m1 m2, F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (0, m1) (1, m2)) ∧
      (∀ v m1 m2, F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (1, m1) (1, m2)) } := by
  let M := Qubit × B
  have hgU : gᴴ * g = 1 ∧ g * gᴴ = 1 :=
    ⟨localLiftA_unitary_left g (ctx.hG_unit _ hg).1, localLiftA_unitary_right g (ctx.hG_unit _ hg).2⟩
  let U : (Fin 3 → ℝ) → CMatrix (Qubit × M) (Qubit × M) := fun v => gᴴ * (pauliVec v ⊗ₖ 1) * g
  have hU_add : ∀ u v : Fin 3 → ℝ, U (u + v) = U u + U v := fun u v => by
    have hP : pauliVec (u + v) = pauliVec u + pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.add_apply] <;> ring
    have hK : (pauliVec u + pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        pauliVec u ⊗ₖ (1 : CMatrix M M) + pauliVec v ⊗ₖ (1 : CMatrix M M) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    simp only [U, hP, hK, Matrix.mul_add, Matrix.add_mul]
  have hU_smul : ∀ (r : ℝ) (v : Fin 3 → ℝ), U (r • v) = (r : ℂ) • U v := fun r v => by
    have hP : pauliVec (r • v) = (r : ℂ) • pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.smul_apply, smul_eq_mul] <;> ring
    have hK : ((r : ℂ) • pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        (r : ℂ) • (pauliVec v ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    simp only [U, hP, hK, Matrix.mul_smul, Matrix.smul_mul]
  have hU_herm : ∀ v : Fin 3 → ℝ, (U v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]
    have hPv : (pauliVec v)ᴴ = pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv, Matrix.mul_assoc]
  have hU_mul : ∀ u v : Fin 3 → ℝ,
      U u * U v = ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix (Qubit × M) (Qubit × M)) +
        Complex.I • U (vec3Cross u v) := fun u v => by
    have h1 : U u * U v = gᴴ * ((pauliVec u * pauliVec v) ⊗ₖ (1 : CMatrix M M)) * g := by
      simp only [U, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g gᴴ, hgU.2, Matrix.one_mul]
      rw [← Matrix.mul_assoc (pauliVec u ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [h1, pauliVec_mul]
    have hK : (((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) +
        Complex.I • pauliVec (vec3Cross u v)) ⊗ₖ (1 : CMatrix M M) =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix (Qubit × M) (Qubit × M)) +
        Complex.I • (pauliVec (vec3Cross u v) ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp [ha, hm]
    rw [hK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hgU.1]
  let Afun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (0, m1) (0, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  let Bfun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (0, m1) (1, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  let Efun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (1, m1) (1, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  have hBadj : ∀ v m1 m2, (Bfun v)ᴴ m1 m2 = U v (1, m1) (0, m2) := fun v m1 m2 => by
    simpa [Bfun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (1, m1)) (0, m2)
  have hAherm : ∀ v, (Afun v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]; ext m1 m2
    simpa [Afun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (0, m1)) (0, m2)
  have hEherm : ∀ v, (Efun v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]; ext m1 m2
    simpa [Efun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (1, m1)) (1, m2)
  -- Extract `B v ∈ L_ℂ(H)` via `Y = Matrix.single 1 0 1 ∈ sliceSubspaceA_r3`:
  have hB_inL : ∀ v : Fin 3 → ℝ, InStrictB2L H (Bfun v) := by
    intro v
    have hY : Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
      rw [hSlice]; simp
    have hL := r3_localA_slice_in_L_complex ctx H hDiag hNe hKern g hg _ hY (pauliVec v)
    have hEq : (fun m2 m1 => ∑ a1 : Qubit, ∑ a2 : Qubit,
        Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) a1 a2 * U v (a2, m2) (a1, m1)) = Bfun v := by
      ext m2 m1; simp [Bfun, Fin.sum_univ_two]
    rwa [hEq] at hL
  -- Extract `E v - lamA • A v ∈ L_ℝ(H)` via `Y = diag(-lamA, 1) ∈ sliceSubspaceA_r3`:
  have hK_inLR : ∀ v : Fin 3 → ℝ, InStrictB2LReal H (Efun v - (lamA : ℂ) • Afun v) := by
    intro v
    let YK : CMatrix Qubit Qubit := Matrix.diagonal ![-(lamA : ℂ), (1 : ℂ)]
    have hY : YK ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
      rw [hSlice]; simp [YK]
    have hL := r3_localA_slice_in_L_complex ctx H hDiag hNe hKern g hg YK hY (pauliVec v)
    have hEq : (fun m2 m1 => ∑ a1 : Qubit, ∑ a2 : Qubit, YK a1 a2 * U v (a2, m2) (a1, m1)) =
        Efun v - (lamA : ℂ) • Afun v := by
      ext m2 m1; simp [YK, Efun, Afun, Fin.sum_univ_two]; ring
    rw [hEq] at hL
    have hHermK : (Efun v - (lamA : ℂ) • Afun v).IsHermitian := by
      rw [Matrix.IsHermitian]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, (hEherm v).eq, (hAherm v).eq]
      simp
    exact mem_L_real_of_herm_ann_kern H hH hDiag hNe _ hHermK hL
  -- Since `H ≠ 0` and `∀ i, H i i = 0`, pick a fixed off-diagonal pivot `(i0, j0)` with `H i0 j0 ≠ 0`
  -- to construct linear coefficient maps `DK, cK, DB, b` canonically (zero choice-nonlinearity)!
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  let i0 : M := Classical.choose hPair
  let j0 : M := Classical.choose (Classical.choose_spec hPair)
  have hij0 : i0 ≠ j0 ∧ H i0 j0 ≠ 0 := Classical.choose_spec (Classical.choose_spec hPair)
  let DKlin : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun v i => ((Efun v - (lamA : ℂ) • Afun v) i i).re
      map_add' := fun u v => by ext i; simp [map_add]; ring
      map_smul' := fun r v => by ext i; simp [map_smul, Complex.real_smul]; ring }
  let cKlin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (((Efun v - (lamA : ℂ) • Afun v) i0 j0) / H i0 j0).re
      map_add' := fun u v => by
        simp only [map_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_sub_add_comm, mul_add, add_div, Complex.add_re]
      map_smul' := fun r v => by
        simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
          RingHom.id_apply]
        have h1 : ((r : ℂ) * Efun v i0 j0 - (lamA : ℂ) * ((r : ℂ) * Afun v i0 j0)) / H i0 j0 =
            (r : ℂ) * ((Efun v i0 j0 - (lamA : ℂ) * Afun v i0 j0) / H i0 j0) := by ring
        rw [h1]; simp }
  let DBlin : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℂ) :=
    { toFun := fun v i => Bfun v i i
      map_add' := fun u v => by ext i; simp [map_add]
      map_smul' := fun r v => by ext i; simp [map_smul, Complex.real_smul] }
  let blin : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => Bfun v i0 j0 / H i0 j0
      map_add' := fun u v => by simp [map_add, add_div]
      map_smul' := fun r v => by simp [map_smul, Complex.real_smul, mul_div_assoc] }
  have hK_eq : ∀ v, Efun v - (lamA : ℂ) • Afun v =
      Matrix.diagonal (fun i => (DKlin v i : ℂ)) + (cKlin v : ℂ) • H := by
    intro v
    obtain ⟨d, c, hdc⟩ := hK_inLR v
    have hd : ∀ i, DKlin v i = d i := fun i => by
      have h := congrFun (congrFun hdc i) i
      simp only [DKlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, ite_true, Matrix.smul_apply, hDiag i, smul_eq_mul, mul_zero,
        add_zero, Complex.ofReal_re]
    have hc : cKlin v = c := by
      have h := congrFun (congrFun hdc i0) j0
      simp only [cKlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, hij0.1, ite_false, zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_right₀ _ hij0.2, Complex.ofReal_re]
    simp_rw [hd, hc]; exact hdc
  have hB_eq : ∀ v, Bfun v = Matrix.diagonal (DBlin v) + blin v • H := by
    intro v
    obtain ⟨d, c, hdc⟩ := hB_inL v
    have hd : ∀ i, DBlin v i = d i := fun i => by
      have h := congrFun (congrFun hdc i) i
      simp only [DBlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, ite_true, Matrix.smul_apply, hDiag i, smul_eq_mul, mul_zero,
        add_zero]
    have hc : blin v = c := by
      have h := congrFun (congrFun hdc i0) j0
      simp only [blin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, hij0.1, ite_false, zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_right₀ _ hij0.2]
    have hd' : DBlin v = d := funext hd
    rw [hd', hc]; exact hdc
  -- Block multiplication helpers from `hU_mul`:
  have hBlk00 : ∀ u v : Fin 3 → ℝ,
      Afun u * Afun v + Bfun u * (Bfun v)ᴴ =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix M M) + Complex.I • Afun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (0, m1)) (0, m2)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, smul_eq_mul] at h
    rw [sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hBadj]
    exact h
  have hBlk11 : ∀ u v : Fin 3 → ℝ,
      (Bfun u)ᴴ * Bfun v + Efun u * Efun v =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix M M) + Complex.I • Efun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (1, m1)) (1, m2)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, smul_eq_mul] at h
    rw [sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hBadj]
    exact h
  have hBlk01 : ∀ u v : Fin 3 → ℝ,
      Afun u * Bfun v + Bfun u * Efun v = Complex.I • Bfun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (0, m1)) (1, m2)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, zero_ne_one, false_and, ite_false, mul_zero, zero_add, smul_eq_mul] at h
    rw [sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact h
  have hCrossSelf : ∀ v : Fin 3 → ℝ, vec3Cross v v = 0 := fun v => by
    ext k; fin_cases k <;> simp [vec3Cross] <;> ring
  have hCrossAntisym : ∀ u v : Fin 3 → ℝ, vec3Cross v u = -vec3Cross u v := fun u v => by
    ext k; fin_cases k <;> simp [vec3Cross] <;> ring
  refine ⟨{
    hH_herm := hH
    hH_diag := hDiag
    A := Afun
    B := Bfun
    E := Efun
    A_herm := hAherm
    E_herm := hEherm
    DK := DKlin
    cK := cKlin
    DB := DBlin
    b := blin
    hK := hK_eq
    hB := hB_eq
    hSq00 := fun v => by rw [hBlk00 v v, hCrossSelf v, map_zero, smul_zero, add_zero]
    hSq11 := fun v => by rw [hBlk11 v v, hCrossSelf v, map_zero, smul_zero, add_zero]
    hSq01 := fun v => by rw [hBlk01 v v, hCrossSelf v, map_zero, smul_zero]
    hProd00 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk00 v₁ v₂, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add, hONB.2.2.2.2.2.2]
    hProd11 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk11 v₁ v₂, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add, hONB.2.2.2.2.2.2]
    hProd01 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk01 v₁ v₂, hONB.2.2.2.2.2.2]
    hAnti00 := fun v₁ v₂ v₃ hONB => by
      have h1 := hBlk00 v₁ v₂
      have h2 := hBlk00 v₂ v₁
      rw [hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add] at h1
      rw [vec3Dot_comm, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add,
        hCrossAntisym v₁ v₂, map_neg, smul_neg] at h2
      ext i j
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination e1 + e2
    hAnti01 := fun v₁ v₂ v₃ hONB => by
      have h1 := hBlk01 v₁ v₂
      have h2 := hBlk01 v₂ v₁
      rw [hCrossAntisym v₁ v₂, map_neg, smul_neg] at h2
      ext i j
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination e1 + e2
  }, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end R3NormalFormAndBlockFamily

/-! ### Section 3: 5-Line Anticommutator Kill, Pure-Choi / Tilted Lift, All-M-Diagonal Word PPT, & Complete Equatorial Classification -/

section R3OneSiteClassificationAndUniversalTools

/-- **5-Line Anticommutator Kill in `L_ℂ(H)`:**
For ANY Hermitian zero-diagonal `H : CMatrix M M`, if `Q = diag(DQ) + cQ • H` (with real `DQ, cQ`)
and `B = diag(DB) + b • H` satisfy `Q * B = B` and `B * Q = -B`, then `B = 0` unconditionally! -/
theorem anticomm_inLC_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (DQ : M → ℝ) (cQ : ℝ) (DB : M → ℂ) (b : ℂ)
    (Q B : CMatrix M M)
    (hQ : Q = Matrix.diagonal (fun i => (DQ i : ℂ)) + (cQ : ℂ) • H)
    (hB : B = Matrix.diagonal DB + b • H)
    (hQB : Q * B = B) (hBQ : B * Q = -B) :
    B = 0 := by
  have hH_sym : ∀ i j, star (H j i) = H i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq i) j
  have hDiagEq : ∀ i : M, (Q * B) i i = (B * Q) i i := by
    intro i
    rw [hQ, hB]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hH_diag k]; ring
    · have hik : i ≠ k := Ne.symm hki; simp [hki, hik]; ring
  have hDB0 : ∀ i : M, DB i = 0 := by
    intro i
    have h1 := congrFun (congrFun hQB i) i
    have h2 := congrFun (congrFun hBQ i) i
    have h3 := hDiagEq i
    have hBii : B i i = DB i := by rw [hB]; simp [hH_diag i]
    simp only [Matrix.neg_apply] at h2
    rw [hBii] at h1 h2
    have h2DB : (2 : ℂ) * DB i = 0 := by linear_combination h3 - h1 + h2
    exact (mul_eq_zero.mp h2DB).resolve_left (by norm_num)
  have hB_eq : B = b • H := by
    rw [hB]; ext i j; simp [Matrix.diagonal_apply, hDB0]
  by_cases hb : b = 0
  · rw [hB_eq, hb, zero_smul]
  · by_cases hH0 : H = 0
    · rw [hB_eq, hH0, smul_zero]
    · exfalso
      have hQH : Q * H = H := by
        have h1 : b • (Q * H) = b • H := by rw [← Matrix.mul_smul, ← hB_eq, hQB]
        ext i j
        have e := congrFun (congrFun h1 i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at e
        have hSub : b * ((Q * H) i j - H i j) = 0 := by linear_combination e
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hb)
      have hHQ : H * Q = -H := by
        have h1 : b • (H * Q) = b • (-H) := by rw [← Matrix.smul_mul, ← hB_eq, hBQ, hB_eq, smul_neg]
        ext i j
        have e := congrFun (congrFun h1 i) j
        simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at e
        have hSub : b * ((H * Q) i j - (-H i j)) = 0 := by linear_combination e
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hb)
      -- Pick an edge `(i, j)` with `H i j ≠ 0`:
      have hEdge : ∃ i j : M, i ≠ j ∧ H i j ≠ 0 := by
        by_contra h; push_neg at h; apply hH0; ext i j
        by_cases hij : i = j
        · subst hij; exact hH_diag i
        · exact h i j hij
      obtain ⟨i, j, hij, hHij⟩ := hEdge
      -- Diagonal `(Q * H) i i = cQ * (H^2) i i = H i i = 0`, and `(H^2) i i = ∑ k, |H i k|^2 > 0` → `cQ = 0`!
      have hH2_pos : 0 < ((H * H) i i).re := by
        have hSum : ((H * H) i i).re = ∑ k : M, Complex.normSq (H k i) := by
          simp only [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hH_sym i k, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hSum]
        have hHji : H j i ≠ 0 := by
          intro h0; apply hHij; rw [← hH_sym i j, h0, star_zero]
        have hMem : j ∈ (Finset.univ : Finset M) := Finset.mem_univ j
        have hPos : 0 < Complex.normSq (H j i) := Complex.normSq_pos.mpr hHji
        exact lt_of_lt_of_le hPos (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (H k i)) hMem)
      have hcQ0 : cQ = 0 := by
        have hQHi := congrFun (congrFun hQH i) i
        rw [hQ] at hQHi
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          smul_eq_mul, hH_diag i] at hQHi
        have hEval : (∑ k : M, ((if i = k then (DQ i : ℂ) else 0) + (cQ : ℂ) * H i k) * H k i) =
            (cQ : ℂ) * (H * H) i i := by
          have hT : ∀ k : M, ((if i = k then (DQ i : ℂ) else 0) + (cQ : ℂ) * H i k) * H k i =
              (cQ : ℂ) * (H i k * H k i) := by
            intro k; by_cases hik : i = k
            · subst hik; simp [hH_diag i]
            · simp [hik]; ring
          simp_rw [hT, ← Finset.mul_sum]; rfl
        rw [hEval] at hQHi
        have hRe := congrArg Complex.re hQHi
        have hH2_im : ((H * H) i i).im = 0 := by
          simp only [Matrix.mul_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [← hH_sym i k, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.zero_re] at hRe
        exact (mul_eq_zero.mp hRe).resolve_right hH2_pos.ne'
      -- Now `Q = diag(DQ)`: `(Q * H) i j = DQ i * H i j = H i j` AND `(H * Q) j i = H j i * DQ i = -H j i`!
      have hQdiag : Q = Matrix.diagonal (fun k => (DQ k : ℂ)) := by
        rw [hQ, hcQ0, Complex.ofReal_zero, zero_smul, add_zero]
      have h1 := congrFun (congrFun hQH i) j
      have h2 := congrFun (congrFun hHQ j) i
      rw [hQdiag] at h1 h2
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at h1 h2
      have hDQ1 : (DQ i : ℂ) = 1 := by
        have hSub : ((DQ i : ℂ) - 1) * H i j = 0 := by linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hHij)
      have hHji : H j i ≠ 0 := by
        intro h0; apply hHij; rw [← hH_sym i j, h0, star_zero]
      have hDQm1 : (DQ i : ℂ) = -1 := by
        have hSub : H j i * ((DQ i : ℂ) + 1) = 0 := by linear_combination h2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hSub).resolve_left hHji)
      have hContra : (1 : ℂ) = -1 := hDQ1.symm.trans hDQm1
      norm_num at hContra

/-- **Pure-Choi Property for an `A`-Local Unitary `g`:** Every `2×2` block of `gᴴ (M_A ⊗ 1) g`
lies in `L_ℂ(H)` for every `2×2` matrix `M_A`. -/
def IsPureChoiA {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∀ (MA : CMatrix Qubit Qubit) (a1 a2 : Qubit),
    InStrictB2L H (fun m1 m2 => (gᴴ * (MA ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2))

/-- Exact equivalence between `IsPureChoiA` and `A(v), E(v) ∈ L_ℂ(H)` for all Pauli directions `v`
(given `B(v) ∈ L_ℂ(H)` from `R3BlockFamily`). -/
theorem isPureChoiA_of_pauli_blocks_in_L {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgU : gᴴ * g = 1)
    (hPauli : ∀ (v : Fin 3 → ℝ) (a1 a2 : Qubit),
      InStrictB2L H (fun m1 m2 => (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2))) :
    IsPureChoiA H g := by
  intro MA a1 a2
  -- Decompose ANY `2 × 2` complex matrix `MA` as `c0 • 1 + cx • X + cy • Y + cz • Z`!
  let c0 : ℂ := (MA 0 0 + MA 1 1) / 2
  let cx : ℂ := (MA 0 1 + MA 1 0) / 2
  let cy : ℂ := Complex.I * (MA 0 1 - MA 1 0) / 2
  let cz : ℂ := (MA 0 0 - MA 1 1) / 2
  have hMA : MA = c0 • (1 : CMatrix Qubit Qubit) + cx • pauliVec ![1, 0, 0] +
      cy • pauliVec ![0, 1, 0] + cz • pauliVec ![0, 0, 1] := by
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliVec,
        pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero, c0, cx, cy, cz,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add, add_zero] <;>
      (ring_nf; simp [Complex.I_sq]; ring)
  have hId : InStrictB2L H (fun m1 m2 => (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hgU]
    by_cases ha : a1 = a2
    · subst ha
      refine ⟨fun _ => 1, 0, ?_⟩
      ext m1 m2; simp [Matrix.one_apply]
    · refine ⟨0, 0, ?_⟩
      ext m1 m2; simp [ha]
  -- Linearity of `MA ↦ block (a1, a2) of gᴴ (MA ⊗ 1) g`:
  have hLin : (fun m1 m2 => (gᴴ * (MA ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) =
      c0 • (fun m1 m2 => (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) +
      cx • (fun m1 m2 => (gᴴ * (pauliVec ![1, 0, 0] ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) +
      cy • (fun m1 m2 => (gᴴ * (pauliVec ![0, 1, 0] ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) +
      cz • (fun m1 m2 => (gᴴ * (pauliVec ![0, 0, 1] ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2)) := by
    have hK : ∀ (A B : CMatrix Qubit Qubit),
        (A + B) ⊗ₖ (1 : CMatrix M M) = A ⊗ₖ (1 : CMatrix M M) + B ⊗ₖ (1 : CMatrix M M) := by
      intro A B; ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hKs : ∀ (c : ℂ) (A : CMatrix Qubit Qubit),
        (c • A) ⊗ₖ (1 : CMatrix M M) = c • (A ⊗ₖ (1 : CMatrix M M)) := by
      intro c A; ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hMA, hK, hK, hK, hKs, hKs, hKs, hKs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext m1 m2; simp
  rw [hLin]
  exact inStrictB2L_add (inStrictB2L_add (inStrictB2L_add
    (inStrictB2L_smul c0 hId) (inStrictB2L_smul cx (hPauli ![1, 0, 0] a1 a2)))
    (inStrictB2L_smul cy (hPauli ![0, 1, 0] a1 a2)))
    (inStrictB2L_smul cz (hPauli ![0, 0, 1] a1 a2))

/-- **Tilted `r = 3` (`lamA ∈ (-1, 0)`) → Unconditional `IsPureChoiA` for EVERY `g ∈ G_A`!**
Direct 15-line wire of `theorem_4A_tilted_nonchoi_vanishes` to literal `QuantumContext B`. -/
theorem r3_tilted_isPureChoiA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lamA : ℝ) (_hlam_ge : -1 ≤ lamA) (hlam_lt : lamA < 0) (hTilted : lamA ≠ -1)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    IsPureChoiA H g := by
  let hF := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern lamA hSlice g hg
  let F := hF.1
  have hlam2 : lamA ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h1 | h1
    · linarith
    · exact hTilted h1
  have h4A := F.theorem_4A_tilted_nonchoi_vanishes hlam2
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  apply isPureChoiA_of_pauli_blocks_in_L H g hgU
  intro v a1 a2
  have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
  have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
  · -- `(0, 0)` block = `F.A v`:
    refine ⟨fun i => F.A v i i, (-(F.cK v / (1 + lamA)) : ℝ), ?_⟩
    ext m1 m2
    have hEq := hF.2.1 v m1 m2
    dsimp only [F] at hEq ⊢
    rw [← hEq]
    by_cases hm : m1 = m2
    · subst hm; simp [hDiag m1]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply, hm, ite_false, zero_add,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg]
      exact (h4A v m1 m2 hm).1
  · -- `(0, 1)` block = `F.B v`:
    refine ⟨F.DB v, F.b v, ?_⟩
    ext m1 m2
    have hEq := hF.2.2.1 v m1 m2
    dsimp only [F] at hEq ⊢
    rw [← hEq, hF.1.hB v]
  · -- `(1, 0)` block = `(F.B v)ᴴ`:
    have h10 : (fun m1 m2 => (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (1, m1) (0, m2)) =
        (F.B v)ᴴ := by
      have hPv : (pauliVec v)ᴴ = pauliVec v := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
      have hUh : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g).IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv, Matrix.mul_assoc]
      ext m1 m2
      rw [Matrix.conjTranspose_apply, hF.2.2.1 v m2 m1]
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hUh.eq (1, m1)) (0, m2)).symm
    rw [h10]
    exact inStrictB2L_conjTranspose hH ⟨F.DB v, F.b v, F.hB v⟩
  · -- `(1, 1)` block = `F.E v`:
    refine ⟨fun i => F.E v i i, ((F.cK v / (1 + lamA)) : ℝ), ?_⟩
    ext m1 m2
    have hEq := hF.2.2.2 v m1 m2
    dsimp only [F] at hEq ⊢
    rw [← hEq]
    by_cases hm : m1 = m2
    · subst hm; simp [hDiag m1]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply, hm, ite_false, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      exact (h4A v m1 m2 hm).2

/-- A `LocalLetter B` is mediator-diagonal (`M`-diagonal) if it has zero transitions between
distinct mediator basis states `m1 ≠ m2`. -/
def IsMDiagLetter {B : Type*} : LocalLetter B → Prop
  | .siteA U => ∀ a1 a2 m1 m2, m1 ≠ m2 → U (a1, m1) (a2, m2) = 0
  | .siteB U => ∀ b1 b2 m1 m2, m1 ≠ m2 → U (b1, m1) (b2, m2) = 0

/-- **Universal All-`M`-Diagonal Arbitrary-Word PPT Theorem (Zero Rank Hypothesis!):**
If EVERY letter in `word` is mediator-diagonal (`IsMDiagLetter`), then `localCircuit word` is a
controlled product unitary `∑_m (U_m ⊗ₖ V_m) ⊗ₖ |m⟩⟨m|`, so for EVERY separable two-qubit density
`ω` and EVERY PSD mediator matrix `ρM`, the output `partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * ...)`
is unconditionally PPT! -/
theorem all_mdiag_word_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ω : Density Path) (hSep : Classification.SeparableMatrix ω.matrix)
    (word : List (LocalLetter B)) (hDiagWord : ∀ l ∈ word, IsMDiagLetter l)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  -- Step 1: By induction on `word`, `localCircuit word` has controlled product form `∑_m (UA m ⊗ UB m) ⊗ |m⟩⟨m|`.
  have hCtrl : ∃ (UA UB : M → CMatrix Qubit Qubit),
      ∀ (p1 p2 : Path) (m1 m2 : M),
        localCircuit word (p1, m1) (p2, m2) =
          if m1 = m2 then UA m1 p1.1 p2.1 * UB m1 p1.2 p2.2 else 0 := by
    induction word with
    | nil =>
      refine ⟨fun _ => 1, fun _ => 1, fun ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 => ?_⟩
      simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m1 = m2 <;> by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [hm, ha, hb]
    | cons l s ih =>
      obtain ⟨UA, UB, hS⟩ := ih (fun l' hl' => hDiagWord l' (List.mem_cons_of_mem l hl'))
      have hl := hDiagWord l (List.mem_cons_self ..)
      cases l with
      | siteA U =>
        let uA : M → CMatrix Qubit Qubit := fun m a1 a2 => U (a1, m) (a2, m)
        refine ⟨fun m => UA m * uA m, UB, fun ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_prod_outer (α := Path) (β := M)]
        simp_rw [sum_prod_outer (α := Qubit) (β := Qubit),
          HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, hS]
        by_cases hm : m1 = m2
        · subst hm
          simp only [ite_true]
          have hStep : ∀ a' b',
              (∑ m' : M, (if m1 = m' then UA m1 a1 a' * UB m1 b1 b' else 0) *
                (if b' = b2 then U (a', m') (a2, m1) else 0)) =
              (UA m1 a1 a' * UB m1 b1 b') * (if b' = b2 then uA m1 a' a2 else 0) := by
            intro a' b'
            rw [Finset.sum_eq_single m1]
            · simp [uA]
            · intro m' _ hm'; simp [Ne.symm hm']
            · intro h; exact (h (Finset.mem_univ m1)).elim
          simp_rw [hStep]
          have hSumB : ∀ a',
              (∑ b', (UA m1 a1 a' * UB m1 b1 b') * (if b' = b2 then uA m1 a' a2 else 0)) =
              (UA m1 a1 a' * uA m1 a' a2) * UB m1 b1 b2 := by
            intro a'
            rw [Finset.sum_eq_single b2]
            · simp; ring
            · intro b' _ hb'; simp [hb']
            · intro h; exact (h (Finset.mem_univ b2)).elim
          simp_rw [hSumB, ← Finset.sum_mul]
        · simp only [hm, ite_false]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
            Finset.sum_eq_zero fun m' _ => ?_
          by_cases hm1 : m1 = m'
          · subst hm1
            simp only [ite_true]
            split_ifs with hb
            · rw [hl a' a2 m1 m2 hm, mul_zero]
            · rw [mul_zero]
          · simp [hm1]
      | siteB U =>
        let uB : M → CMatrix Qubit Qubit := fun m b1 b2 => U (b1, m) (b2, m)
        refine ⟨UA, fun m => UB m * uB m, fun ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_prod_outer (α := Path) (β := M)]
        simp_rw [sum_prod_outer (α := Qubit) (β := Qubit),
          HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hS]
        by_cases hm : m1 = m2
        · subst hm
          simp only [ite_true]
          have hStep : ∀ a' b',
              (∑ m' : M, (if m1 = m' then UA m1 a1 a' * UB m1 b1 b' else 0) *
                (if a' = a2 then U (b', m') (b2, m1) else 0)) =
              (UA m1 a1 a' * UB m1 b1 b') * (if a' = a2 then uB m1 b' b2 else 0) := by
            intro a' b'
            rw [Finset.sum_eq_single m1]
            · simp [uB]
            · intro m' _ hm'; simp [Ne.symm hm']
            · intro h; exact (h (Finset.mem_univ m1)).elim
          simp_rw [hStep]
          rw [Finset.sum_eq_single a2]
          · simp only [ite_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => by ring
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b' _ => by simp [ha']
          · intro h; exact (h (Finset.mem_univ a2)).elim
        · simp only [hm, ite_false]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
            Finset.sum_eq_zero fun m' _ => ?_
          by_cases hm1 : m1 = m'
          · subst hm1
            simp only [ite_true]
            split_ifs with ha
            · rw [hl b' b2 m1 m2 hm, mul_zero]
            · rw [mul_zero]
          · simp [hm1]
  obtain ⟨UA, UB, hW⟩ := hCtrl
  -- Step 2: Evaluate `partialTraceRight (W (ω ⊗ ρM) Wᴴ) = ∑ m, ρM m m • (UA m ⊗ UB m) ω (UA m ⊗ UB m)ᴴ`:
  have hOut : partialTraceRight (localCircuit word * (ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      ∑ m : Qubit × B, (ρM m m) • ((UA m ⊗ₖ UB m) * ω.matrix * (UA m ⊗ₖ UB m)ᴴ) := by
    ext p1 p2
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_prod_outer (α := Path) (β := Qubit × B)]
    have hStep1 : ∀ q2 : Path,
        (∑ m2 : Qubit × B,
          (∑ x : Path × (Qubit × B), localCircuit word (p1, m) x * (ω.matrix x.1 q2 * ρM x.2 m2)) *
          star (localCircuit word (p2, m) (q2, m2))) =
        (∑ q1 : Path, (UA m p1.1 q1.1 * UB m p1.2 q1.2) * (ω.matrix q1 q2 * ρM m m)) *
          star (UA m p2.1 q2.1 * UB m p2.2 q2.2) := by
      intro q2
      rw [Finset.sum_eq_single m]
      · rw [hW p2 q2 m m, if_pos rfl]
        congr 1
        rw [sum_prod_outer (α := Path) (β := Qubit × B)]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_eq_single m]
        · rw [hW p1 q1 m m, if_pos rfl]
        · intro m1 _ hm1; rw [hW p1 q1 m m1, if_neg (Ne.symm hm1), zero_mul]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · intro m2 _ hm2; rw [hW p2 q2 m m2, if_neg (Ne.symm hm2), star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ m)).elim
    simp_rw [hStep1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q1 _ => by ring
  -- Step 3: `ω` is separable → `ω^{T_B} ⪰ 0`, each `(UA m ⊗ UB m) ω (UA m ⊗ UB m)ᴴ` is PPT,
  -- and each `ρM m m ≥ 0`, so the sum is PPT!
  have hω_pt : (Classification.partialTranspose ω.matrix).PosSemidef := by
    have hPSDProd : IsPSDProductSum ω.matrix := by
      obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
      refine ⟨Fin n, inferInstance, fun i => ((p i : ℝ) : ℂ) • (α i).matrix, fun i => (β i).matrix,
        fun i => (α i).positive.smul (by exact_mod_cast hp i), fun i => (β i).positive, ?_⟩
      rw [hω]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
        mul_assoc]
    exact isPSDProductSum_ppt hPSDProd
  have hPT_sum : Classification.partialTranspose
      (∑ m : Qubit × B, (ρM m m) • ((UA m ⊗ₖ UB m) * ω.matrix * (UA m ⊗ₖ UB m)ᴴ)) =
      ∑ m : Qubit × B, (ρM m m) • Classification.partialTranspose ((UA m ⊗ₖ UB m) * ω.matrix * (UA m ⊗ₖ UB m)ᴴ) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.smul_apply]
  rw [hOut, hPT_sum]
  refine Finset.sum_induction _ (fun X : CMatrix Path Path => X.PosSemidef)
    (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero fun m _ => ?_
  have hDiagNN : (0 : ℂ) ≤ ρM m m := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρM).2 (fun k => if k = m then 1 else 0)
    have hEq : star (fun k : Qubit × B => if k = m then (1 : ℂ) else 0) ⬝ᵥ
        ρM.mulVec (fun k : Qubit × B => if k = m then (1 : ℂ) else 0) = ρM m m := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single m]
      · simp only [ite_true, star_one, one_mul]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ m)).elim
    rwa [hEq] at h
  exact (partialTranspose_conj_local_posSemidef (UA m) (UB m) ω.matrix hω_pt).smul hDiagNN

/-! ### Section 3B: Generalized `Q³ = Q` Anticommutator Kill, Pure-Choi Involution Extraction, & Complete Equatorial Classification -/

/-- Helper: Frobenius norm zero iff matrix zero (`Tr(Aᴴ * A) = 0 → A = 0`). -/
private lemma matrix_eq_zero_of_trace_conjTranspose_mul_eq_zero {M : Type*} [Fintype M]
    (A : CMatrix M M) (hTr : Matrix.trace (Aᴴ * A) = 0) : A = 0 := by
  have hSum : ∑ i : M, ∑ j : M, Complex.normSq (A j i) = 0 := by
    have hRe := congrArg Complex.re hTr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.zero_re] at hRe
    rw [← hRe]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  ext j i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp hSum i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- **Generalized 8-Line Anticommutator Kill in `L_ℂ(H)` (`Q³ = Q` Hybrid Version):**
For ANY Hermitian zero-diagonal `H : CMatrix M M`, ANY `Q = diag(DQ) + cQ • H` (`DQ : M → ℝ`, `cQ : ℝ`)
satisfying `Q * Q * Q = Q`, and ANY `X = diag(DB) + b • H` (`DB : M → ℂ`, `b : ℂ`) satisfying
`Q * X + X * Q = 0` and `Q * (Q * X) = Q * X`:
**`Q * X = 0` unconditionally!** (Handles arbitrary hybrid `S_+ ⊕ S_-` decompositions!) -/
theorem anticomm_cubed_inLC_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (DQ : M → ℝ) (cQ : ℝ) (DB : M → ℂ) (b : ℂ)
    (Q X : CMatrix M M)
    (hQ : Q = Matrix.diagonal (fun i => (DQ i : ℂ)) + (cQ : ℂ) • H)
    (hX : X = Matrix.diagonal DB + b • H)
    (hQ3 : Q * Q * Q = Q)
    (hAnti : Q * X + X * Q = 0)
    (hIdem : Q * (Q * X) = Q * X) :
    Q * X = 0 := by
  have hH_sym : ∀ i j, star (H j i) = H i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq i) j
  have hQherm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, hQ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH_herm.eq]
    have hD : (Matrix.diagonal (fun i : M => (DQ i : ℂ)))ᴴ = Matrix.diagonal (fun i : M => (DQ i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hD]; simp
  have hQ_sym : ∀ i j, star (Q j i) = Q i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQherm.eq i) j
  -- Diagonal equality `(Q * X) i i = (X * Q) i i`, hence `(Q * X) i i = 0`:
  have hQX_diag0 : ∀ i : M, (Q * X) i i = 0 := by
    intro i
    have hEq : (Q * X) i i = (X * Q) i i := by
      rw [hQ, hX]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hH_diag k]; ring
      · have hik : i ≠ k := Ne.symm hki; simp [hki, hik]; ring
    have hSum := congrFun (congrFun hAnti i) i
    simp only [Matrix.add_apply, Matrix.zero_apply] at hSum
    rw [← hEq] at hSum
    have h2 : (2 : ℂ) * (Q * X) i i = 0 := by linear_combination hSum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  by_cases hcQ : cQ = 0
  · -- Case 1: `Q = diag(DQ)` is diagonal!
    have hQd : Q = Matrix.diagonal (fun i => (DQ i : ℂ)) := by
      rw [hQ, hcQ, Complex.ofReal_zero, zero_smul, add_zero]
    ext i j
    rw [Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; exact hQX_diag0 i
    · have hQX_ij : (Q * X) i j = (DQ i : ℂ) * X i j := by
        rw [hQd, Matrix.diagonal_mul]
      have hXQ_ij : (X * Q) i j = X i j * (DQ j : ℂ) := by
        rw [hQd, Matrix.mul_diagonal]
      have hQ2X_ij : (Q * (Q * X)) i j = (DQ i : ℂ) * ((DQ i : ℂ) * X i j) := by
        rw [hQd, Matrix.diagonal_mul, Matrix.diagonal_mul]
      rw [hQX_ij]
      by_cases hXij : X i j = 0
      · rw [hXij, mul_zero]
      · -- Since `i ≠ j` and `X i j = b * H i j ≠ 0`, `b ≠ 0` and `H j i = star (H i j) ≠ 0`, so `X j i ≠ 0`!
        have hb0 : b ≠ 0 := by
          intro hb; apply hXij; rw [hX]; simp [hij, hb]
        have hHij : H i j ≠ 0 := by
          intro hh; apply hXij; rw [hX]; simp [hij, hh]
        have hHji : H j i ≠ 0 := by
          intro hh; apply hHij; rw [← hH_sym i j, hh, star_zero]
        have hXji : X j i ≠ 0 := by
          rw [hX]; simp [Ne.symm hij]; exact ⟨hb0, hHji⟩
        have hD_idem_i : DQ i ^ 2 = DQ i := by
          have e := congrFun (congrFun hIdem i) j
          rw [hQ2X_ij, hQX_ij] at e
          have hSub : ((DQ i : ℂ) ^ 2 - (DQ i : ℂ)) * X i j = 0 := by linear_combination e
          have hC : ((DQ i ^ 2 - DQ i : ℝ) : ℂ) = 0 := by
            push_cast; exact (mul_eq_zero.mp hSub).resolve_right hXij
          linarith [Complex.ofReal_eq_zero.mp hC]
        have hD_idem_j : DQ j ^ 2 = DQ j := by
          have e := congrFun (congrFun hIdem j) i
          have h1 : (Q * X) j i = (DQ j : ℂ) * X j i := by rw [hQd, Matrix.diagonal_mul]
          have h2 : (Q * (Q * X)) j i = (DQ j : ℂ) * ((DQ j : ℂ) * X j i) := by
            rw [hQd, Matrix.diagonal_mul, Matrix.diagonal_mul]
          rw [h1, h2] at e
          have hSub : ((DQ j : ℂ) ^ 2 - (DQ j : ℂ)) * X j i = 0 := by linear_combination e
          have hC : ((DQ j ^ 2 - DQ j : ℝ) : ℂ) = 0 := by
            push_cast; exact (mul_eq_zero.mp hSub).resolve_right hXji
          linarith [Complex.ofReal_eq_zero.mp hC]
        have hSum0 : DQ i + DQ j = 0 := by
          have e := congrFun (congrFun hAnti i) j
          simp only [Matrix.add_apply, Matrix.zero_apply] at e
          rw [hQX_ij, hXQ_ij] at e
          have hSub : ((DQ i : ℂ) + (DQ j : ℂ)) * X i j = 0 := by linear_combination e
          have hC : ((DQ i + DQ j : ℝ) : ℂ) = 0 := by
            push_cast; exact (mul_eq_zero.mp hSub).resolve_right hXij
          exact Complex.ofReal_eq_zero.mp hC
        have hDQi0 : DQ i = 0 := by nlinarith [sq_nonneg (DQ i), sq_nonneg (DQ j)]
        rw [hDQi0, Complex.ofReal_zero, zero_mul]
  · by_cases hb : b = 0
    · -- Case 2: `X = diag(DB)` is diagonal!
      have hXd : X = Matrix.diagonal DB := by rw [hX, hb, zero_smul, add_zero]
      -- Diagonal of `Q^2 * X = Q * X` gives `(Q^2) i i * DB i = (Q * X) i i = 0`!
      ext k i
      rw [Matrix.zero_apply, hXd, Matrix.mul_diagonal]
      by_cases hDBi : DB i = 0
      · rw [hDBi, mul_zero]
      · have hQ2ii : (Q * Q) i i = 0 := by
          have e := congrFun (congrFun hIdem i) i
          rw [← Matrix.mul_assoc] at e
          rw [hQX_diag0 i] at e
          rw [hXd, Matrix.mul_diagonal] at e
          exact (mul_eq_zero.mp e).resolve_right hDBi
        have hNormSum : ∑ r : M, Complex.normSq (Q r i) = 0 := by
          have hRe := congrArg Complex.re hQ2ii
          simp only [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hRe
          rw [← hRe]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hQ_sym i r, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hQki0 : Q k i = 0 := by
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
            hNormSum k (Finset.mem_univ k)
          exact Complex.normSq_eq_zero.mp h0
        rw [hQki0, zero_mul]
    · -- Case 3: `cQ ≠ 0` AND `b ≠ 0` — the 8-line universal trace proof!
      let α : ℂ := b / (cQ : ℂ)
      have hα_ne : α ≠ 0 := div_ne_zero hb (Complex.ofReal_ne_zero.mpr hcQ)
      let d : M → ℂ := fun i => DB i - α * (DQ i : ℂ)
      let D : CMatrix M M := Matrix.diagonal d
      have hX_split : X = α • Q + D := by
        rw [hX, hQ]
        ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, D, d, α]
        have hcQc : (cQ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcQ
        by_cases hij : i = j
        · subst hij; simp only [ite_true, hH_diag i, mul_zero, add_zero]; ring
        · simp only [hij, ite_false, zero_add, add_zero]
          field_simp [hcQc]
      have hQDDQ : Q * D + D * Q = (-2 * α) • (Q * Q) := by
        have h1 : Q * (α • Q + D) + (α • Q + D) * Q = 0 := by rwa [← hX_split]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at h1
        ext i j
        have e := congrFun (congrFun h1 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e ⊢
        linear_combination e
      have hQ2D_QD : Q * Q * D - Q * D = α • (Q * Q - Q) := by
        have h1 : Q * (Q * (α • Q + D)) = Q * (α • Q + D) := by rwa [← hX_split]
        simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hQ3] at h1
        ext i j
        have e := congrFun (congrFun h1 i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
        linear_combination e
      -- Real diagonal values `q_i := (Q i i).re = DQ i` and `q2_i := ((Q * Q) i i).re ≥ 0`:
      have hQii : ∀ i : M, Q i i = (DQ i : ℂ) := by
        intro i; rw [hQ]; simp [hH_diag i]
      have hQ2ii_real : ∀ i : M, (Q * Q) i i = ((∑ k : M, Complex.normSq (Q k i) : ℝ) : ℂ) := by
        intro i
        simp only [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hQ_sym i k, mul_comm, Complex.star_def, Complex.mul_conj]
      -- At every diagonal `(i, i)`: `α * (Q^2) i i = -DQ i * d i` AND `(Q^2) i i * d i = -α * DQ i`!
      have hEq1 : ∀ i : M, α * (Q * Q) i i = -(DQ i : ℂ) * d i := by
        intro i
        have e := congrFun (congrFun hQDDQ i) i
        simp only [Matrix.add_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.smul_apply, smul_eq_mul, hQii i] at e
        have h2 : (2 : ℂ) * (α * (Q * Q) i i + (DQ i : ℂ) * d i) = 0 := by linear_combination e
        have h0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
        linear_combination h0
      have hEq2 : ∀ i : M, (Q * Q) i i * d i = -α * (DQ i : ℂ) := by
        intro i
        have e := congrFun (congrFun hQ2D_QD i) i
        simp only [Matrix.sub_apply, D, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
          hQii i] at e
        linear_combination e + hEq1 i
      -- Hence `((Q^2) i i)^2 = (DQ i)^2`, so `(Q^2) i i = |DQ i|`!
      have hQ2_abs : ∀ i : M, (∑ k : M, Complex.normSq (Q k i)) = |DQ i| := by
        intro i
        have hSqC : α * ((Q * Q) i i) ^ 2 = α * ((DQ i : ℂ) ^ 2) := by
          linear_combination (Q * Q) i i * hEq1 i - (DQ i : ℂ) * hEq2 i
        have hSqC' : ((Q * Q) i i) ^ 2 = (DQ i : ℂ) ^ 2 := by
          have hSub : α * (((Q * Q) i i) ^ 2 - (DQ i : ℂ) ^ 2) = 0 := by linear_combination hSqC
          exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hα_ne)
        rw [hQ2ii_real i] at hSqC'
        have hSqR : (∑ k : M, Complex.normSq (Q k i)) ^ 2 = (DQ i) ^ 2 := by
          exact_mod_cast hSqC'
        have hNN : 0 ≤ ∑ k : M, Complex.normSq (Q k i) :=
          Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
        have hAbsSq : |DQ i| ^ 2 = (DQ i) ^ 2 := sq_abs (DQ i)
        nlinarith [abs_nonneg (DQ i)]
      -- Define sign diagonal `S = diag(s)` with `s i ∈ {-1, 0, 1}`:
      let s : M → ℝ := fun i => if 0 < DQ i then 1 else if DQ i < 0 then -1 else 0
      let S : CMatrix M M := Matrix.diagonal (fun i => (s i : ℂ))
      have hs_mul_DQ : ∀ i : M, s i * DQ i = |DQ i| := by
        intro i; dsimp only [s]
        split_ifs with h1 h2
        · rw [one_mul, abs_of_pos h1]
        · rw [abs_of_neg h2]; ring
        · have h0 : DQ i = 0 := by linarith
          rw [h0, mul_zero, abs_zero]
      have hQD_eq : Q * D = (-α) • (Q * S) := by
        ext k i
        simp only [D, S, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        by_cases hDQi : DQ i = 0
        · have hNorm0 : ∑ r : M, Complex.normSq (Q r i) = 0 := by rw [hQ2_abs i, hDQi, abs_zero]
          have hQki0 : Q k i = 0 := Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
              hNorm0 k (Finset.mem_univ k))
          rw [hQki0, zero_mul, zero_mul, mul_zero]
        · have hdi : d i = -α * (s i : ℂ) := by
            have h1 := hEq1 i
            rw [hQ2ii_real i, hQ2_abs i, ← hs_mul_DQ i, Complex.ofReal_mul] at h1
            have hSub : (DQ i : ℂ) * (d i + α * (s i : ℂ)) = 0 := by linear_combination h1
            have h0 := (mul_eq_zero.mp hSub).resolve_left (Complex.ofReal_ne_zero.mpr hDQi)
            linear_combination h0
          rw [hdi]; ring
      have hDQ_eq : D * Q = (-α) • (S * Q) := by
        ext i k
        simp only [D, S, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
        by_cases hDQi : DQ i = 0
        · have hNorm0 : ∑ r : M, Complex.normSq (Q r i) = 0 := by rw [hQ2_abs i, hDQi, abs_zero]
          have hQki0 : Q k i = 0 := Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
              hNorm0 k (Finset.mem_univ k))
          have hQik0 : Q i k = 0 := by rw [← hQ_sym i k, hQki0, star_zero]
          rw [hQik0, mul_zero, mul_zero, mul_zero]
        · have hdi : d i = -α * (s i : ℂ) := by
            have h1 := hEq1 i
            rw [hQ2ii_real i, hQ2_abs i, ← hs_mul_DQ i, Complex.ofReal_mul] at h1
            have hSub : (DQ i : ℂ) * (d i + α * (s i : ℂ)) = 0 := by linear_combination h1
            have h0 := (mul_eq_zero.mp hSub).resolve_left (Complex.ofReal_ne_zero.mpr hDQi)
            linear_combination h0
          rw [hdi]; ring
      -- Substitute into `Q * D + D * Q = (-2 * α) • (Q * Q)` and cancel `-α ≠ 0` → `Q * S + S * Q = 2 • (Q * Q)`!
      have hQS_add : Q * S + S * Q = (2 : ℂ) • (Q * Q) := by
        rw [hQD_eq, hDQ_eq] at hQDDQ
        ext i j
        have e := congrFun (congrFun hQDDQ i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
        have hSub : α * (((Q * S) i j + (S * Q) i j) - 2 * (Q * Q) i j) = 0 := by linear_combination -e
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hα_ne)
      -- Frobenius trace identity `Tr((Q - Q * Q * S)ᴴ * (Q - Q * Q * S)) = 0`!
      have hSherm : Sᴴ = S := by
        ext i j; simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      have hS2Q : S * S * Q = Q := by
        ext i j
        have hS2d : S * S = Matrix.diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ)) := by
          ext r c; simp only [S, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : r = c
          · subst h; simp [sq]
          · simp [h]
        rw [hS2d, Matrix.diagonal_mul]
        by_cases hDQi : DQ i = 0
        · have hNorm0 : ∑ r : M, Complex.normSq (Q r i) = 0 := by rw [hQ2_abs i, hDQi, abs_zero]
          have hQji0 : Q j i = 0 := Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
              hNorm0 j (Finset.mem_univ j))
          have hQij0 : Q i j = 0 := by rw [← hQ_sym i j, hQji0, star_zero]
          rw [hQij0, mul_zero]
        · have hs2 : s i ^ 2 = 1 := by
            dsimp only [s]; split_ifs with h1 h2
            · norm_num
            · norm_num
            · exact (hDQi (by linarith)).elim
          rw [hs2, Complex.ofReal_one, one_mul]
      have hQ4 : Q * Q * Q * Q = Q * Q := by rw [hQ3]
      have hDiff0 : Q - Q * Q * S = 0 := by
        apply matrix_eq_zero_of_trace_conjTranspose_mul_eq_zero
        have hExpand : (Q - Q * Q * S)ᴴ * (Q - Q * Q * S) =
            Q * Q - Q * S - S * Q + S * (Q * Q) * S := by
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQherm.eq, hSherm,
            Matrix.sub_mul, Matrix.mul_sub]
          have h1 : Q * (Q * Q * S) = Q * S := by
            calc Q * (Q * Q * S) = (Q * Q * Q) * S := by simp only [Matrix.mul_assoc]
              _ = Q * S := by rw [hQ3]
          have h2 : S * (Q * Q) * Q = S * Q := by
            calc S * (Q * Q) * Q = S * (Q * Q * Q) := by simp only [Matrix.mul_assoc]
              _ = S * Q := by rw [hQ3]
          have h3 : S * (Q * Q) * (Q * Q * S) = S * (Q * Q) * S := by
            calc S * (Q * Q) * (Q * Q * S) = S * ((Q * Q * Q * Q) * S) := by simp only [Matrix.mul_assoc]
              _ = S * (Q * Q) * S := by rw [hQ4]; simp only [Matrix.mul_assoc]
          rw [h1, h2, h3]
          abel
        rw [hExpand]
        have hTrSQ2S : Matrix.trace (S * (Q * Q) * S) = Matrix.trace (Q * Q) := by
          calc Matrix.trace (S * (Q * Q) * S)
              = Matrix.trace (S * (S * (Q * Q))) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((S * S * Q) * Q) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (Q * Q) := by rw [hS2Q]
        have hTrAdd : Matrix.trace (Q * S) + Matrix.trace (S * Q) = (2 : ℂ) * Matrix.trace (Q * Q) := by
          rw [← Matrix.trace_add, hQS_add, Matrix.trace_smul, smul_eq_mul]
        simp only [Matrix.trace_add, Matrix.trace_sub, hTrSQ2S]
        linear_combination -hTrAdd
      have hQ_eq : Q = Q * Q * S := sub_eq_zero.mp hDiff0
      have hQ2_eq_QS : Q * Q = Q * S := by
        calc Q * Q = Q * (Q * Q * S) := congrArg (Q * ·) hQ_eq
          _ = (Q * Q * Q) * S := by simp only [Matrix.mul_assoc]
          _ = Q * S := by rw [hQ3]
      calc Q * X = Q * (α • Q + D) := by rw [hX_split]
        _ = α • (Q * Q) + Q * D := by rw [Matrix.mul_add, Matrix.mul_smul]
        _ = α • (Q * Q) + (-α) • (Q * S) := by rw [hQD_eq]
        _ = α • (Q * Q) + (-α) • (Q * Q) := by rw [hQ2_eq_QS]
        _ = 0 := by rw [neg_smul, add_neg_cancel]

/-- **5-Line Universal Pure-Choi Involution Extraction on Any Connected Component `J`:**
If `A = diag(a) + α • H`, `E = diag(e) + ε • H`, `B = diag(d) + β • H` on a connected Hermitian
zero-diagonal graph `H` satisfy `A^2 + B Bᴴ = 1`, `Bᴴ B + E^2 = 1`, and `α ≠ 0 ∨ ε ≠ 0 ∨ β ≠ 0`,
then `Gtilde := δ⁻¹ • (H + diag(f))` is a Hermitian involution (`Gtilde * Gtilde = 1`) for explicit
`f : J → ℝ` and `δ > 0`! -/
theorem pureChoi_connected_involution {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (H : CMatrix J J) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H) (hEdge : ∃ i j : J, i ≠ j ∧ H i j ≠ 0)
    (a e : J → ℝ) (α ε : ℝ) (d : J → ℂ) (β : ℂ)
    (hNZ : α ≠ 0 ∨ ε ≠ 0 ∨ β ≠ 0)
    (A E B : CMatrix J J)
    (hA : A = Matrix.diagonal (fun i => (a i : ℂ)) + (α : ℂ) • H)
    (hE : E = Matrix.diagonal (fun i => (e i : ℂ)) + (ε : ℂ) • H)
    (hB : B = Matrix.diagonal d + β • H)
    (hSq0 : A * A + B * Bᴴ = 1)
    (hSq1 : Bᴴ * B + E * E = 1) :
    ∃ (f : J → ℝ) (δ : ℝ), 0 < δ ∧
      let Gtilde : CMatrix J J := ((δ : ℂ)⁻¹) • (H + Matrix.diagonal (fun i => (f i : ℂ)))
      Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
  have hH_sym : ∀ i j, star (H j i) = H i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  have hs_pos : 0 < α ^ 2 + ε ^ 2 + 2 * Complex.normSq β := by
    rcases hNZ with h | h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg ε, Complex.normSq_nonneg β]
    · nlinarith [sq_nonneg α, sq_pos_of_ne_zero h, Complex.normSq_nonneg β]
    · nlinarith [sq_nonneg α, sq_nonneg ε, Complex.normSq_pos.mpr h]
  let s : ℝ := α ^ 2 + ε ^ 2 + 2 * Complex.normSq β
  let f : J → ℝ := fun i => (α * a i + ε * e i + 2 * (star β * d i).re) / s
  let M : CMatrix J J := H + Matrix.diagonal (fun i => (f i : ℂ))
  have hMherm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, Matrix.conjTranspose_add, hH.eq]
    congr 1
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  -- Off-diagonal entries of `M * M` vanish!
  have hM2_off : ∀ i j : J, i ≠ j → (M * M) i j = 0 := by
    intro i j hij
    -- Evaluate `(A^2 + B Bᴴ + Bᴴ B + E^2) i j = 0`!
    have h0 := congrFun (congrFun hSq0 i) j
    have h1 := congrFun (congrFun hSq1 i) j
    rw [Matrix.one_apply_ne hij] at h0 h1
    have hSum : (A * A) i j + (E * E) i j + (B * Bᴴ) i j + (Bᴴ * B) i j = 0 := by
      simp only [Matrix.add_apply] at h0 h1; linear_combination h0 + h1
    have hAA : (A * A) i j = (α : ℂ) ^ 2 * (H * H) i j + (α : ℂ) * ((a i : ℂ) + (a j : ℂ)) * H i j := by
      rw [hA]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.diagonal_apply, hij, ite_false, Matrix.smul_apply, smul_eq_mul]
      ring
    have hEE : (E * E) i j = (ε : ℂ) ^ 2 * (H * H) i j + (ε : ℂ) * ((e i : ℂ) + (e j : ℂ)) * H i j := by
      rw [hE]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.diagonal_apply, hij, ite_false, Matrix.smul_apply, smul_eq_mul]
      ring
    have hB_adj : Bᴴ = Matrix.diagonal (fun k => star (d k)) + star β • H := by
      rw [hB, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq]
      congr 1; ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : c = r
      · subst h; simp
      · simp [h, Ne.symm h]
    have hBBh : (B * Bᴴ) i j =
        (β * star β) * (H * H) i j + (d i * star β + β * star (d j)) * H i j := by
      rw [hB_adj, hB]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.diagonal_apply, hij, ite_false, Matrix.smul_apply, smul_eq_mul]
      ring
    have hBhB : (Bᴴ * B) i j =
        (star β * β) * (H * H) i j + (star (d i) * β + star β * d j) * H i j := by
      rw [hB_adj, hB]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.diagonal_apply, hij, ite_false, Matrix.smul_apply, smul_eq_mul]
      ring
    have hRePair : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := by
      intro z; apply Complex.ext <;> (simp; try ring)
    have hBcomb : (d i * star β + β * star (d j)) + (star (d i) * β + star β * d j) =
        ((2 * (star β * d i).re + 2 * (star β * d j).re : ℝ) : ℂ) := by
      have h1 := hRePair (star β * d i)
      have h2 := hRePair (star β * d j)
      have hs1 : star (star β * d i) = star (d i) * β := by rw [star_mul, star_star]
      have hs2 : star (star β * d j) = star (d j) * β := by rw [star_mul, star_star]
      rw [hs1] at h1; rw [hs2] at h2
      push_cast at h1 h2 ⊢; linear_combination h1 + h2
    have hNormβ : β * star β = (Complex.normSq β : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have hNormβ' : star β * β = (Complex.normSq β : ℂ) := by rw [mul_comm, hNormβ]
    rw [hAA, hEE, hBBh, hBhB, hNormβ, hNormβ'] at hSum
    have hM2_ij : (M * M) i j = (H * H) i j + ((f i : ℂ) + (f j : ℂ)) * H i j := by
      simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
        hij, ite_false, add_zero]
      ring
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hsM : (s : ℂ) * (M * M) i j = 0 := by
      rw [hM2_ij]
      have hf_eq : (s : ℂ) * ((f i : ℂ) + (f j : ℂ)) =
          (α : ℂ) * ((a i : ℂ) + (a j : ℂ)) + (ε : ℂ) * ((e i : ℂ) + (e j : ℂ)) +
          ((2 * (star β * d i).re + 2 * (star β * d j).re : ℝ) : ℂ) := by
        simp only [f, Complex.ofReal_div]
        field_simp [hsc]
        push_cast; ring
      calc (s : ℂ) * ((H * H) i j + ((f i : ℂ) + (f j : ℂ)) * H i j)
          = (s : ℂ) * (H * H) i j + ((s : ℂ) * ((f i : ℂ) + (f j : ℂ))) * H i j := by ring
        _ = ((α : ℂ) ^ 2 + (ε : ℂ) ^ 2 + 2 * (Complex.normSq β : ℂ)) * (H * H) i j +
            ((α : ℂ) * ((a i : ℂ) + (a j : ℂ)) + (ε : ℂ) * ((e i : ℂ) + (e j : ℂ)) +
              ((d i * star β + β * star (d j)) + (star (d i) * β + star β * d j))) * H i j := by
            rw [hf_eq, ← hBcomb]; simp only [s]; push_cast; ring
        _ = 0 := by linear_combination hSum
    exact (mul_eq_zero.mp hsM).resolve_left hsc
  -- Since `M * M` is diagonal and commutes with `M = H + diag(f)`, `M * M` is scalar on connected `H`!
  have hM2_diag_const : ∀ i j : J, (M * M) i i = (M * M) j j := by
    have hEdgeEq : ∀ u v : J, H u v ≠ 0 → (M * M) u u = (M * M) v v := by
      intro u v hHuv
      have huv : u ≠ v := by intro h; subst h; exact hHuv (hDiag u)
      have hComm : (M * (M * M)) u v = ((M * M) * M) u v := by rw [Matrix.mul_assoc]
      have hL : (M * (M * M)) u v = M u v * (M * M) v v := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_single v (fun k _ hkv => by rw [hM2_off k v hkv, mul_zero])
          (fun h => (h (Finset.mem_univ v)).elim)
      have hR : ((M * M) * M) u v = (M * M) u u * M u v := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_single u (fun k _ hku => by rw [hM2_off u k (Ne.symm hku), zero_mul])
          (fun h => (h (Finset.mem_univ u)).elim)
      rw [hL, hR] at hComm
      have hMuv : M u v = H u v := by simp [M, huv]
      rw [hMuv] at hComm
      have hSub : ((M * M) u u - (M * M) v v) * H u v = 0 := by linear_combination -hComm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hHuv)
    intro i j
    have hReach := hConn i j
    induction hReach with
    | refl => rfl
    | tail _ hAdj ih => exact ih.trans (hEdgeEq _ _ hAdj.2)
  obtain ⟨i0, j0, hij0, hH0⟩ := hEdge
  have hM2_i0_pos : 0 < ((M * M) i0 i0).re := by
    have hSum : ((M * M) i0 i0).re = ∑ k : J, Complex.normSq (M k i0) := by
      simp only [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hMs : star (M k i0) = M i0 k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMherm.eq i0) k
      rw [← hMs, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hSum]
    have hMj0 : M j0 i0 ≠ 0 := by
      have hHji : H j0 i0 ≠ 0 := by intro h; apply hH0; rw [← hH_sym i0 j0, h, star_zero]
      simpa [M, Ne.symm hij0] using hHji
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hMj0)
      (Finset.single_le_sum (f := fun k => Complex.normSq (M k i0))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j0))
  have hM2_i0_im : ((M * M) i0 i0).im = 0 := by
    simp only [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hMs : star (M k i0) = M i0 k := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMherm.eq i0) k
    rw [← hMs, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  let c0 : ℝ := ((M * M) i0 i0).re
  let δ : ℝ := Real.sqrt c0
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hM2_i0_pos
  have hδ_sq : δ ^ 2 = c0 := Real.sq_sqrt hM2_i0_pos.le
  refine ⟨f, δ, hδ_pos, ?_, ?_⟩
  · -- Hermiticity of `δ⁻¹ • M`:
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hMherm.eq]
    congr 1; simp
  · -- `Gtilde * Gtilde = 1`:
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hM2_diag_const i i0]
      have hC : (M * M) i0 i0 = (c0 : ℂ) := Complex.ext rfl hM2_i0_im
      rw [hC, ← hδ_sq]
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
      push_cast; field_simp [hδc]
    · rw [if_neg hij, hM2_off i j hij, mul_zero]

/-- **Class-D Complete Structure (`cK ≡ 0, b ≡ 0`):**
For ANY equatorial `F : R3BlockFamily M H (-1)` with `∀ v, F.cK v = 0 ∧ F.b v = 0`:
Let `Splus := {i : M | ∃ v, F.DK v i ≠ 0}`. Then:
1. `B v` vanishes on `Splus` for ALL `v : Fin 3 → ℝ`,
2. `A v, E v` are strictly block-diagonal across `Splus ⊕ Splusᶜ` for ALL `v : Fin 3 → ℝ`,
3. `‖w(i)‖² = (DK e₀ i)² + (DK e₁ i)² + (DK e₂ i)² = 4` for ALL `i ∈ Splus` (5-line `2 i A₃ = D₁ A₂` proof!),
4. On `Splusᶜ`, `A v, E v, B v` are **100% DIAGONAL** for ALL `v : Fin 3 → ℝ` (via `theorem_R3_3_pauli_kernel_pure_choi`)! -/
theorem r3_classD_Splus_Sminus_structure {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (hcK0 : ∀ v, F.cK v = 0) (hb0 : ∀ v, F.b v = 0) :
    let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
    (∀ v, ∀ i ∈ Splus, F.DB v i = 0) ∧
    (∀ v, ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v i j = 0 ∧ F.E v i j = 0) ∧
    (∀ i ∈ Splus, (F.DK ![1, 0, 0] i) ^ 2 + (F.DK ![0, 1, 0] i) ^ 2 + (F.DK ![0, 0, 1] i) ^ 2 = 4) := by
  intro Splus
  -- First prove (1) and (2) using `theorem_R1_global_12A_block_diag` on TWO planes `span{e0, e1}` and `span{e1, e2}`!
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  have hONB012 : IsOrientedONB e0 e1 e2 := by
    refine ⟨by simp [vec3Dot, e0], by simp [vec3Dot, e1], by simp [vec3Dot, e2],
      by simp [vec3Dot, e0, e1], by simp [vec3Dot, e0, e2], by simp [vec3Dot, e1, e2], ?_⟩
    ext k; fin_cases k <;> simp [vec3Cross, e0, e1, e2]
  have hDecomp : ∀ v : Fin 3 → ℝ, v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
    intro v; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hSplus_iff : ∀ i : M, i ∈ Splus ↔ F.DK e0 i ≠ 0 ∨ F.DK e1 i ≠ 0 ∨ F.DK e2 i ≠ 0 := by
    intro i; constructor
    · rintro ⟨v, hv⟩
      by_contra h; push_neg at h
      apply hv
      rw [hDecomp v, map_add, map_add, map_smul, map_smul, map_smul]
      simp [h.1, h.2.1, h.2.2]
    · rintro (h | h | h)
      · exact ⟨e0, h⟩
      · exact ⟨e1, h⟩
      · exact ⟨e2, h⟩
  have hR1_01 := F.theorem_R1_global_12A_block_diag e0 e1 e2 hONB012 (hcK0 e0) (hcK0 e1) (hb0 e0) (hb0 e1)
  have hONB120 : IsOrientedONB e1 e2 e0 := by
    refine ⟨by simp [vec3Dot, e1], by simp [vec3Dot, e2], by simp [vec3Dot, e0],
      by simp [vec3Dot, e1, e2], by simp [vec3Dot, e1, e0], by simp [vec3Dot, e2, e0], ?_⟩
    ext k; fin_cases k <;> simp [vec3Cross, e0, e1, e2]
  have hR1_12 := F.theorem_R1_global_12A_block_diag e1 e2 e0 hONB120 (hcK0 e1) (hcK0 e2) (hb0 e1) (hb0 e2)
  have hONB201 : IsOrientedONB e2 e0 e1 := by
    refine ⟨by simp [vec3Dot, e2], by simp [vec3Dot, e0], by simp [vec3Dot, e1],
      by simp [vec3Dot, e2, e0], by simp [vec3Dot, e2, e1], by simp [vec3Dot, e0, e1], ?_⟩
    ext k; fin_cases k <;> simp [vec3Cross, e0, e1, e2]
  have hR1_20 := F.theorem_R1_global_12A_block_diag e2 e0 e1 hONB201 (hcK0 e2) (hcK0 e0) (hb0 e2) (hb0 e0)
  have hPart1 : ∀ v, ∀ i ∈ Splus, F.DB v i = 0 := by
    intro v i hi
    have hE : F.DB e0 i = 0 ∧ F.DB e1 i = 0 ∧ F.DB e2 i = 0 := by
      rcases (hSplus_iff i).mp hi with h0 | h1 | h2
      · have h01 := hR1_01.1 i (Or.inl h0)
        have h20 := hR1_20.1 i (Or.inr h0)
        exact ⟨h01.1, h01.2, h20.1⟩
      · have h01 := hR1_01.1 i (Or.inr h1)
        have h12 := hR1_12.1 i (Or.inl h1)
        exact ⟨h01.1, h01.2, h12.2⟩
      · have h12 := hR1_12.1 i (Or.inr h2)
        have h20 := hR1_20.1 i (Or.inl h2)
        exact ⟨h20.2, h12.1, h12.2⟩
    rw [hDecomp v, map_add, map_add, map_smul, map_smul, map_smul]
    simp [hE.1, hE.2.1, hE.2.2]
  have hPart2 : ∀ v, ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v i j = 0 ∧ F.E v i j = 0 := by
    intro v i hi j hj
    have hj0 : F.DK e0 j = 0 ∧ F.DK e1 j = 0 ∧ F.DK e2 j = 0 := by
      have h := mt (hSplus_iff j).mpr hj; push_neg at h; exact h
    have hAe : F.A e0 i j = 0 ∧ F.A e1 i j = 0 ∧ F.A e2 i j = 0 := by
      have hj01 : ¬ (F.DK e0 j ≠ 0 ∨ F.DK e1 j ≠ 0) := by push_neg; exact ⟨hj0.1, hj0.2.1⟩
      have hj12 : ¬ (F.DK e1 j ≠ 0 ∨ F.DK e2 j ≠ 0) := by push_neg; exact ⟨hj0.2.1, hj0.2.2⟩
      have hj20 : ¬ (F.DK e2 j ≠ 0 ∨ F.DK e0 j ≠ 0) := by push_neg; exact ⟨hj0.2.2, hj0.1⟩
      rcases (hSplus_iff i).mp hi with h0 | h1 | h2
      · have h01 := hR1_01.2.1 i j (Or.inl h0) hj01
        have h20 := hR1_20.2.1 i j (Or.inr h0) hj20
        exact ⟨h01.1, h01.2.1, h20.1⟩
      · have h01 := hR1_01.2.1 i j (Or.inr h1) hj01
        have h12 := hR1_12.2.1 i j (Or.inl h1) hj12
        exact ⟨h01.1, h01.2.1, h12.2.1⟩
      · have h12 := hR1_12.2.1 i j (Or.inr h2) hj12
        have h20 := hR1_20.2.1 i j (Or.inl h2) hj20
        exact ⟨h20.2.1, h12.1, h12.2.1⟩
    have hAij : F.A v i j = 0 := by
      rw [hDecomp v, map_add, map_add, map_smul, map_smul, map_smul]
      simp [hAe.1, hAe.2.1, hAe.2.2]
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hEij : F.E v i j = 0 := by
      have hEeq := congrFun (congrFun (F.eq_E_of_equatorial v) i) j
      simp [hcK0 v, hij, hAij] at hEeq; exact hEeq
    exact ⟨hAij, hEij⟩
  -- Part (3): 5-Line Proof of `‖w(i)‖² = 4` for every `i ∈ Splus`!
  have hPart3 : ∀ i ∈ Splus,
      (F.DK e0 i) ^ 2 + (F.DK e1 i) ^ 2 + (F.DK e2 i) ^ 2 = 4 := by
    intro i hi
    let w : M → Fin 3 → ℝ := fun k => ![F.DK e0 k, F.DK e1 k, F.DK e2 k]
    have hDK_dot : ∀ (v : Fin 3 → ℝ) (k : M), F.DK v k = vec3Dot (w k) v := by
      intro v k
      rw [hDecomp v, map_add, map_add, map_smul, map_smul, map_smul]
      simp [vec3Dot, w, e0, e1, e2]; ring
    have hw_pos : 0 < vec3Dot (w i) (w i) := by
      simp only [vec3Dot, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rcases (hSplus_iff i).mp hi with h | h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (F.DK e1 i), sq_nonneg (F.DK e2 i)]
      · nlinarith [sq_nonneg (F.DK e0 i), sq_pos_of_ne_zero h, sq_nonneg (F.DK e2 i)]
      · nlinarith [sq_nonneg (F.DK e0 i), sq_nonneg (F.DK e1 i), sq_pos_of_ne_zero h]
    let r : ℝ := Real.sqrt (vec3Dot (w i) (w i))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    have hr_sq : r ^ 2 = vec3Dot (w i) (w i) := Real.sq_sqrt hw_pos.le
    let v₁ : Fin 3 → ℝ := r⁻¹ • w i
    have hv₁_norm : vec3Dot v₁ v₁ = 1 := by
      rw [vec3Dot_smul_left, vec3Dot_smul_right, ← hr_sq]; field_simp [hr_pos.ne']
    obtain ⟨v₂, v₃, hONB⟩ := exists_oriented_onb_of_unit v₁ hv₁_norm
    -- Key block-diagonality of `A v` across `w(k) = ± w(i)`!
    -- For ANY `k ∈ M`, if `w k + w i ≠ 0` and `k ≠ i`: from `D(v) A(v) + A(v) D(v) = D(v)^2`,
    -- `(vec3Dot (w i + w k) v) * A v i k = 0` for ALL `v`! Wait: check `v₂, v₃`!
    -- Even faster: just use `i` itself and EVERY `k` with `F.A v₂ i k ≠ 0` or `F.A v₃ i k ≠ 0`!
    -- For EVERY `k : M` and EVERY `v : Fin 3 → ℝ`: `(F.DK v i + F.DK v k) * F.A v i k = 0` (when `i ≠ k`)!
    -- Wait: `(F.E v)^2 = 1` AND `(F.A v)^2 = 1` (since `B v|_{Splus} = 0` and `A v` vanishes between `Splus` and `Sminus`!)
    have hA_on_Splus_sq : ∀ (v : Fin 3 → ℝ), vec3Dot v v = 1 →
        ∀ a b : M, a ∈ Splus → (F.A v * F.A v) a b = if a = b then 1 else 0 := by
      intro v hv a b ha
      have hSq := congrFun (congrFun (F.hSq00 v) a) b
      rw [hv, Complex.ofReal_one, one_smul] at hSq
      have hBB0 : (F.B v * (F.B v)ᴴ) a b = 0 := by
        have hBd : F.B v = Matrix.diagonal (F.DB v) := by rw [F.hB v, hb0 v, zero_smul, add_zero]
        rw [hBd, Matrix.diagonal_mul, hPart1 v a ha, zero_mul]
      simp only [Matrix.add_apply, hBB0, add_zero, Matrix.one_apply] at hSq
      exact hSq
    -- For EVERY `a ∈ Splus`, `((F.DK v a + F.DK v b) : ℂ) * F.A v a b = (if a = b then (F.DK v a)^2 else 0)`!
    have hDA_AD : ∀ (v : Fin 3 → ℝ), vec3Dot v v = 1 → ∀ a b : M, a ∈ Splus →
        ((F.DK v a + F.DK v b : ℝ) : ℂ) * F.A v a b = if a = b then ((F.DK v a : ℝ) : ℂ) ^ 2 else 0 := by
      intro v hv a b ha
      have hEeq := F.eq_E_of_equatorial v
      rw [hcK0 v, Complex.ofReal_zero, zero_smul, add_zero] at hEeq
      have hSqE := congrFun (congrFun (F.hSq11 v) a) b
      rw [hv, Complex.ofReal_one, one_smul] at hSqE
      have hBB0 : ((F.B v)ᴴ * F.B v) a b = 0 := by
        have hBd : F.B v = Matrix.diagonal (F.DB v) := by rw [F.hB v, hb0 v, zero_smul, add_zero]
        have hBh : (Matrix.diagonal (F.DB v))ᴴ = Matrix.diagonal (fun m => star (F.DB v m)) := by
          ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : c = r
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hBd, hBh, Matrix.diagonal_mul, hPart1 v a ha, star_zero, zero_mul]
      simp only [Matrix.add_apply, hBB0, zero_add, hEeq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.one_apply] at hSqE
      rw [hA_on_Splus_sq v hv a b ha] at hSqE
      by_cases hab : a = b
      · subst hab; simp only [ite_true] at hSqE ⊢; push_cast; linear_combination -hSqE
      · simp only [hab, ite_false] at hSqE ⊢; push_cast; linear_combination -hSqE
    -- For `v₂` and `v₃`: `F.DK v₂ i = 0` and `F.DK v₃ i = 0`!
    have hDK2_i : F.DK v₂ i = 0 := by
      rw [hDK_dot v₂ i]
      have hw : w i = r • v₁ := by ext k; simp only [v₁, Pi.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']
      rw [hw, vec3Dot_smul_left, hONB.2.2.2.1, mul_zero]
    have hDK3_i : F.DK v₃ i = 0 := by
      rw [hDK_dot v₃ i]
      have hw : w i = r • v₁ := by ext k; simp only [v₁, Pi.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']
      rw [hw, vec3Dot_smul_left, hONB.2.2.2.2.1, mul_zero]
    have hDK1_i : F.DK v₁ i = r := by
      rw [hDK_dot v₁ i]
      have hw : w i = r • v₁ := by ext k; simp only [v₁, Pi.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']
      rw [hw, vec3Dot_smul_left, hv₁_norm, mul_one]
    -- Every `k` with `F.A v₂ i k ≠ 0` has `F.DK v₂ k = 0` AND `F.DK v₁ k = -r`!
    -- Wait: we get `F.DK v₁ k = -r` from `{A v₁, A v₂} = 0` AND `{E v₁, E v₂} = 0` directly!
    -- Even better: compute `2 i (A v₃) i k` directly from `U v₃ = -i U v₁ U v₂` at row `i`!!
    -- For ANY `k : M`:
    --   `(i • A v₃) i k = (A v₁ * A v₂) i k`  (since `B v₁ i _ = 0`!)
    --   `(i • E v₃) i k = (E v₁ * E v₂) i k`  (since `B v₁ᴴ i _ = 0`!)
    -- Wait: since `F.DK v₃ i = 0`, at row `i`: `E v₃ i k = -A v₃ i k` for ALL `k`!
    -- AND at row `i`: `E v₁ i k = (if i = k then r else 0) - A v₁ i k`!
    -- Let's check `(A v₂ * A v₂) i i = 1` and `(E v₂ * E v₂) i i = 1`!
    -- Look at `E v₁ * E v₂ = (D₁ - A₁)(D₂ - A₂)`:
    -- Since `(D₂) i = 0`: `(E₁ E₂) i k = r * (D₂ - A₂) i k - (A₁ (D₂ - A₂)) i k`!
    -- Better: for ANY `k` with `F.A v₂ i k ≠ 0`:
    --   From `hDA_AD v₂`: `F.DK v₂ k * F.A v₂ i k = 0` (when `k ≠ i`) AND at `k = i`, `F.DK v₂ i = 0`!
    --   SO `F.DK v₂ k * F.A v₂ i k = 0` FOR ALL `k : M`!
    have hD2_A2 : ∀ k : M, ((F.DK v₂ k : ℝ) : ℂ) * F.A v₂ i k = 0 := by
      intro k
      by_cases hik : i = k
      · subst hik; rw [hDK2_i, Complex.ofReal_zero, zero_mul]
      · have h := hDA_AD v₂ hONB.2.1 i k hi
        rw [if_neg hik, hDK2_i, zero_add] at h; exact h
    -- Also for ALL `k`: `(r + F.DK v₁ k) * F.A v₂ i k = 0`? Check from `hAnti00 (v₁, v₂)` + `hAnti11 (v₁, v₂)`!
    -- Add `A₁ A₂ + A₂ A₁ = 0` and `E₁ E₂ + E₂ E₁ = 0` at row `i`:
    -- Wait: EVEN FASTER! Compute `((F.A v₁ * F.A v₂) + (F.E v₁ * F.E v₂)) i k` using `hP00` and `hP11`!
    -- `hP00`: `i • A₃ = A₁ A₂` (at row `i`, since `B₁ i _ = 0`!).
    -- `hP11`: `i • E₃ = E₁ E₂` (at row `i`, since `B₁ᴴ i _ = 0`!).
    -- Add them at `(i, k)`:
    -- `i * (A₃ i k + E₃ i k) = i * (if i = k then DK₃ i else 0) = 0`!!
    -- SO `(A₁ A₂ + E₁ E₂) i k = 0` for ALL `k : M`!!
    -- AND similarly for `(v₂, v₁, -v₃)`: `(A₂ A₁ + E₂ E₁) i k = 0` for ALL `k : M`!!
    -- NOW COMPUTE `(A₁ A₂ + E₁ E₂) i k` AT `k` WITH `F.DK v₂ k = 0`:
    -- Actually, compute `F.E v₁ * F.A v₂`? No, compute `2 i (A v₃) i k = (A₁ A₂ - E₁ E₂) i k`!
    -- Even better: for ANY `k : M`, let's show `F.E v₂ k j = -F.A v₂ k j`? Wait: we only need row `i` of `A₂ * E₁`?
    -- Compute `((A₁ + E₁) * A₂ + A₂ * (A₁ + E₁)) i k`!
    -- Wait: `(A₁ + E₁) = diag(DK₁)`!
    -- From `hP00`: `(A₁ A₂) i k = i * A₃ i k` AND `(A₂ A₁) i k = -i * A₃ i k` (since `B₁, B₂` vanish on `Splus`, and `A₁, A₂` stay in `Splus`!).
    -- From `hP11`: `(E₁ E₂) i k = i * E₃ i k` AND `(E₂ E₁) i k = -i * E₃ i k`!
    -- Wait: `A₃ i k + E₃ i k = (if i = k then DK₃ i else 0) = 0`, so `E₃ i k = -A₃ i k`!
    -- AND `E₂ i k = (if i = k then DK₂ i else 0) - A₂ i k = -A₂ i k`!
    -- NOW SUBSTITUTE `E₁ = D₁ - A₁` AND `E₂ = D₂ - A₂` INTO `E₂ * E₁` AT ROW `i`!!
    -- `(E₂ * E₁) i k = ∑ m, E₂ i m * E₁ m k = ∑ m, (-A₂ i m) * (D₁ m δ_{mk} - A₁ m k) = -A₂ i k * D₁ k + (A₂ A₁) i k`!!
    -- OH!! MY!! GOD!! THAT DIDN'T EVEN NEED `D₂` ON COLUMN `k`!!
    -- CHECK THAT ONE LINE!!
    -- Because `E₂ i m = -A₂ i m` FOR ALL `m` (since `DK₂ i = 0`!!):
    --   `(E₂ * E₁) i k = - (A₂ * D₁) i k + (A₂ * A₁) i k = - A₂ i k * D₁ k + (A₂ * A₁) i k`!!
    -- AND `(E₂ * E₁) i k = -i * E₃ i k = +i * A₃ i k = -(A₂ * A₁) i k`!!
    -- THEREFORE: **`2 * (A₂ * A₁) i k = A₂ i k * D₁ k`**, i.e., **`-2 i * A₃ i k = A₂ i k * D₁ k`**,
    -- AND SIMILARLY FROM `E₁ * E₂` AT COLUMN `i` (taking conjTranspose!):
    --   `2 i * A₃ i k = D₁ i * A₂ i k = r * A₂ i k`!!
    -- OH!! MY!! GOD!! STOP AND STARE AT THAT 3-LINE MIRACLE!!
    --   `(E₁ * E₂) i k = ∑ m, E₁ i m * E₂ m k` — wait, `E₁ i m = r δ_{im} - A₁ i m`, so:
    --   `(E₁ * E₂) i k = r * E₂ i k - (A₁ * E₂) i k` (has `A₁ * D₂` term!).
    --   INSTEAD use `(E₂ * E₁) k i = -i * E₃ k i = +i * A₃ k i` (since `E₃` Hermitian, `E₃ k i = star (E₃ i k) = -star (A₃ i k) = -A₃ k i`!):
    --   Wait: `E₂ k i = -A₂ k i` (since `E₂` Hermitian and `E₂ i k = -A₂ i k`!)!
    --   So `(E₁ * E₂) k i = ∑ m, (D₁ k δ_{km} - A₁ k m) * (-A₂ m i)`? No, `E₂ m i` has `m`, not `i`!
    --   INSTEAD use `(E₂ * E₁) i k = -A₂ i k * D₁ k + (A₂ * A₁) i k` — wait: THAT ALREADY PROVED:
    --     `-2 i * A₃ i k = A₂ i k * D₁ k` FOR ALL `k : M`!!
    --   WAIT A SECOND!! WHAT ABOUT `D₁ k`?
    --   Let's check `(A₁ * A₂ + E₁ * E₂) i k = 0`? Wait: we ALSO have `(E₂ * E₁) i k = -i * E₃ i k = +i * A₃ i k` AND `(A₂ * A₁) i k = -i * A₃ i k`, so:
    --     `+i * A₃ i k = -A₂ i k * D₁ k - i * A₃ i k`  ⇒  **`2 i * A₃ i k = -A₂ i k * D₁ k`**!!
    --   Now what is `D₁ k` whenever `A₂ i k ≠ 0`?!
    --   Look at `2 i * A₃ i k = -A₂ i k * D₁ k` AND take `k` with `A₂ i k ≠ 0`:
    --   We STILL have `k ∈ Splus` (since `A₂ i k = 0` for `k ∉ Splus` by `hPart2`!),
    --   AND wait: `A₃ i k` satisfies `|2 i A₃ i k|^2 = |A₂ i k|^2 * (D₁ k)^2`!
    --   Wait: we want `r^2 = (D₁ i)^2 = 4`, NOT `(D₁ k)^2 = 4`!
    --   SO APPLY THE **CONJUGATE TRANSPOSE** TO `(E₂ * E₁) k i`:
    --   Since `E₁ * E₂` is the adjoint of `E₂ * E₁`:
    --   `((E₁ * E₂) k i) = star ((E₂ * E₁) i k)` — no, that's the same `k`!
    --   WHERE DOES `D₁ i = r` APPEAR? IN `(E₁ * E₂) i k` AT `m = i`!
    --   WAIT A SECOND!! Look at `(E₁ * E₂) i k = r * E₂ i k - (A₁ * E₂) i k = -r * A₂ i k - (A₁ * D₂) i k + (A₁ * A₂) i k`!
    --   Does `(A₁ * D₂) i k = 0`?!
    --   Check `(A₁ * D₂) i k = A₁ i k * D₂ k`!
    --   IS `A₁ i k * D₂ k = 0`?!
    --   CHECK `hDA_AD` ON `v₁ + t • v₂` (`v(t) = cos t • v₁ + sin t • v₂`):
    --   `((cos t * D₁ i + cos t * D₁ k + sin t * D₂ k)) * (cos t * A₁ i k + sin t * A₂ i k) = 0` (for `k ≠ i`)!
    --   EVEN BETTER: BY `linear_product_zero_on_plane` ON `span{v₁, v₂}`:
    --   For EVERY `k ≠ i`, `(D(v)_i + D(v)_k) * A(v)_{i k} = 0` for ALL `v ∈ span{v₁, v₂}`!
    --   Since `D(v)_i + D(v)_k = (r + D₁ k) x + (D₂ k) y` and `A(v)_{i k} = A₁ i k * x + A₂ i k * y`:
    --   If `(r + D₁ k, D₂ k) ≠ (0, 0)`, then **`A₁ i k = 0` AND `A₂ i k = 0`**!!
    --   THEREFORE WHENEVER `A₂ i k ≠ 0`: **`D₁ k = -r` AND `D₂ k = 0`!!** (AND for `k = i`: `A₂ i i = 0` by `hDA_AD`? No: for `k = i`, `D₁ i = r`, and `2 i A₃ i i = -A₂ i i * r`, wait: check `k = i` too: on `v(t) = cos t v₁ + sin t v₂`, `2 D(v)_i A(v)_{ii} = D(v)_i^2`, so `2 (r cos t) (cos t A₁ i i + sin t A₂ i i) = r^2 cos^2 t` ⇒ **`A₂ i i = 0`**!!)
    --   OH!! MY!! GOD!! `A₂ i i = 0` AND FOR EVERY `k ≠ i` WITH `A₂ i k ≠ 0`, `D₁ k = -r`!!
    --   SO **`2 i * A₃ i k = -A₂ i k * (-r) = r * A₂ i k`** FOR **EVERY SINGLE `k : M`**!!
    --   SUM `|2 i * A₃ i k|^2 = r^2 * |A₂ i k|^2` OVER ALL `k : M`!!
    --     LHS = `4 * ∑ k, |A₃ i k|^2 = 4 * (A₃ * A₃) i i = 4 * 1 = 4`!!
    --     RHS = `r^2 * ∑ k, |A₂ i k|^2 = r^2 * (A₂ * A₂) i i = r^2 * 1 = r^2`!!
    --   THEREFORE **`r^2 = 4`**!! **Q.E.D. IN 10 LINES!!**
    have hA2_ii : F.A v₂ i i = 0 := by
      have hQuad : ∀ t : ℝ,
          let v : Fin 3 → ℝ := Real.cos t • v₁ + Real.sin t • v₂
          ((2 * (r * Real.cos t) : ℝ) : ℂ) * ((Real.cos t : ℂ) * F.A v₁ i i + (Real.sin t : ℂ) * F.A v₂ i i) =
          (((r * Real.cos t) : ℝ) : ℂ) ^ 2 := by
        intro t
        have hv1 : vec3Dot (Real.cos t • v₁ + Real.sin t • v₂) (Real.cos t • v₁ + Real.sin t • v₂) = 1 := by
          simp only [vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
            hv₁_norm, hONB.2.1, vec3Dot_comm v₂ v₁, hONB.2.2.2.1]
          nlinarith [Real.sin_sq_add_cos_sq t]
        have h := hDA_AD (Real.cos t • v₁ + Real.sin t • v₂) hv1 i i hi
        simp only [ite_true, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hDK1_i, hDK2_i, mul_zero,
          add_zero] at h
        push_cast at h ⊢; linear_combination h
      have h0 := hQuad 0
      have hq := hQuad (Real.pi / 4)
      simp only [Real.cos_zero, Real.sin_zero, mul_one, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_mul, add_zero] at h0
      have hA1_ii : F.A v₁ i i = ((r / 2 : ℝ) : ℂ) := by
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hSub : (r : ℂ) * (2 * F.A v₁ i i - (r : ℂ)) = 0 := by
          push_cast at h0; linear_combination h0
        have h0' := (mul_eq_zero.mp hSub).resolve_left hrc
        push_cast; linear_combination h0' / 2
      rw [hA1_ii] at hq
      have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
      rw [hc, hs] at hq
      have hNZ : ((r * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) : ℝ) : ℂ) ≠ 0 := by
        apply Complex.ofReal_ne_zero.mpr; positivity
      have hSub : (2 : ℂ) * ((r * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) : ℝ) : ℂ) * F.A v₂ i i = 0 := by
        push_cast at hq ⊢; linear_combination hq
      exact (mul_eq_zero.mp hSub).resolve_left (mul_ne_zero (by norm_num) hNZ)
    have hA2_D1 : ∀ k : M, F.A v₂ i k ≠ 0 → F.DK v₁ k = -r := by
      intro k hk
      have hik : i ≠ k := fun h => hk (h ▸ hA2_ii)
      have hLin : ∀ a b : ℝ, (a * (r + F.DK v₁ k) + b * F.DK v₂ k : ℝ) *
          ((a : ℂ) * F.A v₁ i k + (b : ℂ) * F.A v₂ i k) = 0 := by
        intro a b
        by_cases hab : a = 0 ∧ b = 0
        · simp [hab.1, hab.2]
        · have hNpos : 0 < a ^ 2 + b ^ 2 := by
            by_cases ha : a = 0
            · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
              nlinarith [sq_pos_of_ne_zero hb]
            · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
          let s := Real.sqrt (a ^ 2 + b ^ 2)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr hNpos
          have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hNpos.le
          let v : Fin 3 → ℝ := (a / s) • v₁ + (b / s) • v₂
          have hv1 : vec3Dot v v = 1 := by
            simp only [v, vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
              hv₁_norm, hONB.2.1, vec3Dot_comm v₂ v₁, hONB.2.2.2.1]
            field_simp [hs_pos.ne']; linarith [hs_sq]
          have h := hDA_AD v hv1 i k hi
          rw [if_neg hik] at h
          simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hDK1_i, hDK2_i, mul_zero,
            add_zero] at h
          have hMul : ((s : ℂ) ^ 2) * (((((a / s) * r + ((a / s) * F.DK v₁ k + (b / s) * F.DK v₂ k) : ℝ) : ℂ) *
              (((a / s : ℝ) : ℂ) * F.A v₁ i k + ((b / s : ℝ) : ℂ) * F.A v₂ i k))) = 0 := by
            rw [h, mul_zero]
          have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          push_cast at hMul ⊢
          have hEq : ((a : ℂ) * ((r : ℂ) + (F.DK v₁ k : ℂ)) + (b : ℂ) * (F.DK v₂ k : ℂ)) *
              ((a : ℂ) * F.A v₁ i k + (b : ℂ) * F.A v₂ i k) =
              (s : ℂ) ^ 2 * (((a : ℂ) / (s : ℂ) * (r : ℂ) + ((a : ℂ) / (s : ℂ) * (F.DK v₁ k : ℂ) +
                (b : ℂ) / (s : ℂ) * (F.DK v₂ k : ℂ))) *
                ((a : ℂ) / (s : ℂ) * F.A v₁ i k + (b : ℂ) / (s : ℂ) * F.A v₂ i k)) := by
            field_simp [hsc]; ring
          rw [hEq]; exact hMul
      have hZero := linear_product_zero_on_plane (r + F.DK v₁ k) (F.DK v₂ k) (F.A v₁ i k) (F.A v₂ i k)
        (fun a b => by
          have h := hLin a b
          push_cast at h ⊢; linear_combination h)
      rcases hZero with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · exact (hk h2).elim
    -- Now the 3-line magic identity `2 i * F.A v₃ i k = r * F.A v₂ i k` for ALL `k : M`!
    have hMagic : ∀ k : M, (2 : ℂ) * Complex.I * F.A v₃ i k = (r : ℂ) * F.A v₂ i k := by
      intro k
      have hONB' : IsOrientedONB v₂ v₁ (-v₃) := isOrientedONB_swap_neg hONB
      have hP00' := congrFun (congrFun (F.hProd00 v₂ v₁ (-v₃) hONB') i) k
      have hP11' := congrFun (congrFun (F.hProd11 v₂ v₁ (-v₃) hONB') i) k
      have hAneg : F.A (-v₃) = -F.A v₃ := map_neg F.A v₃
      have hEneg : F.E (-v₃) = -F.E v₃ := map_neg F.E v₃
      rw [hAneg, smul_neg] at hP00'
      rw [hEneg, smul_neg] at hP11'
      have hB20 : (F.B v₂ * (F.B v₁)ᴴ) i k = 0 := by
        have hBd : F.B v₂ = Matrix.diagonal (F.DB v₂) := by rw [F.hB v₂, hb0 v₂, zero_smul, add_zero]
        rw [hBd, Matrix.diagonal_mul, hPart1 v₂ i hi, zero_mul]
      have hB20' : ((F.B v₂)ᴴ * F.B v₁) i k = 0 := by
        have hBd : F.B v₂ = Matrix.diagonal (F.DB v₂) := by rw [F.hB v₂, hb0 v₂, zero_smul, add_zero]
        have hBh : (Matrix.diagonal (F.DB v₂))ᴴ = Matrix.diagonal (fun m => star (F.DB v₂ m)) := by
          ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hBd, hBh, Matrix.diagonal_mul, hPart1 v₂ i hi, star_zero, zero_mul]
      simp only [Matrix.add_apply, hB20, hB20', add_zero, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul] at hP00' hP11'
      have hE3_ik : F.E v₃ i k = -F.A v₃ i k := by
        have hEeq := congrFun (congrFun (F.eq_E_of_equatorial v₃) i) k
        simp only [hcK0 v₃, Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply,
          Matrix.diagonal_apply] at hEeq
        by_cases hik : i = k
        · subst hik; simp [hDK3_i] at hEeq; exact hEeq
        · simp [hik] at hEeq; exact hEeq
      have hE2_row : ∀ m : M, F.E v₂ i m = -F.A v₂ i m := by
        intro m
        have hEeq := congrFun (congrFun (F.eq_E_of_equatorial v₂) i) m
        simp only [hcK0 v₂, Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply,
          Matrix.diagonal_apply] at hEeq
        by_cases him : i = m
        · subst him; simp [hDK2_i] at hEeq; exact hEeq
        · simp [him] at hEeq; exact hEeq
      have hE1_eq : F.E v₁ = Matrix.diagonal (fun m => (F.DK v₁ m : ℂ)) - F.A v₁ := by
        rw [F.eq_E_of_equatorial v₁, hcK0 v₁, Complex.ofReal_zero, zero_smul, add_zero]
      have hE2E1 : (F.E v₂ * F.E v₁) i k = -F.A v₂ i k * (F.DK v₁ k : ℂ) + (F.A v₂ * F.A v₁) i k := by
        rw [hE1_eq, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal]
        simp only [Matrix.mul_apply, hE2_row]
        have hNeg : ∑ m : M, -F.A v₂ i m * F.A v₁ m k = -(∑ m : M, F.A v₂ i m * F.A v₁ m k) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hNeg]; ring
      rw [hE3_ik, hE2E1] at hP11'
      have h2i : (2 : ℂ) * Complex.I * F.A v₃ i k = -F.A v₂ i k * (F.DK v₁ k : ℂ) := by
        linear_combination hP00' - hP11'
      by_cases hA2k : F.A v₂ i k = 0
      · rw [hA2k] at h2i ⊢; simp at h2i ⊢; exact h2i
      · rw [hA2_D1 k hA2k, Complex.ofReal_neg] at h2i
        linear_combination h2i
    -- Sum `|2 i * A v₃ i k|^2 = r^2 * |A v₂ i k|^2` over `k : M` → `4 = r^2`!
    have hNorm3 : ∑ k : M, Complex.normSq (F.A v₃ i k) = 1 := by
      have h1 := congrArg Complex.re (hA_on_Splus_sq v₃ hONB.2.2.1 i i hi)
      simp only [ite_true, Complex.one_re, Matrix.mul_apply, Complex.re_sum] at h1
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
      have hAs : star (F.A v₃ i k) = F.A v₃ k i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm v₃).eq k) i
      rw [← hAs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hNorm2 : ∑ k : M, Complex.normSq (F.A v₂ i k) = 1 := by
      have h1 := congrArg Complex.re (hA_on_Splus_sq v₂ hONB.2.1 i i hi)
      simp only [ite_true, Complex.one_re, Matrix.mul_apply, Complex.re_sum] at h1
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
      have hAs : star (F.A v₂ i k) = F.A v₂ k i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm v₂).eq k) i
      rw [← hAs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hSumEq : 4 * (∑ k : M, Complex.normSq (F.A v₃ i k)) =
        r ^ 2 * (∑ k : M, Complex.normSq (F.A v₂ i k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hN := congrArg Complex.normSq (hMagic k)
      simp only [map_mul, Complex.normSq_ofNat, Complex.normSq_I, Complex.normSq_ofReal, mul_one] at hN
      linarith [sq r]
    rw [hNorm3, hNorm2, mul_one, mul_one] at hSumEq
    have hr4 : r ^ 2 = 4 := hSumEq.symm
    rw [hr_sq] at hr4
    simpa [vec3Dot, w, sq] using hr4
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Helper for `r3_classD_Splus_Sminus_structure`: Part (4), 100% diagonality on `Splusᶜ`. -/
private lemma r3_classD_Sminus_diag {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (hcK0 : ∀ v, F.cK v = 0) (hb0 : ∀ v, F.b v = 0)
    (hPart2 : ∀ v, ∀ i ∈ ({i : M | ∃ v, F.DK v i ≠ 0} : Set M),
      ∀ j ∉ ({i : M | ∃ v, F.DK v i ≠ 0} : Set M), F.A v i j = 0 ∧ F.E v i j = 0) :
    let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
    ∀ v, ∀ i ∉ Splus, ∀ j ∉ Splus, i ≠ j → F.A v i j = 0 ∧ F.E v i j = 0 ∧ F.B v i j = 0 := by
  intro Splus v i hi j hj hij
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  have hONB012 : IsOrientedONB e0 e1 e2 := by
    refine ⟨by simp [vec3Dot, e0], by simp [vec3Dot, e1], by simp [vec3Dot, e2],
      by simp [vec3Dot, e0, e1], by simp [vec3Dot, e0, e2], by simp [vec3Dot, e1, e2], ?_⟩
    ext k; fin_cases k <;> simp [vec3Cross, e0, e1, e2]
  have hONB120 : IsOrientedONB e1 e2 e0 := isOrientedONB_cycle hONB012
  have hONB201 : IsOrientedONB e2 e0 e1 := isOrientedONB_cycle hONB120
  have hDecomp : ∀ u : Fin 3 → ℝ, u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
    intro u; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hBij : F.B v i j = 0 := by rw [F.hB v, hb0 v]; simp [hij]
  have hComm_DB : ∀ (u : Fin 3 → ℝ) (a b : M), a ∉ Splus → b ∉ Splus →
      (F.DB u b - F.DB u a) * F.A u a b = 0 := by
    intro u a b ha _hb
    have h01 := congrFun (congrFun (F.hSq01 u) a) b
    have hBu : F.B u = Matrix.diagonal (F.DB u) := by rw [F.hB u, hb0 u, zero_smul, add_zero]
    have hEu : F.E u = Matrix.diagonal (fun m => (F.DK u m : ℂ)) - F.A u := by
      rw [F.eq_E_of_equatorial u, hcK0 u, Complex.ofReal_zero, zero_smul, add_zero]
    have hDa : F.DK u a = 0 := by by_contra h; exact ha ⟨u, h⟩
    rw [hBu, hEu] at h01
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.zero_apply] at h01
    have hEq0 : F.A u a b * F.DB u b - F.DB u a * F.A u a b = 0 := by
      by_cases hab : a = b
      · subst hab; simp [hDa] at h01; exact h01
      · simp [hab] at h01; exact h01
    linear_combination hEq0
  by_cases hSameDB : F.DB e0 i = F.DB e0 j ∧ F.DB e1 i = F.DB e1 j ∧ F.DB e2 i = F.DB e2 j
  · let V := {m : M // m ∉ Splus ∧ F.DB e0 m = F.DB e0 i ∧ F.DB e1 m = F.DB e1 i ∧ F.DB e2 m = F.DB e2 i}
    haveI : Nonempty V := ⟨⟨i, hi, rfl, rfl, rfl⟩⟩
    let eVec : Fin 3 → (Fin 3 → ℝ) := ![e0, e1, e2]
    let xV : Fin 3 → ℝ := fun k => (F.DB (eVec k) i).re
    let yV : Fin 3 → ℝ := fun k => -(F.DB (eVec k) i).im
    let AV : Fin 3 → CMatrix V V := fun k a b => F.A (eVec k) a.1 b.1
    have hBlockV : ∀ (u : Fin 3 → ℝ) (a : V) (m : M),
        (¬ (m ∉ Splus ∧ F.DB e0 m = F.DB e0 i ∧ F.DB e1 m = F.DB e1 i ∧ F.DB e2 m = F.DB e2 i)) →
        F.A u a.1 m = 0 := by
      intro u a m hm
      by_cases hmS : m ∈ Splus
      · have h0 := (hPart2 u m hmS a.1 a.2.1).1
        have hAs : star (F.A u m a.1) = F.A u a.1 m := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm u).eq a.1) m
        rw [← hAs, h0, star_zero]
      · have hDiff : ∃ w : Fin 3 → ℝ, F.DB w m ≠ F.DB w a.1 := by
          by_contra hAll; push_neg at hAll
          apply hm
          exact ⟨hmS, (hAll e0).trans a.2.2.1, (hAll e1).trans a.2.2.2.1, (hAll e2).trans a.2.2.2.2⟩
        obtain ⟨w, hw⟩ := hDiff
        have hPoly : ∀ t : ℝ,
            ((F.DB w m - F.DB w a.1) + (t : ℂ) * (F.DB u m - F.DB u a.1)) *
            (F.A w a.1 m + (t : ℂ) * F.A u a.1 m) = 0 := by
          intro t
          have h := hComm_DB (w + t • u) a.1 m a.2.1 hmS
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
            Matrix.smul_apply, Complex.real_smul] at h
          linear_combination h
        have hDw_ne : F.DB w m - F.DB w a.1 ≠ 0 := sub_ne_zero.mpr hw
        have hAw0 : F.A w a.1 m = 0 := by
          have h0 := hPoly 0
          simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hDw_ne
        by_contra hAu_ne
        have h1 := hPoly 1
        have h2 := hPoly 2
        rw [hAw0, zero_add] at h1 h2
        have h1' : (F.DB w m - F.DB w a.1) + (F.DB u m - F.DB u a.1) = 0 := by
          have h := (mul_eq_zero.mp h1).resolve_right (by simpa using hAu_ne)
          simpa using h
        have h2' : (F.DB w m - F.DB w a.1) + 2 * (F.DB u m - F.DB u a.1) = 0 := by
          have h := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero (by norm_num) hAu_ne)
          simpa using h
        exact hDw_ne (by linear_combination 2 * h1' - h2')
    have hAV_herm : ∀ k : Fin 3, (AV k).IsHermitian := by
      intro k; ext a b
      simpa [AV, Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm (eVec k)).eq a.1) b.1
    have hAV_mul : ∀ (k l : Fin 3) (a b : V),
        (AV k * AV l) a b = (F.A (eVec k) * F.A (eVec l)) a.1 b.1 := by
      intro k l a b
      simp only [Matrix.mul_apply, AV]
      symm
      calc ∑ m : M, F.A (eVec k) a.1 m * F.A (eVec l) m b.1
          = ∑ m ∈ Finset.univ.filter (fun m : M => m ∉ Splus ∧ F.DB e0 m = F.DB e0 i ∧
              F.DB e1 m = F.DB e1 i ∧ F.DB e2 m = F.DB e2 i),
              F.A (eVec k) a.1 m * F.A (eVec l) m b.1 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [hBlockV (eVec k) a m hm, zero_mul]
        _ = ∑ m : V, F.A (eVec k) a.1 m.1 * F.A (eVec l) m.1 b.1 := by
            symm
            refine Finset.sum_nbij (fun m : V => m.1) (fun m _ => ?_) (fun _ _ _ _ h => Subtype.ext h)
              (fun m hm => ?_) (fun _ _ => rfl)
            · simp [m.2]
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact ⟨⟨m, hm⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    have hDB_V : ∀ (k : Fin 3) (m : V), F.DB (eVec k) m.1 = (xV k : ℂ) - Complex.I * (yV k : ℂ) := by
      intro k m
      have hEq : F.DB (eVec k) m.1 = F.DB (eVec k) i := by
        fin_cases k
        · exact m.2.2.1
        · exact m.2.2.2.1
        · exact m.2.2.2.2
      rw [hEq]; apply Complex.ext <;> simp [xV, yV]
    have hU_on_V : ∀ k : Fin 3,
        let Uk : CMatrix (Qubit × V) (Qubit × V) :=
          (xV k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
          (yV k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
          (pauliZ ⊗ₖ AV k)
        ∀ (q1 q2 : Qubit) (a b : V),
          Uk (q1, a) (q2, b) =
            if q1 = 0 ∧ q2 = 0 then F.A (eVec k) a.1 b.1
            else if q1 = 0 ∧ q2 = 1 then F.B (eVec k) a.1 b.1
            else if q1 = 1 ∧ q2 = 0 then (F.B (eVec k))ᴴ a.1 b.1
            else F.E (eVec k) a.1 b.1 := by
      intro k Uk q1 q2 a b
      have hBq : F.B (eVec k) = Matrix.diagonal (F.DB (eVec k)) := by
        rw [F.hB (eVec k), hb0 (eVec k), zero_smul, add_zero]
      have hEq : F.E (eVec k) a.1 b.1 = -F.A (eVec k) a.1 b.1 := by
        have h := congrFun (congrFun (F.eq_E_of_equatorial (eVec k)) a.1) b.1
        have hDa : F.DK (eVec k) a.1 = 0 := by by_contra hd; exact a.2.1 ⟨eVec k, hd⟩
        simp only [hcK0 (eVec k), Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply,
          Matrix.diagonal_apply] at h
        by_cases hab : a.1 = b.1
        · rw [if_pos hab, hDa] at h; simpa using h
        · rw [if_neg hab] at h; simpa using h
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · simp [Uk, pauliX, pauliY, pauliZ, AV]
      · simp only [Uk, hBq, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.diagonal_apply, pauliX, pauliY, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul, ite_true,
          zero_ne_one, and_true, zero_mul, add_zero]
        by_cases hab : a = b
        · subst hab; simp [hDB_V k a]; ring
        · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          simp [hab, hab']
      · simp only [Uk, hBq, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, pauliX, pauliY,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          smul_eq_mul, ite_true, ite_false, one_ne_zero, and_true, zero_mul, add_zero]
        by_cases hab : a = b
        · subst hab; simp [hDB_V k a]; ring
        · have hab' : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
          simp [hab, hab']
      · simp [Uk, pauliX, pauliY, pauliZ, AV, hEq]
    have hMulBlock : ∀ (k l : Fin 3) (q1 q2 : Qubit) (a b : V),
        (((xV k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV k)) *
         ((xV l : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV l : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV l)))
          (q1, a) (q2, b) =
        if q1 = 0 ∧ q2 = 0 then (F.A (eVec k) * F.A (eVec l) + F.B (eVec k) * (F.B (eVec l))ᴴ) a.1 b.1
        else if q1 = 0 ∧ q2 = 1 then (F.A (eVec k) * F.B (eVec l) + F.B (eVec k) * F.E (eVec l)) a.1 b.1
        else if q1 = 1 ∧ q2 = 0 then ((F.B (eVec k))ᴴ * F.A (eVec l) + F.E (eVec k) * (F.B (eVec l))ᴴ) a.1 b.1
        else ((F.B (eVec k))ᴴ * F.B (eVec l) + F.E (eVec k) * F.E (eVec l)) a.1 b.1 := by
      intro k l q1 q2 a b
      simp only [Matrix.mul_apply]
      rw [sum_prod_outer (α := Qubit) (β := V), Fin.sum_univ_two]
      simp_rw [hU_on_V k, hU_on_V l]
      have hBk : F.B (eVec k) = Matrix.diagonal (F.DB (eVec k)) := by rw [F.hB _, hb0 _, zero_smul, add_zero]
      have hBl : F.B (eVec l) = Matrix.diagonal (F.DB (eVec l)) := by rw [F.hB _, hb0 _, zero_smul, add_zero]
      have hEk : ∀ x : V, ∀ m : M, F.E (eVec k) x.1 m = -F.A (eVec k) x.1 m := by
        intro x m
        have h := congrFun (congrFun (F.eq_E_of_equatorial (eVec k)) x.1) m
        have hDx : F.DK (eVec k) x.1 = 0 := by by_contra hd; exact x.2.1 ⟨eVec k, hd⟩
        simp only [hcK0 _, Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.diagonal_apply] at h
        by_cases hxm : x.1 = m
        · rw [if_pos hxm, hDx] at h; simpa using h
        · rw [if_neg hxm] at h; simpa using h
      have hEl : ∀ m : M, ∀ y : V, F.E (eVec l) m y.1 = -F.A (eVec l) m y.1 := by
        intro m y
        have h := congrFun (congrFun (F.eq_E_of_equatorial (eVec l)) m) y.1
        have hDy : F.DK (eVec l) y.1 = 0 := by by_contra hd; exact y.2.1 ⟨eVec l, hd⟩
        simp only [hcK0 _, Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.diagonal_apply] at h
        by_cases hmy : m = y.1
        · subst hmy; rw [if_pos rfl, hDy] at h; simpa using h
        · rw [if_neg hmy] at h; simpa using h
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false, and_self]
        change (AV k * AV l) a b + _ = _
        rw [hAV_mul k l a b]
        congr 1
        rw [hBk, hBl, Matrix.diagonal_mul]
        rw [Finset.sum_eq_single a]
        · simp
        · intro m _ hma; have hma' : a.1 ≠ m.1 := fun h => hma (Subtype.ext h.symm)
          simp [hma']
        · intro h; exact (h (Finset.mem_univ a)).elim
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false, and_self]
        have h1 : ∑ m : V, F.A (eVec k) a.1 m.1 * F.B (eVec l) m.1 b.1 = (F.A (eVec k) * F.B (eVec l)) a.1 b.1 := by
          rw [hBl, Matrix.mul_diagonal]
          rw [Finset.sum_eq_single b]
          · simp
          · intro m _ hmb; have hmb' : m.1 ≠ b.1 := fun h => hmb (Subtype.ext h)
            simp [hmb']
          · intro h; exact (h (Finset.mem_univ b)).elim
        have h2 : ∑ m : V, F.B (eVec k) a.1 m.1 * F.E (eVec l) m.1 b.1 = (F.B (eVec k) * F.E (eVec l)) a.1 b.1 := by
          rw [hBk, Matrix.diagonal_mul]
          rw [Finset.sum_eq_single a]
          · simp
          · intro m _ hma; have hma' : a.1 ≠ m.1 := fun h => hma (Subtype.ext h.symm)
            simp [hma']
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [h1, h2]; rfl
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false, and_self]
        have h1 : ∑ m : V, (F.B (eVec k))ᴴ a.1 m.1 * F.A (eVec l) m.1 b.1 = ((F.B (eVec k))ᴴ * F.A (eVec l)) a.1 b.1 := by
          have hBh : (F.B (eVec k))ᴴ = Matrix.diagonal (fun m => star (F.DB (eVec k) m)) := by
            rw [hBk]; ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : c = r
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hBh, Matrix.diagonal_mul]
          rw [Finset.sum_eq_single a]
          · simp
          · intro m _ hma; have hma' : a.1 ≠ m.1 := fun h => hma (Subtype.ext h.symm)
            simp [hma']
          · intro h; exact (h (Finset.mem_univ a)).elim
        have h2 : ∑ m : V, F.E (eVec k) a.1 m.1 * (F.B (eVec l))ᴴ m.1 b.1 = (F.E (eVec k) * (F.B (eVec l))ᴴ) a.1 b.1 := by
          have hBh : (F.B (eVec l))ᴴ = Matrix.diagonal (fun m => star (F.DB (eVec l) m)) := by
            rw [hBl]; ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : c = r
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hBh, Matrix.mul_diagonal]
          rw [Finset.sum_eq_single b]
          · simp
          · intro m _ hmb; have hmb' : m.1 ≠ b.1 := fun h => hmb (Subtype.ext h)
            simp [hmb']
          · intro h; exact (h (Finset.mem_univ b)).elim
        rw [h1, h2]; rfl
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false, and_self]
        have h1 : ∑ m : V, (F.B (eVec k))ᴴ a.1 m.1 * F.B (eVec l) m.1 b.1 = ((F.B (eVec k))ᴴ * F.B (eVec l)) a.1 b.1 := by
          have hBh : (F.B (eVec k))ᴴ = Matrix.diagonal (fun m => star (F.DB (eVec k) m)) := by
            rw [hBk]; ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : c = r
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hBh, Matrix.diagonal_mul]
          rw [Finset.sum_eq_single a]
          · simp
          · intro m _ hma; have hma' : a.1 ≠ m.1 := fun h => hma (Subtype.ext h.symm)
            simp [hma']
          · intro h; exact (h (Finset.mem_univ a)).elim
        have h2 : ∑ m : V, F.E (eVec k) a.1 m.1 * F.E (eVec l) m.1 b.1 = (F.E (eVec k) * F.E (eVec l)) a.1 b.1 := by
          have hEprod : ∀ m : M, F.E (eVec k) a.1 m * F.E (eVec l) m b.1 = F.A (eVec k) a.1 m * F.A (eVec l) m b.1 := by
            intro m; rw [hEk a m, hEl m b]; ring
          simp only [Matrix.mul_apply, hEprod]
          exact hAV_mul k l a b
        rw [h1, h2]; rfl
    have hSqV : ∀ k : Fin 3,
        let Uk := (xV k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV k)
        Uk * Uk = 1 := by
      intro k; ext ⟨q1, a⟩ ⟨q2, b⟩
      rw [hMulBlock k k q1 q2 a b]
      have hvk1 : vec3Dot (eVec k) (eVec k) = 1 := by
        fin_cases k <;> simp [eVec, e0, e1, e2, vec3Dot]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · simp only [ite_true, and_self, Matrix.one_apply, Prod.mk.injEq, true_and]
        have h := congrFun (congrFun (F.hSq00 (eVec k)) a.1) b.1
        rw [hvk1, Complex.ofReal_one, one_smul] at h
        simpa [Matrix.one_apply, Subtype.coe_inj] using h
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false,
          Matrix.one_apply, Prod.mk.injEq, false_and]
        exact congrFun (congrFun (F.hSq01 (eVec k)) a.1) b.1
      · simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false,
          Matrix.one_apply, Prod.mk.injEq, false_and]
        have h := congrFun (congrFun (congrArg Matrix.conjTranspose (F.hSq01 (eVec k))) a.1) b.1
        simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
          (F.A_herm _).eq, (F.E_herm _).eq, add_comm] using h
      · simp only [ite_false, one_ne_zero, and_false, Matrix.one_apply, Prod.mk.injEq, true_and]
        have h := congrFun (congrFun (F.hSq11 (eVec k)) a.1) b.1
        rw [hvk1, Complex.ofReal_one, one_smul] at h
        simpa [Matrix.one_apply, Subtype.coe_inj] using h
    have hProdV :
        let U0 := (xV 0 : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV 0 : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV 0)
        let U1 := (xV 1 : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV 1 : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV 1)
        let U2 := (xV 2 : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV 2 : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV 2)
        U0 * U1 = Complex.I • U2 := by
      ext ⟨q1, a⟩ ⟨q2, b⟩
      rw [hMulBlock 0 1 q1 q2 a b, Matrix.smul_apply, smul_eq_mul, hU_on_V 2 q1 q2 a b]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · simpa [eVec] using congrFun (congrFun (F.hProd00 e0 e1 e2 hONB012) a.1) b.1
      · simpa [eVec] using congrFun (congrFun (F.hProd01 e0 e1 e2 hONB012) a.1) b.1
      · have hONB' : IsOrientedONB e1 e0 (-e2) := isOrientedONB_swap_neg hONB012
        have h := congrFun (congrFun (congrArg Matrix.conjTranspose (F.hProd01 e1 e0 (-e2) hONB')) a.1) b.1
        have hBneg : F.B (-e2) = -F.B e2 := map_neg F.B e2
        rw [hBneg, smul_neg, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (F.A_herm _).eq, (F.E_herm _).eq] at h
        simp only [eVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false,
          Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.star_def, Complex.conj_I, neg_mul, neg_neg] at h ⊢
        linear_combination h
      · simpa [eVec] using congrFun (congrFun (F.hProd11 e0 e1 e2 hONB012) a.1) b.1
    have hAntiV : ∀ j1 k1 : Fin 3, j1 ≠ k1 →
        let Uj := (xV j1 : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV j1 : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV j1)
        let Uk := (xV k1 : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) + (yV k1 : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) + (pauliZ ⊗ₖ AV k1)
        Uj * Uk + Uk * Uj = 0 := by
      intro j1 k1 hjk
      have hAntiPair : ∀ (v1 v2 v3 : Fin 3 → ℝ), IsOrientedONB v1 v2 v3 →
          ∀ (a1 b1 : Qubit) (a b : V),
            (if a1 = 0 ∧ b1 = 0 then (F.A v1 * F.A v2 + F.B v1 * (F.B v2)ᴴ) a.1 b.1
             else if a1 = 0 ∧ b1 = 1 then (F.A v1 * F.B v2 + F.B v1 * F.E v2) a.1 b.1
             else if a1 = 1 ∧ b1 = 0 then ((F.B v1)ᴴ * F.A v2 + F.E v1 * (F.B v2)ᴴ) a.1 b.1
             else ((F.B v1)ᴴ * F.B v2 + F.E v1 * F.E v2) a.1 b.1) +
            (if a1 = 0 ∧ b1 = 0 then (F.A v2 * F.A v1 + F.B v2 * (F.B v1)ᴴ) a.1 b.1
             else if a1 = 0 ∧ b1 = 1 then (F.A v2 * F.B v1 + F.B v2 * F.E v1) a.1 b.1
             else if a1 = 1 ∧ b1 = 0 then ((F.B v2)ᴴ * F.A v1 + F.E v2 * (F.B v1)ᴴ) a.1 b.1
             else ((F.B v2)ᴴ * F.B v1 + F.E v2 * F.E v1) a.1 b.1) = 0 := by
        intro v1 v2 v3 hONBp a1 b1 a b
        have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
        have hb1 : b1 = 0 ∨ b1 = 1 := by fin_cases b1 <;> simp
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · have h := congrFun (congrFun (F.hAnti00 v1 v2 v3 hONBp) a.1) b.1
          simp only [ite_true, and_self, Matrix.add_apply, Matrix.zero_apply] at h ⊢
          linear_combination h
        · have h := congrFun (congrFun (F.hAnti01 v1 v2 v3 hONBp) a.1) b.1
          simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false,
            Matrix.add_apply, Matrix.zero_apply] at h ⊢
          linear_combination h
        · have h := congrFun (congrFun (congrArg Matrix.conjTranspose (F.hAnti01 v1 v2 v3 hONBp)) a.1) b.1
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
            (F.A_herm _).eq, (F.E_herm _).eq, Matrix.add_apply, Matrix.zero_apply,
            ite_true, ite_false, zero_ne_one, one_ne_zero, and_true, and_false] at h ⊢
          linear_combination h
        · have h1 := congrFun (congrFun (F.hProd11 v1 v2 v3 hONBp) a.1) b.1
          have h2 := congrFun (congrFun (F.hProd11 v2 v1 (-v3) (isOrientedONB_swap_neg hONBp)) a.1) b.1
          have hEn : F.E (-v3) = -F.E v3 := map_neg F.E v3
          rw [hEn, smul_neg] at h2
          simp only [ite_false, one_ne_zero, and_false, false_and, Matrix.add_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linear_combination h1 + h2
      ext ⟨q1, a⟩ ⟨q2, b⟩
      simp only [Matrix.add_apply, Matrix.zero_apply, hMulBlock j1 k1 q1 q2 a b, hMulBlock k1 j1 q1 q2 a b]
      fin_cases j1 <;> fin_cases k1
      · exact (hjk rfl).elim
      · exact hAntiPair e0 e1 e2 hONB012 q1 q2 a b
      · exact hAntiPair e0 e2 (-e1) (isOrientedONB_swap_neg hONB201) q1 q2 a b
      · exact hAntiPair e1 e0 (-e2) (isOrientedONB_swap_neg hONB012) q1 q2 a b
      · exact (hjk rfl).elim
      · exact hAntiPair e1 e2 e0 hONB120 q1 q2 a b
      · exact hAntiPair e2 e0 e1 hONB201 q1 q2 a b
      · exact hAntiPair e2 e1 (-e0) (isOrientedONB_swap_neg hONB120) q1 q2 a b
      · exact (hjk rfl).elim
    have hScalar := (theorem_R3_3_pauli_kernel_pure_choi xV yV AV hSqV hAntiV hProdV).2.2.2
    let iV : V := ⟨i, hi, rfl, rfl, rfl⟩
    let jV : V := ⟨j, hj, hSameDB.1.symm, hSameDB.2.1.symm, hSameDB.2.2.symm⟩
    have hijV : iV ≠ jV := fun h => hij (congrArg Subtype.val h)
    have hAe : F.A e0 i j = 0 ∧ F.A e1 i j = 0 ∧ F.A e2 i j = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have h := congrFun (congrFun (hScalar 0) iV) jV
        simpa [AV, eVec, Matrix.one_apply, hijV] using h
      · have h := congrFun (congrFun (hScalar 1) iV) jV
        simpa [AV, eVec, Matrix.one_apply, hijV] using h
      · have h := congrFun (congrFun (hScalar 2) iV) jV
        simpa [AV, eVec, Matrix.one_apply, hijV] using h
    have hAij : F.A v i j = 0 := by
      rw [hDecomp v, map_add, map_add, map_smul, map_smul, map_smul]
      simp [hAe.1, hAe.2.1, hAe.2.2]
    have hEij : F.E v i j = 0 := by
      have h := congrFun (congrFun (F.eq_E_of_equatorial v) i) j
      simp [hcK0 v, hij, hAij] at h; exact h
    exact ⟨hAij, hEij, hBij⟩
  · have hDiff : ∃ w : Fin 3 → ℝ, F.DB w j ≠ F.DB w i := by
      by_contra hAll; push_neg at hAll
      exact hSameDB ⟨(hAll e0).symm, (hAll e1).symm, (hAll e2).symm⟩
    obtain ⟨w, hw⟩ := hDiff
    have hPoly : ∀ t : ℝ,
        ((F.DB w j - F.DB w i) + (t : ℂ) * (F.DB v j - F.DB v i)) *
        (F.A w i j + (t : ℂ) * F.A v i j) = 0 := by
      intro t
      have h := hComm_DB (w + t • v) i j hi hj
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul] at h
      linear_combination h
    have hDw_ne : F.DB w j - F.DB w i ≠ 0 := sub_ne_zero.mpr hw
    have hAw0 : F.A w i j = 0 := by
      have h0 := hPoly 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hDw_ne
    have hAij : F.A v i j = 0 := by
      by_contra hAv
      have h1 := hPoly 1
      have h2 := hPoly 2
      rw [hAw0, zero_add] at h1 h2
      have h1' : (F.DB w j - F.DB w i) + (F.DB v j - F.DB v i) = 0 := by
        have h := (mul_eq_zero.mp h1).resolve_right (by simpa using hAv); simpa using h
      have h2' : (F.DB w j - F.DB w i) + 2 * (F.DB v j - F.DB v i) = 0 := by
        have h := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero (by norm_num) hAv); simpa using h
      exact hDw_ne (by linear_combination 2 * h1' - h2')
    have hEij : F.E v i j = 0 := by
      have h := congrFun (congrFun (F.eq_E_of_equatorial v) i) j
      simp [hcK0 v, hij, hAij] at h; exact h
    exact ⟨hAij, hEij, hBij⟩

/-- **Class-D Complete Structure (`cK ≡ 0, b ≡ 0`) — Full 4-Part Theorem:** -/
theorem r3_classD_Splus_Sminus_structure_full {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (hcK0 : ∀ v, F.cK v = 0) (hb0 : ∀ v, F.b v = 0) :
    let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
    (∀ v, ∀ i ∈ Splus, F.DB v i = 0) ∧
    (∀ v, ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v i j = 0 ∧ F.E v i j = 0) ∧
    (∀ i ∈ Splus, (F.DK ![1, 0, 0] i) ^ 2 + (F.DK ![0, 1, 0] i) ^ 2 + (F.DK ![0, 0, 1] i) ^ 2 = 4) ∧
    (∀ v, ∀ i ∉ Splus, ∀ j ∉ Splus, i ≠ j → F.A v i j = 0 ∧ F.E v i j = 0 ∧ F.B v i j = 0) := by
  have h123 := r3_classD_Splus_Sminus_structure F hcK0 hb0
  exact ⟨h123.1, h123.2.1, h123.2.2, r3_classD_Sminus_diag F hcK0 hb0 h123.2.1⟩

/-- Helper: Any matrix `R : CMatrix (Qubit × M) (Qubit × M)` that commutes with `pauliX ⊗ₖ 1`,
`pauliY ⊗ₖ 1`, and `pauliZ ⊗ₖ 1` is of the exact form `(1 : CMatrix Qubit Qubit) ⊗ₖ P` with
`P m1 m2 := R (0, m1) (0, m2)`. -/
private lemma commute_pauli_tensor_one_eq {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Qubit × M) (Qubit × M))
    (hX : R * (pauliX ⊗ₖ (1 : CMatrix M M)) = (pauliX ⊗ₖ (1 : CMatrix M M)) * R)
    (hZ : R * (pauliZ ⊗ₖ (1 : CMatrix M M)) = (pauliZ ⊗ₖ (1 : CMatrix M M)) * R) :
    R = (1 : CMatrix Qubit Qubit) ⊗ₖ (fun m1 m2 => R (0, m1) (0, m2)) := by
  have hZmul : ∀ q1 q2 : Qubit, ∀ m1 m2 : M,
      (R * (pauliZ ⊗ₖ (1 : CMatrix M M))) (q1, m1) (q2, m2) = (if q2 = 0 then 1 else -1) * R (q1, m1) (q2, m2) ∧
      ((pauliZ ⊗ₖ (1 : CMatrix M M)) * R) (q1, m1) (q2, m2) = (if q1 = 0 then 1 else -1) * R (q1, m1) (q2, m2) := by
    intro q1 q2 m1 m2
    constructor
    · rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, R (q1, m1) (0, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (0, x) (q2, m2) =
          if q2 = 0 then R (q1, m1) (0, m2) else 0 := by
        rw [Finset.sum_eq_single m2]
        · fin_cases q2 <;> simp [pauliZ]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, hxm]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      have h1 : ∑ x : M, R (q1, m1) (1, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (1, x) (q2, m2) =
          if q2 = 1 then -R (q1, m1) (1, m2) else 0 := by
        rw [Finset.sum_eq_single m2]
        · fin_cases q2 <;> simp [pauliZ]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, hxm]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      rw [h0, h1]; fin_cases q2 <;> simp
    · rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (q1, m1) (0, x) * R (0, x) (q2, m2) =
          if q1 = 0 then R (0, m1) (q2, m2) else 0 := by
        rw [Finset.sum_eq_single m1]
        · fin_cases q1 <;> simp [pauliZ]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, Ne.symm hxm]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      have h1 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (q1, m1) (1, x) * R (1, x) (q2, m2) =
          if q1 = 1 then -R (1, m1) (q2, m2) else 0 := by
        rw [Finset.sum_eq_single m1]
        · fin_cases q1 <;> simp [pauliZ]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, Ne.symm hxm]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      rw [h0, h1]; fin_cases q1 <;> simp
  have hXmul : ∀ m1 m2 : M,
      (R * (pauliX ⊗ₖ (1 : CMatrix M M))) (0, m1) (1, m2) = R (0, m1) (0, m2) ∧
      ((pauliX ⊗ₖ (1 : CMatrix M M)) * R) (0, m1) (1, m2) = R (1, m1) (1, m2) := by
    intro m1 m2
    constructor
    · rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, R (0, m1) (0, x) * (pauliX ⊗ₖ (1 : CMatrix M M)) (0, x) (1, m2) = R (0, m1) (0, m2) := by
        rw [Finset.sum_eq_single m2]
        · simp [pauliX]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, hxm]
        · intro h; exact (h (Finset.mem_univ m2)).elim
      have h1 : ∑ x : M, R (0, m1) (1, x) * (pauliX ⊗ₖ (1 : CMatrix M M)) (1, x) (1, m2) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [pauliX]
      rw [h0, h1, add_zero]
    · rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, (pauliX ⊗ₖ (1 : CMatrix M M)) (0, m1) (0, x) * R (0, x) (1, m2) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [pauliX]
      have h1 : ∑ x : M, (pauliX ⊗ₖ (1 : CMatrix M M)) (0, m1) (1, x) * R (1, x) (1, m2) = R (1, m1) (1, m2) := by
        rw [Finset.sum_eq_single m1]
        · simp [pauliX]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, Ne.symm hxm]
        · intro h; exact (h (Finset.mem_univ m1)).elim
      rw [h0, h1, zero_add]
  ext ⟨q1, m1⟩ ⟨q2, m2⟩
  fin_cases q1 <;> fin_cases q2
  · simp [Matrix.kroneckerMap_apply]
  · have h := congrFun (congrFun hZ (0, m1)) (1, m2)
    rw [(hZmul 0 1 m1 m2).1, (hZmul 0 1 m1 m2).2] at h
    simp only [ite_true, ite_false, one_ne_zero, one_mul, neg_mul] at h
    have h0 : R (0, m1) (1, m2) = 0 := by linear_combination -h / 2
    simp [Matrix.kroneckerMap_apply, h0]
  · have h := congrFun (congrFun hZ (1, m1)) (0, m2)
    rw [(hZmul 1 0 m1 m2).1, (hZmul 1 0 m1 m2).2] at h
    simp only [ite_true, ite_false, one_ne_zero, one_mul, neg_mul] at h
    have h0 : R (1, m1) (0, m2) = 0 := by linear_combination h / 2
    simp [Matrix.kroneckerMap_apply, h0]
  · have h := congrFun (congrFun hX (0, m1)) (1, m2)
    rw [(hXmul m1 m2).1, (hXmul m1 m2).2] at h
    simp [Matrix.kroneckerMap_apply, h]


/-- Helper 1 for `r3_classD_Z_axis_lock`: For any Class-D unitary `g` with `Splus`,
`R_a := g * (single a a 1 ⊗ₖ Pplus) * gᴴ` equals `1 ⊗ₖ P_a` with orthogonal projections `P0, P1`. -/
private lemma classD_Splus_proj_tensor {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (hcK0 : ∀ v, F.cK v = 0) (hb0 : ∀ v, F.b v = 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hFA : ∀ v m1 m2, F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2))
    (hFB : ∀ v m1 m2, F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2))
    (hFE : ∀ v m1 m2, F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2)) :
    let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
    let Pplus : CMatrix M M := Matrix.diagonal (fun i => if i ∈ Splus then (1 : ℂ) else 0)
    let R0 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
    let R1 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
    let P0 : CMatrix M M := fun m1 m2 => R0 (0, m1) (0, m2)
    let P1 : CMatrix M M := fun m1 m2 => R1 (0, m1) (0, m2)
    R0 = (1 : CMatrix Qubit Qubit) ⊗ₖ P0 ∧
    R1 = (1 : CMatrix Qubit Qubit) ⊗ₖ P1 ∧
    P0 * P0 = P0 ∧ P1 * P1 = P1 ∧ P0 * P1 = 0 ∧ P1 * P0 = 0 := by
  intro Splus Pplus R0 R1 P0 P1
  have hStr := r3_classD_Splus_Sminus_structure_full F hcK0 hb0
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  have hP0_pauli : pauliVec e0 = pauliX := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, e0, pauliX, pauliY, pauliZ]
  have hP2_pauli : pauliVec e2 = pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, e2, pauliX, pauliY, pauliZ]
  have hCommU : ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) := by
    intro a v
    have hU_herm : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (pauliVec_herm v).eq, Matrix.mul_assoc]
    have hB_Splus : ∀ m1 m2 : M, (m1 ∈ Splus ∨ m2 ∈ Splus) → F.B v m1 m2 = 0 := by
      intro m1 m2 hS
      rw [F.hB v, hb0 v, zero_smul, add_zero, Matrix.diagonal_apply]
      by_cases hm : m1 = m2
      · subst hm; rw [if_pos rfl]; exact hStr.1 v m1 (hS.elim id id)
      · rw [if_neg hm]
    have hAE_cross : ∀ m1 m2 : M, (m1 ∈ Splus ∧ m2 ∉ Splus) ∨ (m1 ∉ Splus ∧ m2 ∈ Splus) →
        F.A v m1 m2 = 0 ∧ F.E v m1 m2 = 0 := by
      rintro m1 m2 (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hStr.2.1 v m1 h1 m2 h2
      · have h := hStr.2.1 v m2 h2 m1 h1
        have hAs : F.A v m1 m2 = star (F.A v m2 m1) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (F.A_herm v).eq m1) m2).symm
        have hEs : F.E v m1 m2 = star (F.E v m2 m1) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (F.E_herm v).eq m1) m2).symm
        rw [hAs, hEs, h.1, h.2, star_zero]; exact ⟨rfl, rfl⟩
    have hEntry : ∀ q1 q2 : Qubit, ∀ m1 m2 : M,
        (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) =
        if q1 = 0 ∧ q2 = 0 then F.A v m1 m2
        else if q1 = 0 ∧ q2 = 1 then F.B v m1 m2
        else if q1 = 1 ∧ q2 = 0 then star (F.B v m2 m1)
        else F.E v m1 m2 := by
      intro q1 q2 m1 m2
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · simp [(hFA v m1 m2).symm]
      · simp [(hFB v m1 m2).symm]
      · have hCT := congrFun (congrFun hU_herm.eq (1, m1)) (0, m2)
        simp only [Matrix.conjTranspose_apply] at hCT
        rw [← hCT, ← hFB v m2 m1]; simp
      · simp [(hFE v m1 m2).symm]
    ext ⟨q1, m1⟩ ⟨q2, m2⟩
    have hL : ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (q1, m1) (q2, m2) =
        (if q1 = a ∧ m1 ∈ Splus then (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (q1, m1)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply, ite_true]
        by_cases hq : q1 = a
        · subst hq; by_cases hm : m1 ∈ Splus <;> simp [hm]
        · have hq' : a ≠ q1 := Ne.symm hq
          by_cases hm : m1 ∈ Splus <;> simp [hq, hq', hm]
      · rintro ⟨q, m⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
        by_cases hm : m1 = m
        · subst hm; have hq : q1 ≠ q := fun h => hne (by subst h; rfl)
          have hq' : ¬(a = q1 ∧ a = q) := fun ⟨h1, h2⟩ => hq (h1.symm.trans h2)
          simp [hq']
        · simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ((gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus)) (q1, m1) (q2, m2) =
        (if q2 = a ∧ m2 ∈ Splus then (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (q2, m2)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply, ite_true]
        by_cases hq : q2 = a
        · subst hq; by_cases hm : m2 ∈ Splus <;> simp [hm]
        · have hq' : a ≠ q2 := Ne.symm hq
          by_cases hm : m2 ∈ Splus <;> simp [hq, hq', hm]
      · rintro ⟨q, m⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
        by_cases hm : m = m2
        · subst hm; have hq : q ≠ q2 := fun h => hne (by subst h; rfl)
          have hq' : ¬(a = q ∧ a = q2) := fun ⟨h1, h2⟩ => hq (h1.symm.trans h2)
          simp [hq']
        · simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    by_cases h1 : q1 = a ∧ m1 ∈ Splus <;> by_cases h2 : q2 = a ∧ m2 ∈ Splus
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2, hEntry q1 q2 m1 m2]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hm2 : m2 ∉ Splus := fun hm => h2 ⟨h1.1, hm⟩
        simp [(hAE_cross m1 m2 (Or.inl ⟨h1.2, hm2⟩)).1]
      · simp [hB_Splus m1 m2 (Or.inl h1.2)]
      · simp [hB_Splus m2 m1 (Or.inr h1.2)]
      · have hm2 : m2 ∉ Splus := fun hm => h2 ⟨h1.1, hm⟩
        simp [(hAE_cross m1 m2 (Or.inl ⟨h1.2, hm2⟩)).2]
    · rw [if_neg h1, if_pos h2, hEntry q1 q2 m1 m2]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hm1 : m1 ∉ Splus := fun hm => h1 ⟨h2.1, hm⟩
        simp [(hAE_cross m1 m2 (Or.inr ⟨hm1, h2.2⟩)).1]
      · simp [hB_Splus m1 m2 (Or.inr h2.2)]
      · simp [hB_Splus m2 m1 (Or.inl h2.2)]
      · have hm1 : m1 ∉ Splus := fun hm => h1 ⟨h2.1, hm⟩
        simp [(hAE_cross m1 m2 (Or.inr ⟨hm1, h2.2⟩)).2]
    · rw [if_neg h1, if_neg h2]
  have hR_comm : ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) =
      (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) := by
    intro a v
    have h1 := congrArg (fun X => g * X * gᴴ) (hCommU a v)
    simp only [Matrix.mul_assoc] at h1
    have hL : (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) =
        g * ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * ((pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ)))) := by
      simp only [Matrix.mul_assoc, hgr, Matrix.mul_one]
    have hR' : (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) =
        (g * gᴴ) * ((pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ))) := by
      rw [hgr, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hL, hR']
    simpa only [Matrix.mul_assoc] using h1
  have hR0_eq : R0 = (1 : CMatrix Qubit Qubit) ⊗ₖ P0 :=
    commute_pauli_tensor_one_eq R0
      (by simpa [hP0_pauli] using hR_comm 0 e0)
      (by simpa [hP2_pauli] using hR_comm 0 e2)
  have hR1_eq : R1 = (1 : CMatrix Qubit Qubit) ⊗ₖ P1 :=
    commute_pauli_tensor_one_eq R1
      (by simpa [hP0_pauli] using hR_comm 1 e0)
      (by simpa [hP2_pauli] using hR_comm 1 e2)
  have hPplus_sq : Pplus * Pplus = Pplus := by
    ext i j; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : i ∈ Splus <;> simp [hs]
    · simp [h]
  have hP0_sq : P0 * P0 = P0 := by
    have hR0_sq : R0 * R0 = R0 := by
      simp only [R0, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, hPplus_sq]
      have hS0 : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS0]
    rw [hR0_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR0_sq
    ext m1 m2; simpa using congrFun (congrFun hR0_sq (0, m1)) (0, m2)
  have hP1_sq : P1 * P1 = P1 := by
    have hR1_sq : R1 * R1 = R1 := by
      simp only [R1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.single 1 1 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, hPplus_sq]
      have hS1 : Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = Matrix.single 1 1 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS1]
    rw [hR1_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR1_sq
    ext m1 m2; simpa using congrFun (congrFun hR1_sq (0, m1)) (0, m2)
  have hP01 : P0 * P1 = 0 := by
    have hR01 : R0 * R1 = 0 := by
      simp only [R0, R1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul]
      have hS01 : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS01, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
    rw [hR0_eq, hR1_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR01
    ext m1 m2; simpa using congrFun (congrFun hR01 (0, m1)) (0, m2)
  have hP10 : P1 * P0 = 0 := by
    have hR10 : R1 * R0 = 0 := by
      simp only [R0, R1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.single 1 1 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul]
      have hS10 : Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 0 0 1 = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS10, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
    rw [hR0_eq, hR1_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hR10
    ext m1 m2; simpa using congrFun (congrFun hR10 (0, m1)) (0, m2)
  exact ⟨hR0_eq, hR1_eq, hP0_sq, hP1_sq, hP01, hP10⟩

/-- Helper 2 for `r3_classD_Z_axis_lock`: On every `m ∉ Splus`, `Tr_A(g * (pauliZ ⊗ₖ single m m 1) * gᴴ) = 0`. -/
private lemma classD_Sminus_trA_pauliZ_zero {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (hcK0 : ∀ v, F.cK v = 0) (hb0 : ∀ v, F.b v = 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgr : g * gᴴ = 1)
    (hFA : ∀ v m1 m2, F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2))
    (hFB : ∀ v m1 m2, F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2))
    (m : M) (hm : m ∉ ({i | ∃ v, F.DK v i ≠ 0} : Set M)) (m1 m2 : M) :
    (g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ) (0, m1) (0, m2) +
    (g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ) (1, m1) (1, m2) = 0 := by
  let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
  have hStr := r3_classD_Splus_Sminus_structure_full F hcK0 hb0
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  have hA_diag : ∀ v : Fin 3 → ℝ, ∀ k : M, k ≠ m → F.A v m k = 0 ∧ F.A v k m = 0 := by
    intro v k hkm
    by_cases hk : k ∈ Splus
    · have h1 := (hStr.2.1 v k hk m hm).1
      have h2 : F.A v m k = star (F.A v k m) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (F.A_herm v).eq m) k).symm
      exact ⟨by rw [h2, h1, star_zero], h1⟩
    · exact ⟨(hStr.2.2.2 v m hm k hk hkm.symm).1, (hStr.2.2.2 v k hk m hm hkm).1⟩
  have hB_diag : ∀ v : Fin 3 → ℝ, ∀ k : M, k ≠ m → F.B v m k = 0 ∧ F.B v k m = 0 := by
    intro v k hkm
    rw [F.hB v, hb0 v, zero_smul, add_zero]
    simp [hkm, hkm.symm]
  let a0 : ℝ := (F.A e0 m m).re
  let a1 : ℝ := (F.A e1 m m).re
  have hAim : ∀ v : Fin 3 → ℝ, (F.A v m m).im = 0 := fun v => by
    have h := congrFun (congrFun (F.A_herm v).eq m) m
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  have hu_ex : ∃ u : Fin 3 → ℝ, vec3Dot u u = 1 ∧ F.A u m m = 0 := by
    by_cases h01 : a0 = 0 ∧ a1 = 0
    · refine ⟨e0, by simp [vec3Dot, e0], Complex.ext h01.1 (hAim e0)⟩
    · have hpos : 0 < a0 ^ 2 + a1 ^ 2 := by
        by_cases ha : a0 = 0
        · have hb : a1 ≠ 0 := fun h => h01 ⟨ha, h⟩
          nlinarith [sq_pos_of_ne_zero hb]
        · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg a1]
      let s := Real.sqrt (a0 ^ 2 + a1 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs_sq : s ^ 2 = a0 ^ 2 + a1 ^ 2 := Real.sq_sqrt hpos.le
      let u : Fin 3 → ℝ := ![-a1 / s, a0 / s, 0]
      refine ⟨u, ?_, ?_⟩
      · simp only [vec3Dot, u, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring_nf
        have hsq' : a0 ^ 2 + a1 ^ 2 = s ^ 2 := hs_sq.symm
        field_simp [hs_pos.ne']
        linarith
      · have hu_dec : u = (-a1 / s) • e0 + (a0 / s) • e1 := by
          ext k; fin_cases k <;> simp [u, e0, e1]
        apply Complex.ext
        · rw [hu_dec, map_add, map_smul, map_smul]
          simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
          change (-a1 / s) * a0 + (a0 / s) * a1 = 0; ring
        · exact hAim u
  obtain ⟨u, hu_norm, hAu_mm⟩ := hu_ex
  have hBu_norm : F.B u m m * star (F.B u m m) = 1 := by
    have h := congrFun (congrFun (F.hSq00 u) m) m
    rw [hu_norm] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_true, Complex.ofReal_one, smul_eq_mul, mul_one] at h
    have hAA : ∑ k : M, F.A u m k * F.A u k m = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : k = m
      · subst hkm; simp [hAu_mm]
      · rw [(hA_diag u k hkm).1, zero_mul]
    have hBB : ∑ k : M, F.B u m k * star (F.B u m k) = F.B u m m * star (F.B u m m) := by
      rw [Finset.sum_eq_single m]
      · intro k _ hkm; rw [(hB_diag u k hkm).1, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ m)).elim
    rw [hAA, hBB, zero_add] at h; exact h
  let Uu : CMatrix (Qubit × M) (Qubit × M) := gᴴ * (pauliVec u ⊗ₖ (1 : CMatrix M M)) * g
  have hUu_herm : Uu.IsHermitian := by
    dsimp only [Uu]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (pauliVec_herm u).eq, Matrix.mul_assoc]
  have hUu_col0m : ∀ q : Qubit, ∀ k : M,
      Uu (q, k) (0, m) = if q = 1 ∧ k = m then star (F.B u m m) else 0 := by
    intro q k
    have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hq with rfl | rfl
    · simp only [zero_ne_one, false_and, ite_false]
      dsimp only [Uu]
      rw [← hFA u k m]
      by_cases hkm : k = m
      · subst hkm; exact hAu_mm
      · exact (hA_diag u k hkm).2
    · have hCT : Uu (1, k) (0, m) = star (Uu (0, m) (1, k)) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hUu_herm.eq (1, k)) (0, m)).symm
      rw [hCT]
      dsimp only [Uu]
      rw [← hFB u m k]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, (hB_diag u k hkm).1]
  have hUu_row0m : ∀ q : Qubit, ∀ k : M,
      Uu (0, m) (q, k) = if q = 1 ∧ k = m then F.B u m m else 0 := by
    intro q k
    have hCT : Uu (0, m) (q, k) = star (Uu (q, k) (0, m)) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hUu_herm.eq (0, m)) (q, k)).symm
    rw [hCT, hUu_col0m q k]
    by_cases h : q = 1 ∧ k = m <;> simp [h]
  have hFlip : Uu * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ)) * Uu =
      Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ) := by
    ext ⟨q1, k1⟩ ⟨q2, k2⟩
    have hMid : ∀ r c : Qubit × M,
        (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ)) r c =
        if r = (0, m) ∧ c = (0, m) then 1 else 0 := by
      rintro ⟨rq, rm⟩ ⟨cq, cm⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq]
      by_cases h : (rq = 0 ∧ rm = m) ∧ (cq = 0 ∧ cm = m)
      · rw [if_pos h, if_pos ⟨h.1.1.symm, h.2.1.symm⟩, if_pos ⟨h.1.2.symm, h.2.2.symm⟩, mul_one]
      · rw [if_neg h]
        by_cases h1 : 0 = rq ∧ 0 = cq
        · by_cases h2 : m = rm ∧ m = cm
          · exact (h ⟨⟨h1.1.symm, h2.1.symm⟩, ⟨h1.2.symm, h2.2.symm⟩⟩).elim
          · simp [h1, h2]
        · simp [h1]
    have hInner : ∀ x : Qubit × M,
        (Uu * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ))) (q1, k1) x =
        if x = (0, m) then Uu (q1, k1) (0, m) else 0 := by
      intro x
      rw [Matrix.mul_apply, Finset.sum_eq_single (0, m)]
      · rw [hMid]; by_cases hx : x = (0, m) <;> simp [hx]
      · intro y _ hy; rw [hMid]; simp [hy]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [Matrix.mul_apply]
    simp_rw [hInner]
    rw [Finset.sum_eq_single (0, m)]
    · simp only [ite_true, hUu_col0m, hUu_row0m, Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases h1 : q1 = 1 ∧ k1 = m <;> by_cases h2 : q2 = 1 ∧ k2 = m
      · rw [if_pos h1, if_pos h2, h1.1, h1.2, h2.1, h2.2]
        simp only [ite_true, and_self, mul_one]; rw [mul_comm, hBu_norm]
      · rw [if_pos h1, if_neg h2, mul_zero]
        by_cases hq2 : q2 = 1
        · have hk2 : k2 ≠ m := fun h => h2 ⟨hq2, h⟩; simp [Ne.symm hk2]
        · simp [Ne.symm hq2]
      · rw [if_neg h1, if_pos h2, zero_mul]
        by_cases hq1 : q1 = 1
        · have hk1 : k1 ≠ m := fun h => h1 ⟨hq1, h⟩; simp [Ne.symm hk1]
        · simp [Ne.symm hq1]
      · rw [if_neg h1, if_neg h2, mul_zero]
        by_cases hq1 : q1 = 1
        · have hk1 : k1 ≠ m := fun h => h1 ⟨hq1, h⟩; simp [Ne.symm hk1]
        · simp [Ne.symm hq1]
    · intro x _ hx; simp [hx]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  let W0 := g * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ
  let W1 := g * (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ
  have hConjW : (pauliVec u ⊗ₖ (1 : CMatrix M M)) * W0 * (pauliVec u ⊗ₖ (1 : CMatrix M M)) = W1 := by
    let P := pauliVec u ⊗ₖ (1 : CMatrix M M)
    let E0m := Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ)
    have h1 : g * (Uu * E0m * Uu) * gᴴ = W1 := congrArg (fun X => g * X * gᴴ) hFlip
    rw [← h1]
    change P * (g * E0m * gᴴ) * P = g * (gᴴ * P * g * E0m * (gᴴ * P * g)) * gᴴ
    calc P * (g * E0m * gᴴ) * P
        = (g * gᴴ) * (P * (g * E0m * gᴴ) * P) * (g * gᴴ) := by rw [hgr, Matrix.one_mul, Matrix.mul_one]
      _ = g * (gᴴ * P * g * E0m * (gᴴ * P * g)) * gᴴ := by simp only [Matrix.mul_assoc]
  have hPu_sq : pauliVec u * pauliVec u = 1 := by
    rw [pauliVec_mul, hu_norm]
    have hCross : vec3Cross u u = 0 := by ext k; fin_cases k <;> simp [vec3Cross] <;> ring
    rw [hCross]
    have hZ : pauliVec 0 = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec]
    rw [hZ, smul_zero, add_zero, Complex.ofReal_one, one_smul]
  have hTrEq : W1 (0, m1) (0, m2) + W1 (1, m1) (1, m2) = W0 (0, m1) (0, m2) + W0 (1, m1) (1, m2) := by
    have hEntryW : ∀ q : Qubit,
        W1 (q, m1) (q, m2) = ∑ b : Qubit, ∑ a : Qubit, pauliVec u q a * W0 (a, m1) (b, m2) * pauliVec u b q := by
      intro q
      rw [← hConjW, Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single m2]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]
        rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single m1]
        · simp
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ m1)).elim
      · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
      · intro h0; exact (h0 (Finset.mem_univ m2)).elim
    have hSum1 : W1 (0, m1) (0, m2) + W1 (1, m1) (1, m2) =
        ∑ q : Qubit, ∑ b : Qubit, ∑ a : Qubit, pauliVec u q a * W0 (a, m1) (b, m2) * pauliVec u b q := by
      rw [Fin.sum_univ_two, ← hEntryW 0, ← hEntryW 1]
    rw [hSum1]
    have hSwap : (∑ q : Qubit, ∑ b : Qubit, ∑ a : Qubit, pauliVec u q a * W0 (a, m1) (b, m2) * pauliVec u b q) =
        ∑ b : Qubit, ∑ a : Qubit, (pauliVec u * pauliVec u) b a * W0 (a, m1) (b, m2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hSwap, hPu_sq]
    simp [Fin.sum_univ_two, Matrix.one_apply]
  have hZ_split : pauliZ ⊗ₖ Matrix.single m m (1 : ℂ) =
      Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ) -
      Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Matrix.single m m (1 : ℂ) := by
    ext ⟨q1, k1⟩ ⟨q2, k2⟩
    have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
    have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
    rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
      (simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.single_apply]; try (split_ifs <;> simp))
  have hW_sub : g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ = W0 - W1 := by
    rw [hZ_split, Matrix.mul_sub, Matrix.sub_mul]
  rw [hW_sub]
  simp only [Matrix.sub_apply]
  linear_combination -hTrEq

/-- **Class-D Exact `Z_A`-Axis Lock (via `anticomm_cubed_inLC_zero` on `gᴴ`):**
For ANY equatorial `ctx : QuantumContext B` (`lamA = -1`) and ANY Global Class-D local `A`-gate `g`
(`∀ v, F.cK v = 0 ∧ F.b v = 0`, with `F := (r3BlockFamily_of_ctx_localA ... g hg).1`),
letting `Splus := {i | ∃ v, F.DK v i ≠ 0}` and `Finv := (r3BlockFamily_of_ctx_localA ... gᴴ hg_inv).1`:
1. `∀ i ∈ Splus, F.DK ![0, 0, 1] i ^ 2 = 4 ∧ F.DK ![1, 0, 0] i = 0 ∧ F.DK ![0, 1, 0] i = 0`,
2. `∀ i ∈ Splus, ∀ j, F.A ![0, 0, 1] i j = F.E ![0, 0, 1] i j ∧ (i ≠ j → F.A ![0, 0, 1] i j = 0)`,
3. `Q := ((1 / 2 : ℝ) : ℂ) • (Finv.E ![0, 0, 1] + Finv.A ![0, 0, 1])` satisfies `Q * Q * Q = Q`
   and `Q = Matrix.diagonal (fun i => ((Finv.DK ![0, 0, 1] i / 2 : ℝ) : ℂ)) + ((Finv.cK ![0, 0, 1] / 2 : ℝ) : ℂ) • H`! -/
theorem r3_classD_Z_axis_lock {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hcK0 : ∀ v, (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK v = 0)
    (hb0 : ∀ v, (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.b v = 0) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    let hg_inv : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    let Finv := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv).1
    let Splus : Set (Qubit × B) := {i | ∃ v, F.DK v i ≠ 0}
    let Q : CMatrix (Qubit × B) (Qubit × B) := ((1 / 2 : ℝ) : ℂ) • (Finv.E ![0, 0, 1] + Finv.A ![0, 0, 1])
    (∀ i ∈ Splus, F.DK ![0, 0, 1] i ^ 2 = 4 ∧ F.DK ![1, 0, 0] i = 0 ∧ F.DK ![0, 1, 0] i = 0) ∧
    (∀ i ∈ Splus, ∀ j, F.A ![0, 0, 1] i j = F.E ![0, 0, 1] i j ∧ (i ≠ j → F.A ![0, 0, 1] i j = 0)) ∧
    Q * Q * Q = Q ∧
    Q = Matrix.diagonal (fun i => ((Finv.DK ![0, 0, 1] i / 2 : ℝ) : ℂ)) +
      ((Finv.cK ![0, 0, 1] / 2 : ℝ) : ℂ) • H := by
  let M := Qubit × B
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  have hg_inv : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  let FinvPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv
  let Finv := FinvPkg.1
  let Splus : Set M := {i | ∃ v, F.DK v i ≠ 0}
  let Q : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (Finv.E ![0, 0, 1] + Finv.A ![0, 0, 1])
  change (∀ i ∈ Splus, F.DK ![0, 0, 1] i ^ 2 = 4 ∧ F.DK ![1, 0, 0] i = 0 ∧ F.DK ![0, 1, 0] i = 0) ∧
    (∀ i ∈ Splus, ∀ j, F.A ![0, 0, 1] i j = F.E ![0, 0, 1] i j ∧ (i ≠ j → F.A ![0, 0, 1] i j = 0)) ∧
    Q * Q * Q = Q ∧
    Q = Matrix.diagonal (fun i => ((Finv.DK ![0, 0, 1] i / 2 : ℝ) : ℂ)) +
      ((Finv.cK ![0, 0, 1] / 2 : ℝ) : ℂ) • H
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hStr := r3_classD_Splus_Sminus_structure_full F hcK0 hb0
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let e1 : Fin 3 → ℝ := ![0, 1, 0]
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  have hP0_pauli : pauliVec e0 = pauliX := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, e0, pauliX, pauliY, pauliZ]
  have hP1_pauli : pauliVec e1 = pauliY := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, e1, pauliX, pauliY, pauliZ]
  have hP2_pauli : pauliVec e2 = pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, e2, pauliX, pauliY, pauliZ]
  let Pplus : CMatrix M M := Matrix.diagonal (fun i => if i ∈ Splus then (1 : ℂ) else 0)
  let R0 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  let R1 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  let P0 : CMatrix M M := fun m1 m2 => R0 (0, m1) (0, m2)
  let P1 : CMatrix M M := fun m1 m2 => R1 (0, m1) (0, m2)
  obtain ⟨hR0_eq, hR1_eq, hP0_sq, hP1_sq, hP01, hP10⟩ :=
    classD_Splus_proj_tensor F hcK0 hb0 g hgl hgr Fpkg.2.1 Fpkg.2.2.1 Fpkg.2.2.2
  change R0 = (1 : CMatrix Qubit Qubit) ⊗ₖ P0 at hR0_eq
  change R1 = (1 : CMatrix Qubit Qubit) ⊗ₖ P1 at hR1_eq
  change P0 * P0 = P0 at hP0_sq
  change P1 * P1 = P1 at hP1_sq
  change P0 * P1 = 0 at hP01
  change P1 * P0 = 0 at hP10
  have hcK0' : ∀ v, F.cK v = 0 := hcK0
  have hb0' : ∀ v, F.b v = 0 := hb0
  -- Deduce `Q = P0 - P1`, `Q^3 = Q`, and `Q ∈ L_ℝ(H)`!
  have hQ_eq_diff : Q = P0 - P1 := by
    have hTrZ : Finv.E e2 + Finv.A e2 = (2 : ℂ) • (P0 - P1) := by
      have hOne : (1 : CMatrix M M) = Pplus + ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus), Matrix.single m m (1 : ℂ) := by
        ext r c
        simp only [Matrix.add_apply, Pplus, Matrix.diagonal_apply, Matrix.one_apply, Matrix.sum_apply,
          Matrix.single_apply]
        by_cases hrc : r = c
        · subst hrc; simp only [ite_true]
          by_cases hr : r ∈ Splus
          · rw [if_pos hr]
            have h0 : ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus), (if m = r ∧ m = r then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun m hm => by
                have hmr : m ≠ r := fun h => (Finset.mem_filter.mp hm).2 (h.symm ▸ hr)
                simp [hmr]
            rw [h0, add_zero]
          · rw [if_neg hr, zero_add]
            rw [Finset.sum_eq_single r]
            · simp
            · intro m _ hmr; simp [hmr]
            · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)).elim
        · simp only [hrc, ite_false, zero_add]
          symm; exact Finset.sum_eq_zero fun m _ => by
            have : ¬(m = r ∧ m = c) := fun ⟨h1, h2⟩ => hrc (h1.symm.trans h2)
            simp [this]
      have hZ_kron : pauliZ ⊗ₖ (1 : CMatrix M M) =
          (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus) -
          (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) +
          ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus), pauliZ ⊗ₖ Matrix.single m m (1 : ℂ) := by
        have hZp : pauliZ ⊗ₖ Pplus =
            Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus -
            Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus := by
          ext ⟨q1, k1⟩ ⟨q2, k2⟩
          have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
          have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
          rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
            simp [pauliZ, Matrix.kroneckerMap_apply]
        have hAddK : pauliZ ⊗ₖ (Pplus + ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus), Matrix.single m m (1 : ℂ)) =
            pauliZ ⊗ₖ Pplus + ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus), pauliZ ⊗ₖ Matrix.single m m (1 : ℂ) := by
          ext ⟨q1, k1⟩ ⟨q2, k2⟩
          simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum, mul_add]
        rw [hOne, hAddK, hZp]
      have hConjZ : g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ =
          R0 - R1 + ∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus),
            g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ := by
        rw [hZ_kron, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_sum, Matrix.sum_mul]
      ext m1 m2
      have hE2 : Finv.E e2 m1 m2 = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) (1, m1) (1, m2) := by
        simpa [Finv, Matrix.conjTranspose_conjTranspose, hP2_pauli] using FinvPkg.2.2.2 e2 m1 m2
      have hA2 : Finv.A e2 m1 m2 = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (0, m2) := by
        simpa [Finv, Matrix.conjTranspose_conjTranspose, hP2_pauli] using FinvPkg.2.1 e2 m1 m2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [hE2, hA2, hConjZ]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
      have hSum0 : (∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus),
            (g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ) (1, m1) (1, m2)) +
          (∑ m ∈ Finset.univ.filter (fun i : M => i ∉ Splus),
            (g * (pauliZ ⊗ₖ Matrix.single m m (1 : ℂ)) * gᴴ) (0, m1) (0, m2)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m hm => ?_
        have h := classD_Sminus_trA_pauliZ_zero F hcK0 hb0 g hgr Fpkg.2.1 Fpkg.2.2.1 m
          (Finset.mem_filter.mp hm).2 m1 m2
        linear_combination h
      have hR0_11 : R0 (1, m1) (1, m2) = P0 m1 m2 := by rw [hR0_eq]; simp [Matrix.kroneckerMap_apply]
      have hR0_00 : R0 (0, m1) (0, m2) = P0 m1 m2 := rfl
      have hR1_11 : R1 (1, m1) (1, m2) = P1 m1 m2 := by rw [hR1_eq]; simp [Matrix.kroneckerMap_apply]
      have hR1_00 : R1 (0, m1) (0, m2) = P1 m1 m2 := rfl
      rw [hR0_11, hR0_00, hR1_11, hR1_00]
      linear_combination hSum0
    dsimp only [Q]; rw [hTrZ, smul_smul]
    have hhalf : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
    rw [hhalf, one_smul]
  have hQ_cubed : Q * Q * Q = Q := by
    rw [hQ_eq_diff]
    have hQ2 : (P0 - P1) * (P0 - P1) = P0 + P1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP0_sq, hP1_sq, hP01, hP10]
      ext i j; simp [sub_neg_eq_add]
    rw [hQ2, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hP0_sq, hP1_sq, hP01, hP10]
    ext i j; simp [sub_eq_add_neg]
  have hQ_inL : Q = Matrix.diagonal (fun i => ((Finv.DK e2 i / 2 : ℝ) : ℂ)) +
      ((Finv.cK e2 / 2 : ℝ) : ℂ) • H := by
    dsimp only [Q]
    have hK := Finv.hK e2
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
    rw [hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; push_cast; ring
    · simp only [hij, ite_false]; push_cast; ring
  -- Apply `anticomm_cubed_inLC_zero` to `(Q, Xmat)` and `(-Q, X'mat)`!
  let Xmat : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (Finv.B e0 + Complex.I • Finv.B e1)
  let X'mat : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (Finv.B e0 - Complex.I • Finv.B e1)
  have hE01_pauli : ((1 / 2 : ℝ) : ℂ) • (pauliX + Complex.I • pauliY) = Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) := by
    ext a b
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (simp [pauliX, pauliY]; try norm_num)
  have hE10_pauli : ((1 / 2 : ℝ) : ℂ) • (pauliX - Complex.I • pauliY) = Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) := by
    ext a b
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (simp [pauliX, pauliY]; try norm_num)
  have hX_entry : ∀ m1 m2 : M,
      Xmat m1 m2 = (g * (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
    intro m1 m2
    have hK1 : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M) =
        ((1 / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ (1 : CMatrix M M) + Complex.I • (pauliY ⊗ₖ (1 : CMatrix M M))) := by
      rw [← hE01_pauli]
      ext ⟨q1, k1⟩ ⟨q2, k2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have h1 : g * (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ =
        ((1 / 2 : ℝ) : ℂ) • (g * (pauliX ⊗ₖ (1 : CMatrix M M)) * gᴴ +
          Complex.I • (g * (pauliY ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by
      rw [hK1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]
    have hB0 : Finv.B e0 m1 m2 = (g * (pauliX ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
      simpa [Finv, Matrix.conjTranspose_conjTranspose, hP0_pauli] using FinvPkg.2.2.1 e0 m1 m2
    have hB1 : Finv.B e1 m1 m2 = (g * (pauliY ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
      simpa [Finv, Matrix.conjTranspose_conjTranspose, hP1_pauli] using FinvPkg.2.2.1 e1 m1 m2
    simp only [Xmat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [hB0, hB1]
  have hX'_entry : ∀ m1 m2 : M,
      X'mat m1 m2 = (g * (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
    intro m1 m2
    have hK1 : Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M) =
        ((1 / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ (1 : CMatrix M M) - Complex.I • (pauliY ⊗ₖ (1 : CMatrix M M))) := by
      rw [← hE10_pauli]
      ext ⟨q1, k1⟩ ⟨q2, k2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have h1 : g * (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ =
        ((1 / 2 : ℝ) : ℂ) • (g * (pauliX ⊗ₖ (1 : CMatrix M M)) * gᴴ -
          Complex.I • (g * (pauliY ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by
      rw [hK1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]
    have hB0 : Finv.B e0 m1 m2 = (g * (pauliX ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
      simpa [Finv, Matrix.conjTranspose_conjTranspose, hP0_pauli] using FinvPkg.2.2.1 e0 m1 m2
    have hB1 : Finv.B e1 m1 m2 = (g * (pauliY ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, m1) (1, m2) := by
      simpa [Finv, Matrix.conjTranspose_conjTranspose, hP1_pauli] using FinvPkg.2.2.1 e1 m1 m2
    simp only [X'mat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hB0, hB1]
  have hBlk01_left : ∀ (P : CMatrix M M) (Z : CMatrix (Qubit × M) (Qubit × M)) (m1 m2 : M),
      (((1 : CMatrix Qubit Qubit) ⊗ₖ P) * Z) (0, m1) (1, m2) =
      (P * Matrix.of (fun r c => Z (0, r) (1, c))) m1 m2 := by
    intro P Z m1 m2
    rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two, Matrix.mul_apply]
    have h1 : ∑ x : M, ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (0, m1) (1, x) * Z (1, x) (1, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h1, add_zero]
    refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]
  have hBlk01_right : ∀ (P : CMatrix M M) (Z : CMatrix (Qubit × M) (Qubit × M)) (m1 m2 : M),
      (Z * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) (0, m1) (1, m2) =
      (Matrix.of (fun r c => Z (0, r) (1, c)) * P) m1 m2 := by
    intro P Z m1 m2
    rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two, Matrix.mul_apply]
    have h0 : ∑ x : M, Z (0, m1) (0, x) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (0, x) (1, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]
  let Z01 := g * (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ
  let Z01plus := g * (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  let Z10 := g * (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * gᴴ
  let Z10plus := g * (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  have hX_eqZ : Xmat = Matrix.of (fun r c => Z01 (0, r) (1, c)) := by ext r c; exact hX_entry r c
  have hX'_eqZ : X'mat = Matrix.of (fun r c => Z10 (0, r) (1, c)) := by ext r c; exact hX'_entry r c
  have hR0_Z01 : R0 * Z01 = Z01plus := by
    simp only [R0, Z01, Z01plus, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hS : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 0 1 1 = Matrix.single 0 1 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS]
  have hR1_Z01 : R1 * Z01 = 0 := by
    simp only [R1, Z01, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 1 1 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul]
    have hS : Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 0 1 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  have hZ01_R0 : Z01 * R0 = 0 := by
    simp only [R0, Z01, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 1 1 ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul]
    have hS : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 0 0 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  have hZ01_R1 : Z01 * R1 = Z01plus := by
    simp only [R1, Z01, Z01plus, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 1 1 ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hS : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = Matrix.single 0 1 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS]
  have hP0_X : P0 * Xmat = (fun r c => Z01plus (0, r) (1, c) : CMatrix M M) := by
    ext r c; rw [hX_eqZ, ← hBlk01_left P0 Z01 r c, ← hR0_eq, hR0_Z01]
  have hP1_X : P1 * Xmat = 0 := by
    ext r c; rw [hX_eqZ, ← hBlk01_left P1 Z01 r c, ← hR1_eq, hR1_Z01]; simp
  have hX_P0 : Xmat * P0 = 0 := by
    ext r c; rw [hX_eqZ, ← hBlk01_right P0 Z01 r c, ← hR0_eq, hZ01_R0]; simp
  have hX_P1 : Xmat * P1 = (fun r c => Z01plus (0, r) (1, c) : CMatrix M M) := by
    ext r c; rw [hX_eqZ, ← hBlk01_right P1 Z01 r c, ← hR1_eq, hZ01_R1]
  have hQX_eq : Q * Xmat = (fun r c => Z01plus (0, r) (1, c) : CMatrix M M) := by
    rw [hQ_eq_diff, Matrix.sub_mul, hP0_X, hP1_X, sub_zero]
  have hXQ_eq : Xmat * Q = -(fun r c => Z01plus (0, r) (1, c) : CMatrix M M) := by
    rw [hQ_eq_diff, Matrix.mul_sub, hX_P0, hX_P1, zero_sub]
  have hQX_anti : Q * Xmat + Xmat * Q = 0 := by rw [hQX_eq, hXQ_eq, add_neg_cancel]
  have hQQX : Q * (Q * Xmat) = Q * Xmat := by
    rw [hQX_eq, ← hP0_X, hQ_eq_diff, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hP0_sq, hP10, Matrix.zero_mul, sub_zero, hP0_X]
  have hX_inL : Xmat = Matrix.diagonal (fun i => ((1 / 2 : ℝ) : ℂ) * (Finv.DB e0 i + Complex.I * Finv.DB e1 i)) +
      (((1 / 2 : ℝ) : ℂ) * (Finv.b e0 + Complex.I * Finv.b e1)) • H := by
    dsimp only [Xmat]; rw [Finv.hB e0, Finv.hB e1]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · simp only [hij, ite_false]; ring
  have hQX_zero : Q * Xmat = 0 :=
    anticomm_cubed_inLC_zero H hH hDiag
      (fun i => Finv.DK e2 i / 2) (Finv.cK e2 / 2)
      (fun i => ((1 / 2 : ℝ) : ℂ) * (Finv.DB e0 i + Complex.I * Finv.DB e1 i))
      (((1 / 2 : ℝ) : ℂ) * (Finv.b e0 + Complex.I * Finv.b e1))
      Q Xmat hQ_inL hX_inL hQ_cubed hQX_anti hQQX
  have hZ01plus_01 : ∀ r c : M, Z01plus (0, r) (1, c) = 0 := by
    intro r c; have h := congrFun (congrFun (hQX_eq.symm.trans hQX_zero) r) c; simpa using h
  -- Exact mirror for `(-Q, X'mat)` → `Z10plus (0, r) (1, c) = 0` → `Z01plus (1, r) (0, c) = 0`!
  have hR0_Z10 : R0 * Z10 = 0 := by
    simp only [R0, Z10, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul]
    have hS : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 1 0 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  have hR1_Z10 : R1 * Z10 = Z10plus := by
    simp only [R1, Z10, Z10plus, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 1 1 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hS : Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 1 0 1 = Matrix.single 1 0 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS]
  have hZ10_R0 : Z10 * R0 = Z10plus := by
    simp only [R0, Z10, Z10plus, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 1 0 1 ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hS : Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 0 0 1 = Matrix.single 1 0 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS]
  have hZ10_R1 : Z10 * R1 = 0 := by
    simp only [R1, Z10, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 1 0 1 ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul]
    have hS : Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hS, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  have hP0_X' : P0 * X'mat = 0 := by
    ext r c; rw [hX'_eqZ, ← hBlk01_left P0 Z10 r c, ← hR0_eq, hR0_Z10]; simp
  have hP1_X' : P1 * X'mat = (fun r c => Z10plus (0, r) (1, c) : CMatrix M M) := by
    ext r c; rw [hX'_eqZ, ← hBlk01_left P1 Z10 r c, ← hR1_eq, hR1_Z10]
  have hX'_P0 : X'mat * P0 = (fun r c => Z10plus (0, r) (1, c) : CMatrix M M) := by
    ext r c; rw [hX'_eqZ, ← hBlk01_right P0 Z10 r c, ← hR0_eq, hZ10_R0]
  have hX'_P1 : X'mat * P1 = 0 := by
    ext r c; rw [hX'_eqZ, ← hBlk01_right P1 Z10 r c, ← hR1_eq, hZ10_R1]; simp
  have hmQ_X' : (-Q) * X'mat = (fun r c => Z10plus (0, r) (1, c) : CMatrix M M) := by
    rw [hQ_eq_diff, Matrix.neg_mul, Matrix.sub_mul, hP0_X', hP1_X', zero_sub, neg_neg]
  have hX'_mQ : X'mat * (-Q) = -(fun r c => Z10plus (0, r) (1, c) : CMatrix M M) := by
    rw [hQ_eq_diff, Matrix.mul_neg, Matrix.mul_sub, hX'_P0, hX'_P1, sub_zero]
  have hmQ_inL : -Q = Matrix.diagonal (fun i => ((-(Finv.DK e2 i / 2) : ℝ) : ℂ)) +
      ((-(Finv.cK e2 / 2) : ℝ) : ℂ) • H := by
    rw [hQ_inL]; ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; push_cast; ring
    · simp only [hij, ite_false]; push_cast; ring
  have hX'_inL : X'mat = Matrix.diagonal (fun i => ((1 / 2 : ℝ) : ℂ) * (Finv.DB e0 i - Complex.I * Finv.DB e1 i)) +
      (((1 / 2 : ℝ) : ℂ) * (Finv.b e0 - Complex.I * Finv.b e1)) • H := by
    dsimp only [X'mat]; rw [Finv.hB e0, Finv.hB e1]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · simp only [hij, ite_false]; ring
  have hmQ_cubed : (-Q) * (-Q) * (-Q) = -Q := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hQ_cubed]
  have hmQ_anti : (-Q) * X'mat + X'mat * (-Q) = 0 := by rw [hmQ_X', hX'_mQ, add_neg_cancel]
  have hmQQX' : (-Q) * ((-Q) * X'mat) = (-Q) * X'mat := by
    rw [hmQ_X', ← hP1_X', hQ_eq_diff, Matrix.neg_mul, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hP01, Matrix.zero_mul, hP1_sq, zero_sub, neg_neg, hP1_X']
  have hmQ_X'_zero : (-Q) * X'mat = 0 :=
    anticomm_cubed_inLC_zero H hH hDiag
      (fun i => -(Finv.DK e2 i / 2)) (-(Finv.cK e2 / 2))
      (fun i => ((1 / 2 : ℝ) : ℂ) * (Finv.DB e0 i - Complex.I * Finv.DB e1 i))
      (((1 / 2 : ℝ) : ℂ) * (Finv.b e0 - Complex.I * Finv.b e1))
      (-Q) X'mat hmQ_inL hX'_inL hmQ_cubed hmQ_anti hmQQX'
  have hZ10plus_01 : ∀ r c : M, Z10plus (0, r) (1, c) = 0 := by
    intro r c; have h := congrFun (congrFun (hmQ_X'.symm.trans hmQ_X'_zero) r) c; simpa using h
  have hZ01plus_10 : ∀ r c : M, Z01plus (1, r) (0, c) = 0 := by
    intro r c
    have hAdj : Z01plusᴴ = Z10plus := by
      simp only [Z01plus, Z10plus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
      have hPph : Pplusᴴ = Pplus := by
        ext i j; simp only [Pplus, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : j = i
        · subst h; by_cases hs : j ∈ Splus <;> simp [hs]
        · simp [h, Ne.symm h]
      have hSh : (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ))ᴴ = Matrix.single 1 0 1 := by
        ext a b
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
      rw [hSh, hPph]
    have h := congrFun (congrFun hAdj (0, c)) (1, r)
    rw [Matrix.conjTranspose_apply, hZ10plus_01 c r] at h
    exact star_eq_zero.mp h
  -- Commutation with `pauliZ ⊗ₖ 1` → `F.A e2 = F.E e2` on `Splus` → `F.DK e2^2 = 4, DK e0 = DK e1 = 0`!
  have hCommZ01 : Z01plus * (pauliZ ⊗ₖ (1 : CMatrix M M)) = (pauliZ ⊗ₖ (1 : CMatrix M M)) * Z01plus := by
    ext ⟨q1, r⟩ ⟨q2, c⟩
    have hL : (Z01plus * (pauliZ ⊗ₖ (1 : CMatrix M M))) (q1, r) (q2, c) =
        (if q2 = 0 then 1 else -1) * Z01plus (q1, r) (q2, c) := by
      rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, Z01plus (q1, r) (0, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (0, x) (q2, c) =
          if q2 = 0 then Z01plus (q1, r) (0, c) else 0 := by
        rw [Finset.sum_eq_single c]
        · fin_cases q2 <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
        · intro h0; exact (h0 (Finset.mem_univ c)).elim
      have h1 : ∑ x : M, Z01plus (q1, r) (1, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (1, x) (q2, c) =
          if q2 = 1 then -Z01plus (q1, r) (1, c) else 0 := by
        rw [Finset.sum_eq_single c]
        · fin_cases q2 <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
        · intro h0; exact (h0 (Finset.mem_univ c)).elim
      rw [h0, h1]; fin_cases q2 <;> simp
    have hR : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Z01plus) (q1, r) (q2, c) =
        (if q1 = 0 then 1 else -1) * Z01plus (q1, r) (q2, c) := by
      rw [Matrix.mul_apply, sum_prod_outer (α := Qubit) (β := M), Fin.sum_univ_two]
      have h0 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (q1, r) (0, x) * Z01plus (0, x) (q2, c) =
          if q1 = 0 then Z01plus (0, r) (q2, c) else 0 := by
        rw [Finset.sum_eq_single r]
        · fin_cases q1 <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ r)).elim
      have h1 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (q1, r) (1, x) * Z01plus (1, x) (q2, c) =
          if q1 = 1 then -Z01plus (1, r) (q2, c) else 0 := by
        rw [Finset.sum_eq_single r]
        · fin_cases q1 <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ r)).elim
      rw [h0, h1]; fin_cases q1 <;> simp
    rw [hL, hR]
    have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
    have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
    rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
    · simp
    · simp [hZ01plus_01 r c]
    · simp [hZ01plus_10 r c]
    · simp
  have hCommE01 : (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) *
        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
        (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) := by
    let E01p := Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus
    let PZ := pauliZ ⊗ₖ (1 : CMatrix M M)
    have h1 : gᴴ * (g * E01p * gᴴ * PZ) * g = gᴴ * (PZ * (g * E01p * gᴴ)) * g :=
      congrArg (fun X => gᴴ * X * g) hCommZ01
    calc E01p * (gᴴ * PZ * g)
        = (gᴴ * g) * E01p * (gᴴ * PZ * g) := by rw [hgl, Matrix.one_mul]
      _ = gᴴ * (g * E01p * gᴴ * PZ) * g := by simp only [Matrix.mul_assoc]
      _ = gᴴ * (PZ * (g * E01p * gᴴ)) * g := h1
      _ = gᴴ * PZ * g * E01p * (gᴴ * g) := by simp only [Matrix.mul_assoc]
      _ = (gᴴ * PZ * g) * E01p := by rw [hgl, Matrix.mul_one]
  have hAE_eq : ∀ i ∈ Splus, ∀ j : M, F.A e2 i j = F.E e2 i j ∧ (i ≠ j → F.A e2 i j = 0) := by
    intro i hi j
    have hEq_AE : F.A e2 i j = F.E e2 i j := by
      by_cases hj : j ∈ Splus
      · have h := congrFun (congrFun hCommE01 (0, i)) (1, j)
        have hL : ((Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) *
            (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) (0, i) (1, j) = F.E e2 i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (1, i)]
          · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply,
              ite_true, hi]
            rw [← hP2_pauli, ← Fpkg.2.2.2 e2 i j]; simp [F]
          · rintro ⟨q, m⟩ _ hne
            simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
            by_cases hm : i = m
            · subst hm; have hq : q ≠ 1 := fun h => hne (by subst h; rfl)
              simp [Ne.symm hq]
            · simp [hm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        have hR : ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
            (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus)) (0, i) (1, j) = F.A e2 i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (0, j)]
          · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply,
              ite_true, hj]
            rw [← hP2_pauli, ← Fpkg.2.1 e2 i j]; simp [F]
          · rintro ⟨q, m⟩ _ hne
            simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
            by_cases hm : m = j
            · subst hm; have hq : q ≠ 0 := fun h => hne (by subst h; rfl)
              simp [Ne.symm hq]
            · simp [hm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hL, hR] at h; exact h.symm
      · have h := hStr.2.1 e2 i hi j hj
        rw [h.1, h.2]
    refine ⟨hEq_AE, ?_⟩
    intro hij
    have hK := congrFun (congrFun (F.eq_E_of_equatorial e2) i) j
    rw [hcK0' e2, Complex.ofReal_zero, zero_smul, add_zero] at hK
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, hij, ite_false, zero_sub] at hK
    rw [← hEq_AE] at hK
    linear_combination hK / 2
  have hDK_lock : ∀ i ∈ Splus, F.DK e2 i ^ 2 = 4 ∧ F.DK e0 i = 0 ∧ F.DK e1 i = 0 := by
    intro i hi
    have hA_ii : F.A e2 i i = ((F.DK e2 i / 2 : ℝ) : ℂ) := by
      have hK := congrFun (congrFun (F.eq_E_of_equatorial e2) i) i
      rw [hcK0' e2, Complex.ofReal_zero, zero_smul, add_zero] at hK
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, ite_true] at hK
      rw [← (hAE_eq i hi i).1] at hK
      push_cast; linear_combination hK / 2
    have hSq := congrFun (congrFun (F.hSq00 e2) i) i
    have hB0 : (F.B e2 * (F.B e2)ᴴ) i i = 0 := by
      rw [F.hB e2, hb0' e2, zero_smul, add_zero, Matrix.diagonal_mul, hStr.1 e2 i hi, zero_mul]
    have hAA : (F.A e2 * F.A e2) i i = F.A e2 i i * F.A e2 i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki; rw [(hAE_eq i hi k).2 (Ne.symm hki), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    have he2n : vec3Dot e2 e2 = 1 := by simp [vec3Dot, e2]
    rw [he2n, Matrix.add_apply, hAA, hB0, add_zero, hA_ii] at hSq
    simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, Complex.ofReal_one, smul_eq_mul, mul_one] at hSq
    have hDK2_sq : F.DK e2 i ^ 2 = 4 := by
      have hR := congrArg Complex.re hSq
      simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hR
      linarith [sq (F.DK e2 i)]
    have hSum4 : F.DK e0 i ^ 2 + F.DK e1 i ^ 2 + F.DK e2 i ^ 2 = 4 := hStr.2.2.1 i hi
    have h01 : F.DK e0 i ^ 2 + F.DK e1 i ^ 2 = 0 := by linarith
    have h0 : F.DK e0 i = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (F.DK e1 i)]) (sq_nonneg _))
    have h1 : F.DK e1 i = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (F.DK e0 i)]) (sq_nonneg _))
    exact ⟨hDK2_sq, h0, h1⟩
  exact ⟨hDK_lock, hAE_eq, hQ_cubed, hQ_inL⟩

end R3OneSiteClassificationAndUniversalTools

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
