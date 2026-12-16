import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4NonBalancedCloseStep2

/-!
# Whole-Cell Non-Balanced Closure for `B1_CASE4_C1_NONBALANCED_V2` (`Step3`)

**Wave:** `WAVE-20261204E-B1-CASE4-CELL1-HBOBSTEP-WHOLE-CELL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`original_target_obligation: V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_BALANCED_2CELL_V2` (`SixBirdsQGGR.Verdict.b1_case4_balanced_2cell_partition`)
**Frozen Endpoint SHA-256:** `01f9c62f1ad14bd54ebdfc71ce97abef8b104c9e18a2dbf579b4c0f2c25269b4`
**Frozen Consumer:**
`chunk_equator_stepA_clock_gram.lean:quantum_diagonal_b1_r3_terminal_not_gie_of_clock_gram` (historical archived consumer)

Strictly additive child module importing ONLY
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4NonBalancedCloseStep2` (ZERO edits to any
frozen or previously verified file), ZERO `sorry`, `-DwarningAsError=true`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`, discharging 100% of whole cell
`B1_CASE4_C1_NONBALANCED_V2` (`b1_case4_cell1_nonbalanced_close`) with ZERO unpaid callbacks and
wiring directly into `b1_case4_balanced_2cell_partition` (`b1_case4_1cell_remaining`), shrinking
the open cells of `B1_CASE4_BALANCED_2CELL_V2` from `2` to `1`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.Verdict

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.ConcreteSemantics SixBirdsQGGR.Mediation SixBirdsQGGR.Process
open SixBirdsQGGR.Verdict.ChunkEquatorClose
open SixBirdsQGGR.Verdict.ChunkEquatorClose.PTSymmetry
open SixBirdsQGGR.Verdict.ChunkEquatorClose.RotatedEquator
open SixBirdsQGGR.Mediation.FixedMediatorWords hiding Qubit

/-! ## Part 1: Core `2×2` Algebraic Rigidity Toolkit -/

private abbrev Bus (B : Type) := Qubit × B
private abbrev Circuit (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

section Case4Step3Algebra

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_cases_s3 (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma phase_ne_zero_s3 {z : ℂ} (hz : star z * z = 1) : z ≠ 0 := by
  intro h; rw [h, mul_zero] at hz; exact zero_ne_one hz

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma sub_one_ne_self_s3 (q : Qubit) : (1 - q : Qubit) ≠ q := by
  fin_cases q <;> decide

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma eq_sub_one_iff_ne_s3 (q r : Qubit) : r ≠ q ↔ r = 1 - q := by
  fin_cases q <;> fin_cases r <;> decide

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **`2×2` Cayley–Hamilton Positive-Square-Root Uniqueness:**
If `A = P * M * Pᴴ` and `B = Q * M * Qᴴ` with `P, Q` unitary and `Tr(M) ≠ 0`,
then `A * A = B * B` implies `A = B`!
Used to eliminate unknown partner unitaries `V0', V1'` via `M0 = M1 ⇒ M0 M0ᴴ = M1 M1ᴴ`. -/
private lemma cayley_hamilton_sq_eq_imp_eq
    (M P Q : CMatrix Qubit Qubit)
    (hP1 : Pᴴ * P = 1) (hP2 : P * Pᴴ = 1)
    (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1)
    (hTr : M 0 0 + M 1 1 ≠ 0)
    (hSq : (P * M * Pᴴ) * (P * M * Pᴴ) = (Q * M * Qᴴ) * (Q * M * Qᴴ)) :
    P * M * Pᴴ = Q * M * Qᴴ := by
  -- For any 2×2 matrix `M`, `M² = Tr(M) • M - det(M) • 1`.
  let t : ℂ := M 0 0 + M 1 1
  let d : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hCH : M * M = t • M - d • (1 : CMatrix Qubit Qubit) := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, t, d, ↓reduceIte, Fin.zero_ne_one, one_ne_zero];
       ring)
  have hConjSq (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
      (U * M * Uᴴ) * (U * M * Uᴴ) = t • (U * M * Uᴴ) - d • (1 : CMatrix Qubit Qubit) := by
    calc (U * M * Uᴴ) * (U * M * Uᴴ)
        = U * M * (Uᴴ * U) * M * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (M * M) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (t • M - d • (1 : CMatrix Qubit Qubit)) * Uᴴ := by rw [hCH]
      _ = t • (U * M * Uᴴ) - d • (U * Uᴴ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = t • (U * M * Uᴴ) - d • (1 : CMatrix Qubit Qubit) := by rw [hU2]
  rw [hConjSq P hP1 hP2, hConjSq Q hQ1 hQ2] at hSq
  have hSmul : t • (P * M * Pᴴ) = t • (Q * M * Qᴴ) := sub_left_inj.mp hSq
  ext i j
  have hEnt := congrFun (congrFun hSmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hEnt
  exact mul_left_cancel₀ hTr hEnt

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Unitary `2×2` conjugation of `|0⟩⟨1|`: if `U |0⟩⟨1| Uᴴ = V |0⟩⟨1| Vᴴ` then `∃ c, |c|=1 ∧ V = c • U`. -/
private lemma prop_of_unitary_conj_E01_eq
    (U V : CMatrix Qubit Qubit)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hV1 : Vᴴ * V = 1)
    (hEq : ∀ a1 a2 : Qubit, U a1 0 * star (U a2 1) = V a1 0 * star (V a2 1)) :
    ∃ c : ℂ, star c * c = 1 ∧ V = c • U := by
  let W : CMatrix Qubit Qubit := Uᴴ * V
  have hW1 : Wᴴ * W = 1 := by
    calc (Uᴴ * V)ᴴ * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.mul_one, hV1]
  have hW_eq (p q : Qubit) : (if p = 0 ∧ q = 1 then (1 : ℂ) else 0) = W p 0 * star (W q 1) := by
    have hL : ∑ a1 : Qubit, ∑ a2 : Qubit, star (U a1 p) * (U a1 0 * star (U a2 1)) * U a2 q =
        (if p = 0 ∧ q = 1 then (1 : ℂ) else 0) := by
      have h1 : (∑ a1 : Qubit, star (U a1 p) * U a1 0) = if p = 0 then 1 else 0 := by
        have h := congrFun (congrFun hU1 p) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      have h2 : (∑ a2 : Qubit, star (U a2 1) * U a2 q) = if 1 = q then 1 else 0 := by
        have h := congrFun (congrFun hU1 1) q
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      calc ∑ a1 : Qubit, ∑ a2 : Qubit, star (U a1 p) * (U a1 0 * star (U a2 1)) * U a2 q
          = (∑ a1 : Qubit, star (U a1 p) * U a1 0) * (∑ a2 : Qubit, star (U a2 1) * U a2 q) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a2 _ => by ring
        _ = (if p = 0 then (1 : ℂ) else 0) * (if 1 = q then 1 else 0) := by rw [h1, h2]
        _ = if p = 0 ∧ q = 1 then 1 else 0 := by rcases qubit_cases_s3 p with rfl | rfl <;> rcases qubit_cases_s3 q with rfl | rfl <;> simp
    have hR : ∑ a1 : Qubit, ∑ a2 : Qubit, star (U a1 p) * (V a1 0 * star (V a2 1)) * U a2 q =
        W p 0 * star (W q 1) := by
      have hWp : W p 0 = ∑ a1 : Qubit, star (U a1 p) * V a1 0 := by
        simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hWq : star (W q 1) = ∑ a2 : Qubit, star (V a2 1) * U a2 q := by
        simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun a2 _ => mul_comm _ _
      rw [hWp, hWq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => by ring
    rw [← hL, ← hR]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by rw [hEq a1 a2]
  have h01 : W 0 0 * star (W 1 1) = 1 := by simpa using (hW_eq 0 1).symm
  have h00_ne : W 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h01
  have h11_ne : W 1 1 ≠ 0 := star_ne_zero.mp (right_ne_zero_of_mul_eq_one h01)
  have h10 : W 1 0 = 0 := by
    have h := (hW_eq 1 1).symm
    simp only [one_ne_zero, false_and, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr h11_ne)
  have h01' : W 0 1 = 0 := by
    have h := (hW_eq 0 0).symm
    simp only [Fin.zero_ne_one, and_false, ↓reduceIte] at h
    exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h00_ne)
  have hNorm0 : star (W 0 0) * W 0 0 = 1 := by
    have h := congrFun (congrFun hW1 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] at h
    exact h
  have hEq01 : W 1 1 = W 0 0 := by
    have h1 := congrArg star h01
    simp only [star_mul', star_star, star_one] at h1
    calc W 1 1 = W 1 1 * (star (W 0 0) * W 0 0) := by rw [hNorm0, mul_one]
      _ = (star (W 0 0) * W 1 1) * W 0 0 := by ring
      _ = W 0 0 := by rw [h1, one_mul]
  refine ⟨W 0 0, hNorm0, ?_⟩
  have hW_scalar : W = W 0 0 • (1 : CMatrix Qubit Qubit) := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      simp [h10, h01', hEq01]
  have hUW : U * W = W 0 0 • U := by
    calc U * W = U * (W 0 0 • (1 : CMatrix Qubit Qubit)) := by conv_lhs => rw [hW_scalar]
      _ = W 0 0 • U := by rw [Matrix.mul_smul, Matrix.mul_one]
  calc V = (U * Uᴴ) * V := by rw [hU2, Matrix.one_mul]
    _ = U * W := by simp only [W, Matrix.mul_assoc]
    _ = W 0 0 • U := hUW

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- If `U` is unitary and `Uᴴ * |0⟩⟨1| * U = λ • |a0⟩⟨1 - a0|` with `λ ≠ 0`, then `IsZMonomial2x2 U`. -/
private lemma isZMonomial_of_conj_E01
    (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (a0 : Qubit) (lam : ℂ) (hlam : lam ≠ 0)
    (hEq : ∀ p q : Qubit, star (U 0 p) * U 1 q = if p = a0 ∧ q = 1 - a0 then lam else 0) :
    IsZMonomial2x2 U := by
  have h1a : (1 - a0 : Qubit) ≠ a0 := sub_one_ne_self_s3 a0
  have hNz := hEq a0 (1 - a0)
  simp only [and_self, ↓reduceIte] at hNz
  have h0a_ne : U 0 a0 ≠ 0 := star_ne_zero.mp (left_ne_zero_of_mul (hNz.symm ▸ hlam))
  have h1b_ne : U 1 (1 - a0) ≠ 0 := right_ne_zero_of_mul (hNz.symm ▸ hlam)
  have h0b : U 0 (1 - a0) = 0 := by
    have h := hEq (1 - a0) (1 - a0)
    rw [if_neg (by intro hc; exact h1a hc.1)] at h
    exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h1b_ne)
  have h1a0 : U 1 a0 = 0 := by
    have h := hEq a0 a0
    rw [if_neg (by intro hc; exact h1a hc.2.symm)] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr h0a_ne)
  have _ := hU1; have _ := hU2
  rcases qubit_cases_s3 a0 with rfl | rfl
  · left; exact ⟨by simpa using h0b, h1a0⟩
  · right; exact ⟨by simpa using h0b, h1a0⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Linear independence of `{R0, R01, R10}` from `hr3` + `hEqB`:**
Also yields `R01 ≠ 0`, `R10 ≠ 0`, and `L01 ≠ 0` purely from `hr3` + `hEqB`/`hEqA`! -/
private lemma sliceA_basis_linIndep
    (ω : CMatrix Path Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqB : EquatorB ω) :
    LinearIndependent ℂ
      (![(fun a1 a2 => ω (a1, 0) (a2, 0)),
         (fun a1 a2 => ω (a1, 0) (a2, 1)),
         (fun a1 a2 => ω (a1, 1) (a2, 0))] : Fin 3 → CMatrix Qubit Qubit) := by
  let R0 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 0)
  let R01 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 1)
  let R10 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 1) (a2, 0)
  let fam : Fin 3 → CMatrix Qubit Qubit := ![R0, R01, R10]
  have hSub : sliceSubspaceA ω ≤ Submodule.span ℂ (Set.range fam) := by
    rintro M ⟨O, rfl⟩
    change sliceA ω O ∈ _
    have hDecomp : sliceA ω O =
        (O 0 0 + O 1 1) • R0 + O 1 0 • R01 + O 0 1 • R10 := by
      ext a1 a2
      simp only [sliceA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        R0, R01, R10, hEqB a1 a2]
      ring
    rw [hDecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hGe : 3 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) := by
    have hMono := Submodule.finrank_mono hSub; omega
  have hLe : Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) ≤ 3 := by
    simpa using (finrank_span_le_card (Set.range fam)).trans (by simpa using (Fintype.card_range_le fam))
  have hEq3 : Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) = Fintype.card (Fin 3) := by
    simp only [Fintype.card_fin]; omega
  exact linearIndependent_iff_card_eq_finrank_span.mpr hEq3.symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma b1_case4_R01_ne_zero
    (ω : CMatrix Path Path) (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqB : EquatorB ω) :
    (fun a1 a2 : Qubit => ω (a1, 0) (a2, 1)) ≠ (0 : CMatrix Qubit Qubit) := by
  have hLI := sliceA_basis_linIndep ω hr3 hEqB
  exact hLI.ne_zero 1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma b1_case4_L01_ne_zero
    (ω : CMatrix Path Path) (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqA : EquatorA ω) :
    (fun b1 b2 : Qubit => ω (0, b1) (1, b2)) ≠ (0 : CMatrix Qubit Qubit) := by
  intro hZ
  -- If `ω(0, b1; 1, b2) = 0` for all `b1, b2`, then every `sliceA ω O` is lower-triangular
  -- (its `(0, 1)` entry vanishes!), so `sliceSubspaceA ω` has dimension ≤ 3 — wait, use `swapPathMatrix`!
  -- Actually `hEqA` + `hZ` implies `ω(0,b1;1,b2) = 0` AND by `hEqA` on `swapPathMatrix`,
  -- wait: `sliceSubspaceA (swapPathMatrix ω)` has `finrank = 3`, so `R01(swapPathMatrix ω) ≠ 0`,
  -- and `R01(swapPathMatrix ω) b1 b2 = (swapPathMatrix ω) (b1, 0) (b2, 1) = ω (0, b1) (1, b2)`!
  have hSw : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) = 3 := by
    -- Compute directly via `Matrix.rank_transpose`!
    let e : (Qubit × Qubit) ≃ Fin 4 :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by ext <;> simp <;> omega
        right_inv := fun ⟨k, hk⟩ => by ext; simp; omega }
    let R : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
      let p := e.symm i; let q := e.symm j; ω (p.1, q.1) (p.2, q.2)
    have hR (M : CMatrix Path Path) :
        Module.finrank ℂ (sliceSubspaceA M) =
          Matrix.rank (fun i j : Fin 4 =>
            let p := e.symm i; let q := e.symm j; M (p.1, q.1) (p.2, q.2)) := by
      let fA : CMatrix Qubit Qubit ≃ₗ[ℂ] (Fin 4 → ℂ) :=
        { toFun := fun X i => let p := e.symm i; X p.1 p.2
          invFun := fun v a1 a2 => v (e (a1, a2))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun X => by ext a1 a2; simp
          right_inv := fun v => by ext i; simp }
      let fB : CMatrix Qubit Qubit ≃ₗ[ℂ] (Fin 4 → ℂ) :=
        { toFun := fun O j => let q := e.symm j; O q.2 q.1
          invFun := fun v b1 b2 => v (e (b2, b1))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun O => by ext b1 b2; simp
          right_inv := fun v => by ext j; simp }
      let T : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
        let p := e.symm i; let q := e.symm j; M (p.1, q.1) (p.2, q.2)
      have hComm : ∀ O : CMatrix Qubit Qubit, fA (sliceA M O) = Matrix.mulVecLin T (fB O) := by
        intro O; ext i
        simp only [fA, fB, T, sliceA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by simp
      have hRange : LinearMap.range (Matrix.mulVecLin T) = Submodule.map fA.toLinearMap (sliceSubspaceA M) := by
        ext v; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨w, rfl⟩
          refine ⟨sliceA M (fB.symm w), ⟨fB.symm w, rfl⟩, ?_⟩
          rw [hComm]; simp
        · rintro ⟨_, ⟨O, rfl⟩, rfl⟩
          exact ⟨fB O, (hComm O).symm⟩
      rw [Matrix.rank, hRange, LinearEquiv.finrank_map_eq]
    have hTrans : (fun i j : Fin 4 =>
        let p := e.symm i; let q := e.symm j; swapPathMatrix ω (p.1, q.1) (p.2, q.2)) = Rᵀ := by
      ext i j; simp [R, swapPathMatrix]
    rw [hR (swapPathMatrix ω), hTrans, Matrix.rank_transpose, ← hR ω, hr3]
  have hNe := b1_case4_R01_ne_zero (swapPathMatrix ω) hSw (fun b1 b2 => hEqA b1 b2)
  apply hNe
  ext b1 b2
  simpa [swapPathMatrix] using congrFun (congrFun hZ b1) b2

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Clean version of the 6-Line `r = 3` Slice-Rank Non-Mixing Superselection Theorem:
`(U0 * R01 * U1ᴴ) 0 0 = (U0 * R01 * U1ᴴ) 1 1` + `U0 * R0 * U0ᴴ = U1 * R0 * U1ᴴ` + monomial ⇒ `U1 = c • U0`! -/
private lemma b1_case4_sliceA_nonmixing_prop
    (ω : CMatrix Path Path) (hHerm : ω.IsHermitian)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqA : EquatorA ω) (hEqB : EquatorB ω)
    (hL0_nb : ω (0, 0) (0, 1) ≠ 0)
    (U0 U1 : CMatrix Qubit Qubit)
    (hU0_1 : U0ᴴ * U0 = 1)
    (hU1_1 : U1ᴴ * U1 = 1)
    (hM0 : IsZMonomial2x2 U0) (hM1 : IsZMonomial2x2 U1)
    (hCommR : U0 * bobBlock00 ω * U0ᴴ = U1 * bobBlock00 ω * U1ᴴ)
    (hEqR01 : let R01 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 1);
      (U0 * R01 * U1ᴴ) 0 0 = (U0 * R01 * U1ᴴ) 1 1) :
    ∃ c : ℂ, star c * c = 1 ∧ U1 = c • U0 := by
  let R0 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 0)
  let R01 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 1)
  let R10 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 1) (a2, 0)
  -- Let `W := U1ᴴ * U0` (unitary, `IsZMonomial2x2`, commuting with `R0`!).
  have hUnitDiag (U : CMatrix Qubit Qubit) (h1 : Uᴴ * U = 1) (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) :
      star (U 0 0) * U 0 0 = 1 ∧ star (U 1 1) * U 1 1 = 1 := by
    constructor
    · have h := congrFun (congrFun h1 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
    · have h := congrFun (congrFun h1 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
  have hUnitAnti (U : CMatrix Qubit Qubit) (h1 : Uᴴ * U = 1) (h00 : U 0 0 = 0) (h11 : U 1 1 = 0) :
      star (U 1 0) * U 1 0 = 1 ∧ star (U 0 1) * U 0 1 = 1 := by
    constructor
    · have h := congrFun (congrFun h1 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h
    · have h := congrFun (congrFun h1 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h
  -- Helper: if all three of `R0, R01, R10` satisfy `M 1 0 = lam * M 0 1` (and `M 0 0 = M 1 1`),
  -- they lie in a 2D subspace, contradicting `hr3`!
  have hNoCommonRatio (lam : ℂ)
      (h0 : R0 1 0 = lam * R0 0 1)
      (h1 : R01 1 0 = lam * R01 0 1)
      (h2 : R10 1 0 = lam * R10 0 1) : False := by
    have hLI := sliceA_basis_linIndep ω hr3 hEqB
    let E1 : CMatrix Qubit Qubit := !![1, 0; 0, 1]
    let E2 : CMatrix Qubit Qubit := !![0, 1; lam, 0]
    let S2 : Submodule ℂ (CMatrix Qubit Qubit) := Submodule.span ℂ {E1, E2}
    have hMem (M : CMatrix Qubit Qubit) (hD : M 0 0 = M 1 1) (hOff : M 1 0 = lam * M 0 1) :
        M ∈ S2 := by
      have hDec : M = M 0 0 • E1 + M 0 1 • E2 := by
        ext a1 a2
        rcases qubit_cases_s3 a1 with rfl | rfl <;> rcases qubit_cases_s3 a2 with rfl | rfl <;>
          simp [E1, E2, hD, hOff, mul_comm]
      rw [hDec]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hSub : Submodule.span ℂ (Set.range (![R0, R01, R10] : Fin 3 → CMatrix Qubit Qubit)) ≤ S2 := by
      rw [Submodule.span_le]
      rintro M ⟨i, rfl⟩
      fin_cases i
      · exact hMem R0 (hEqA 0 0) h0
      · exact hMem R01 (hEqA 0 1) h1
      · exact hMem R10 (hEqA 1 0) h2
    have hFin3 : Module.finrank ℂ (Submodule.span ℂ (Set.range (![R0, R01, R10] : Fin 3 → CMatrix Qubit Qubit))) = 3 := by
      rw [finrank_span_eq_card hLI]; simp
    have hFin2 : Module.finrank ℂ S2 ≤ 2 := by
      have h := finrank_span_le_card (R := ℂ) ({E1, E2} : Set (CMatrix Qubit Qubit))
      have hCard : ({E1, E2} : Set (CMatrix Qubit Qubit)).toFinset.card ≤ 2 := by
        simpa using Finset.card_le_two
      exact h.trans (by simpa using hCard)
    have hMono := Submodule.finrank_mono hSub
    omega
  have hHermR10_01 : R10 0 1 = star (R01 1 0) := by
    have h := congrFun (congrFun hHerm.eq (0, 1)) (1, 0)
    simpa [R10, R01, Matrix.conjTranspose_apply] using h.symm
  have hHermR10_10 : R10 1 0 = star (R01 0 1) := by
    have h := congrFun (congrFun hHerm.eq (1, 1)) (0, 0)
    simpa [R10, R01, Matrix.conjTranspose_apply] using h.symm
  have hCommW : (U1ᴴ * U0) * bobBlock00 ω = bobBlock00 ω * (U1ᴴ * U0) := by
    calc (U1ᴴ * U0) * bobBlock00 ω
        = U1ᴴ * (U0 * bobBlock00 ω * U0ᴴ) * U0 := by
            simp only [Matrix.mul_assoc]; rw [hU0_1, Matrix.mul_one]
      _ = U1ᴴ * (U1 * bobBlock00 ω * U1ᴴ) * U0 := by rw [hCommR]
      _ = bobBlock00 ω * (U1ᴴ * U0) := by
            simp only [← Matrix.mul_assoc, hU1_1, Matrix.one_mul]
  -- Case split on the 4 monomial combinations `(diag/anti) × (diag/anti)`!
  rcases hM0 with ⟨h0_01, h0_10⟩ | ⟨h0_00, h0_11⟩ <;> rcases hM1 with ⟨h1_01, h1_10⟩ | ⟨h1_00, h1_11⟩
  · -- Both diagonal!
    obtain ⟨hn00, hn11⟩ := hUnitDiag U0 hU0_1 h0_01 h0_10
    obtain ⟨hm00, hm11⟩ := hUnitDiag U1 hU1_1 h1_01 h1_10
    dsimp only at hEqR01
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0_01, h0_10, h1_01, h1_10,
      zero_mul, mul_zero, add_zero, zero_add, star_zero] at hEqR01
    have hEqA01 : ω (1, 0) (1, 1) = ω (0, 0) (0, 1) := (hEqA 0 1).symm
    rw [hEqA01] at hEqR01
    have hDiff : (U0 0 0 * star (U1 0 0) - U0 1 1 * star (U1 1 1)) * ω (0, 0) (0, 1) = 0 := by
      linear_combination hEqR01
    have hEqPh : U0 0 0 * star (U1 0 0) = U0 1 1 * star (U1 1 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hL0_nb)
    refine ⟨U1 0 0 * star (U0 0 0), ?_, ?_⟩
    · calc star (U1 0 0 * star (U0 0 0)) * (U1 0 0 * star (U0 0 0))
          = (star (U1 0 0) * U1 0 0) * (star (U0 0 0) * U0 0 0) := by simp [star_mul']; ring
        _ = 1 := by rw [hm00, hn00, mul_one]
    · ext a b
      rcases qubit_cases_s3 a with rfl | rfl <;> rcases qubit_cases_s3 b with rfl | rfl
      · simp only [Matrix.smul_apply, smul_eq_mul]
        calc U1 0 0 = U1 0 0 * (star (U0 0 0) * U0 0 0) := by rw [hn00, mul_one]
          _ = U1 0 0 * star (U0 0 0) * U0 0 0 := by ring
      · simp [h0_01, h1_01]
      · simp [h0_10, h1_10]
      · simp only [Matrix.smul_apply, smul_eq_mul]
        have hPhS : U1 0 0 * star (U0 0 0) = U1 1 1 * star (U0 1 1) := by
          have h' := congrArg star hEqPh; simpa [star_mul', mul_comm] using h'
        calc U1 1 1 = U1 1 1 * (star (U0 1 1) * U0 1 1) := by rw [hn11, mul_one]
          _ = (U1 1 1 * star (U0 1 1)) * U0 1 1 := by ring
          _ = U1 0 0 * star (U0 0 0) * U0 1 1 := by rw [← hPhS]
  · -- U0 diagonal, U1 anti-diagonal ⇒ contradiction via `hNoCommonRatio`!
    exfalso
    obtain ⟨hn00, hn11⟩ := hUnitDiag U0 hU0_1 h0_01 h0_10
    obtain ⟨hm10, hm01⟩ := hUnitAnti U1 hU1_1 h1_00 h1_11
    dsimp only at hEqR01
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0_01, h0_10, h1_00, h1_11,
      zero_mul, mul_zero, add_zero, zero_add, star_zero] at hEqR01
    -- `hEqR01 : U0 0 0 * ω (0, 0) (1, 1) * star (U1 0 1) = U0 1 1 * ω (1, 0) (0, 1) * star (U1 1 0)`
    let a : ℂ := U0 0 0 * star (U1 0 1)
    let b : ℂ := U0 1 1 * star (U1 1 0)
    have ha_u : star a * a = 1 := by
      calc star a * a = (star (U0 0 0) * U0 0 0) * (star (U1 0 1) * U1 0 1) := by simp [a, star_mul']; ring
        _ = 1 := by rw [hn00, hm01, mul_one]
    have hb_u : star b * b = 1 := by
      calc star b * b = (star (U0 1 1) * U0 1 1) * (star (U1 1 0) * U1 1 0) := by simp [b, star_mul']; ring
        _ = 1 := by rw [hn11, hm10, mul_one]
    let lam : ℂ := a * star b
    have hlam_u : star lam * lam = 1 := by
      calc star lam * lam = (star a * a) * (star b * b) := by simp [lam, star_mul']; ring
        _ = 1 := by rw [ha_u, hb_u, mul_one]
    have hR01_rat : R01 1 0 = lam * R01 0 1 := by
      have h1 : b * R01 1 0 = a * R01 0 1 := by
        dsimp only [a, b, R01]; linear_combination -hEqR01
      calc R01 1 0 = (star b * b) * R01 1 0 := by rw [hb_u, one_mul]
        _ = star b * (b * R01 1 0) := by ring
        _ = star b * (a * R01 0 1) := by rw [h1]
        _ = lam * R01 0 1 := by dsimp only [lam]; ring
    have hR10_rat : R10 1 0 = lam * R10 0 1 := by
      rw [hHermR10_01, hHermR10_10, hR01_rat, star_mul']
      calc star (R01 0 1) = (lam * star lam) * star (R01 0 1) := by
              rw [show lam * star lam = 1 by simpa [mul_comm] using hlam_u, one_mul]
        _ = lam * (star (R01 0 1) * star lam) := by ring
        _ = lam * (star lam * star (R01 0 1)) := by ring
    have hR0_rat : R0 1 0 = lam * R0 0 1 := by
      have hc := congrFun (congrFun hCommW 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock00, Fin.sum_univ_two,
        h0_10, h1_00, zero_mul, mul_zero, add_zero, zero_add, star_zero] at hc
      -- `hc : star (U1 1 0) * U0 1 1 * ω (1, 0) (0, 0) = ω (0, 0) (1, 0) * (star (U1 0 1) * U0 0 0)`
      have h1 : b * R0 1 0 = a * R0 0 1 := by
        dsimp only [a, b, R0]; linear_combination hc
      calc R0 1 0 = (star b * b) * R0 1 0 := by rw [hb_u, one_mul]
        _ = star b * (b * R0 1 0) := by ring
        _ = star b * (a * R0 0 1) := by rw [h1]
        _ = lam * R0 0 1 := by dsimp only [lam]; ring
    exact hNoCommonRatio lam hR0_rat hR01_rat hR10_rat
  · -- U0 anti-diagonal, U1 diagonal ⇒ contradiction via `hNoCommonRatio`!
    exfalso
    obtain ⟨hn10, hn01⟩ := hUnitAnti U0 hU0_1 h0_00 h0_11
    obtain ⟨hm00, hm11⟩ := hUnitDiag U1 hU1_1 h1_01 h1_10
    dsimp only at hEqR01
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0_00, h0_11, h1_01, h1_10,
      zero_mul, mul_zero, add_zero, zero_add, star_zero] at hEqR01
    let a : ℂ := U0 1 0 * star (U1 1 1)
    let b : ℂ := U0 0 1 * star (U1 0 0)
    have ha_u : star a * a = 1 := by
      calc star a * a = (star (U0 1 0) * U0 1 0) * (star (U1 1 1) * U1 1 1) := by simp [a, star_mul']; ring
        _ = 1 := by rw [hn10, hm11, mul_one]
    have hb_u : star b * b = 1 := by
      calc star b * b = (star (U0 0 1) * U0 0 1) * (star (U1 0 0) * U1 0 0) := by simp [b, star_mul']; ring
        _ = 1 := by rw [hn01, hm00, mul_one]
    let lam : ℂ := a * star b
    have hlam_u : star lam * lam = 1 := by
      calc star lam * lam = (star a * a) * (star b * b) := by simp [lam, star_mul']; ring
        _ = 1 := by rw [ha_u, hb_u, mul_one]
    have hR01_rat : R01 1 0 = lam * R01 0 1 := by
      have h1 : b * R01 1 0 = a * R01 0 1 := by
        dsimp only [a, b, R01]; linear_combination hEqR01
      calc R01 1 0 = (star b * b) * R01 1 0 := by rw [hb_u, one_mul]
        _ = star b * (b * R01 1 0) := by ring
        _ = star b * (a * R01 0 1) := by rw [h1]
        _ = lam * R01 0 1 := by dsimp only [lam]; ring
    have hR10_rat : R10 1 0 = lam * R10 0 1 := by
      rw [hHermR10_01, hHermR10_10, hR01_rat, star_mul']
      calc star (R01 0 1) = (lam * star lam) * star (R01 0 1) := by
              rw [show lam * star lam = 1 by simpa [mul_comm] using hlam_u, one_mul]
        _ = lam * (star (R01 0 1) * star lam) := by ring
        _ = lam * (star lam * star (R01 0 1)) := by ring
    have hR0_rat : R0 1 0 = lam * R0 0 1 := by
      have hc := congrFun (congrFun hCommW 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock00, Fin.sum_univ_two,
        h0_00, h1_10, zero_mul, mul_zero, add_zero, zero_add, star_zero] at hc
      have h1 : b * R0 1 0 = a * R0 0 1 := by
        dsimp only [a, b, R0]; linear_combination hc
      calc R0 1 0 = (star b * b) * R0 1 0 := by rw [hb_u, one_mul]
        _ = star b * (b * R0 1 0) := by ring
        _ = star b * (a * R0 0 1) := by rw [h1]
        _ = lam * R0 0 1 := by dsimp only [lam]; ring
    exact hNoCommonRatio lam hR0_rat hR01_rat hR10_rat
  · -- Both anti-diagonal!
    obtain ⟨hn10, hn01⟩ := hUnitAnti U0 hU0_1 h0_00 h0_11
    obtain ⟨hm10, hm01⟩ := hUnitAnti U1 hU1_1 h1_00 h1_11
    dsimp only at hEqR01
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0_00, h0_11, h1_00, h1_11,
      zero_mul, mul_zero, add_zero, zero_add, star_zero] at hEqR01
    have hEqA01 : ω (1, 0) (1, 1) = ω (0, 0) (0, 1) := (hEqA 0 1).symm
    rw [hEqA01] at hEqR01
    have hDiff : (U0 0 1 * star (U1 0 1) - U0 1 0 * star (U1 1 0)) * ω (0, 0) (0, 1) = 0 := by
      linear_combination hEqR01
    have hEqPh : U0 0 1 * star (U1 0 1) = U0 1 0 * star (U1 1 0) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hL0_nb)
    refine ⟨U1 0 1 * star (U0 0 1), ?_, ?_⟩
    · calc star (U1 0 1 * star (U0 0 1)) * (U1 0 1 * star (U0 0 1))
          = (star (U1 0 1) * U1 0 1) * (star (U0 0 1) * U0 0 1) := by simp [star_mul']; ring
        _ = 1 := by rw [hm01, hn01, mul_one]
    · ext a b
      rcases qubit_cases_s3 a with rfl | rfl <;> rcases qubit_cases_s3 b with rfl | rfl
      · simp [h0_00, h1_00]
      · simp only [Matrix.smul_apply, smul_eq_mul]
        calc U1 0 1 = U1 0 1 * (star (U0 0 1) * U0 0 1) := by rw [hn01, mul_one]
          _ = U1 0 1 * star (U0 0 1) * U0 0 1 := by ring
      · simp only [Matrix.smul_apply, smul_eq_mul]
        have hPhS : U1 0 1 * star (U0 0 1) = U1 1 0 * star (U0 1 0) := by
          have h' := congrArg star hEqPh; simpa [star_mul', mul_comm] using h'
        calc U1 1 0 = U1 1 0 * (star (U0 1 0) * U0 1 0) := by rw [hn10, mul_one]
          _ = (U1 1 0 * star (U0 1 0)) * U0 1 0 := by ring
          _ = U1 0 1 * star (U0 0 1) * U0 1 0 := by rw [← hPhS]
      · simp [h0_11, h1_11]

end Case4Step3Algebra

/-! ## Part 2: Generalized Bob-Ray & Commuting-`L0` Return Bridges (`FullRotatedEquatorB`) -/

section Case4Step3Return

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Generalized uniform Bob ray predicate: every nonzero row of `W` on column `col`
has Bob output contained in the 1D ray `ℂ (VB |0⟩_B)` (equivalently `((1 ⊗ VBᴴ) * W)` has
zero `(a, 1)` rows on column `col`). -/
def UniformKetB (W : Circuit B) (col : Bus B) : Prop :=
  ∃ VB : CMatrix Qubit Qubit, VBᴴ * VB = 1 ∧ VB * VBᴴ = 1 ∧
    ∀ (r : Bus B) (a p q : Qubit),
      ∑ d : Qubit, star (VB d 1) * case4Block W r col (a, d) (p, q) = 0

omit [Nonempty B] in
/-- **`UniformKetB → FullRotatedEquatorB`:** Reduces to `b1_case4_uniformRayB_fullEq` via
`H * VBᴴ` (pre-multiplying Bob by `VBᴴ` aligns `VB |0⟩_B` with `|0⟩_B`). -/
theorem b1_case4_uniformKetB_fullEq
    (ω : CMatrix Path Path) (W : Circuit B) (col : Bus B) (hU : UniformKetB W col) :
    FullRotatedEquatorB (W * (ω ⊗ₖ matUnit col col) * Wᴴ) := by
  obtain ⟨VB, hVB1, hVB2, hKill⟩ := hU
  let W' : Circuit B := (((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
  have hBlkW' (r m : Bus B) (a b p q : Qubit) :
      case4Block W' r m (a, b) (p, q) = ∑ d : Qubit, star (VB d b) * case4Block W r m (a, d) (p, q) := by
    simp only [W', case4Block, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm, Finset.sum_eq_single r]
    · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun d _ => by simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc.symm]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro k _ hk
      exact Finset.sum_eq_zero fun ⟨c, d⟩ _ => by simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hRay : UniformRayB W' col := by
    refine ⟨0, fun r a p q => ?_⟩
    have h10 : (1 - (0 : Qubit) : Qubit) = 1 := by decide
    rw [h10, hBlkW' r col a 1 p q]
    exact hKill r a p q
  obtain ⟨UB0, hUB0_1, hUB0_2, hEq0⟩ := b1_case4_uniformRayB_fullEq ω W' col hRay
  refine ⟨UB0 * VBᴴ, ?_, ?_, fun r1 r2 a1 a2 => ?_⟩
  · calc (UB0 * VBᴴ)ᴴ * (UB0 * VBᴴ) = VB * (UB0ᴴ * UB0) * VBᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUB0_1, Matrix.mul_one, hVB2]
  · calc (UB0 * VBᴴ) * (UB0 * VBᴴ)ᴴ = UB0 * (VBᴴ * VB) * UB0ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hVB1, Matrix.mul_one, hUB0_2]
  · have hBlkEq (r1 r2 : Bus B) :
        case4Block (W' * (ω ⊗ₖ matUnit col col) * W'ᴴ) r1 r2 =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) *
            case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ)ᴴ := by
      -- Since `W' = ((1 ⊗ VBᴴ) ⊗ 1) * W`, `case4Block (W' * X * W'ᴴ) r1 r2 = (1 ⊗ VBᴴ) * case4Block (W * X * Wᴴ) r1 r2 * (1 ⊗ VBᴴ)ᴴ`!
      let D : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ
      have hLeft (X : Circuit B) (r1 r2 : Bus B) :
          case4Block ((D ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * X) r1 r2 = D * case4Block X r1 r2 := by
        ext p q
        simp only [case4Block, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm, Finset.sum_eq_single r1]
        · refine Finset.sum_congr rfl fun x _ => by simp
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [hk.symm]
        · intro h; exact (h (Finset.mem_univ r1)).elim
      have hRight (X : Circuit B) (r1 r2 : Bus B) :
          case4Block (X * (D ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ) r1 r2 = case4Block X r1 r2 * Dᴴ := by
        ext p q
        simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm, Finset.sum_eq_single r2]
        · refine Finset.sum_congr rfl fun x _ => by simp
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [hk.symm]
        · intro h; exact (h (Finset.mem_univ r2)).elim
      have hAssoc : W' * (ω ⊗ₖ matUnit col col) * W'ᴴ =
          (D ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ω ⊗ₖ matUnit col col) * Wᴴ) *
            (D ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ := by
        simp only [W', D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc, hRight, hLeft]
    have hMul : ((1 : CMatrix Qubit Qubit) ⊗ₖ (UB0 * VBᴴ)) =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB0) * ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hEq := hEq0 r1 r2 a1 a2
    rw [hBlkEq r1 r2] at hEq
    simpa only [hMul, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hEq

omit [Nonempty B] in
/-- **`OneBusB → FullRotatedEquatorB` (`Ctrl-U (B → A)` with `U0 * R0 * U0ᴴ = U1 * R0 * U1ᴴ`):**
Uses `UB = VBᴴ` directly, covering ALL `Ctrl-Z/X/Y/H (B → A)` circuits on both balanced and
non-balanced `R0`! -/
theorem b1_case4_oneBusB_fullEq
    (ω : CMatrix Path Path) (hEqB : EquatorB ω) (W : Circuit B) (col : Bus B)
    (m : Bus B) (VB U0 U1 : CMatrix Qubit Qubit)
    (hVB1 : VBᴴ * VB = 1) (hVB2 : VB * VBᴴ = 1)
    (hCommR : U0 * bobBlock00 ω * U0ᴴ = U1 * bobBlock00 ω * U1ᴴ)
    (hCol : ∀ (r : Bus B) (a b p q : Qubit),
      case4Block W r col (a, b) (p, q) =
        if r = m then VB b q * (if q = 0 then U0 a p else U1 a p) else 0) :
    FullRotatedEquatorB (W * (ω ⊗ₖ matUnit col col) * Wᴴ) := by
  refine ⟨VBᴴ, by simpa using hVB2, by simpa using hVB1, fun r1 r2 a1 a2 => ?_⟩
  have hX_blk (p q : Path) :
      case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 p q =
        (case4Block W r1 col * ω * (case4Block W r2 col)ᴴ) p q := by
    simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single col]
    · congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single col]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ col)).elim
    · intro k _ hk
      have hZ : (∑ x : Whole (Bus B),
          W (p, r1) x * (ω x.1 y * if x.2 = col ∧ k = col then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hk]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ col)).elim
  by_cases h1 : r1 = m ∧ r2 = m
  · rcases h1 with ⟨hr1, hr2⟩
    rw [hr1, hr2]
    let F : CMatrix Path Path := fun x y =>
      if x.2 = y.2 then (if y.2 = 0 then U0 x.1 y.1 else U1 x.1 y.1) else 0
    have hSimp : ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) * case4Block W m col = F := by
      ext ⟨a, b⟩ ⟨p, q⟩
      simp only [F, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single a]
      · have hVB_ent : (∑ d : Qubit, star (VB d b) * VB d q) = if b = q then 1 else 0 := by
          have h := congrFun (congrFun hVB1 b) q
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        calc ∑ d : Qubit, (if a = a then (1 : ℂ) else 0) * star (VB d b) * case4Block W m col (a, d) (p, q)
            = (∑ d : Qubit, star (VB d b) * VB d q) * (if q = 0 then U0 a p else U1 a p) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [hCol m a d p q, if_pos rfl]
                simp only [↓reduceIte, one_mul, mul_assoc]
          _ = (if b = q then 1 else 0) * (if q = 0 then U0 a p else U1 a p) := by rw [hVB_ent]
          _ = if b = q then (if q = 0 then U0 a p else U1 a p) else 0 := by split_ifs <;> simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc.symm]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hXeq : case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) m m =
        case4Block W m col * ω * (case4Block W m col)ᴴ := by
      ext p q; have hB := hX_blk p q; rw [hr1, hr2] at hB; exact hB
    rw [hXeq]
    have hAssoc : ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) * (case4Block W m col * ω * (case4Block W m col)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ)ᴴ =
        (((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) * case4Block W m col) * ω *
          (((1 : CMatrix Qubit Qubit) ⊗ₖ VBᴴ) * case4Block W m col)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hSimp]
    have hEval0 : (F * ω * Fᴴ) (a1, 0) (a2, 0) = (U0 * bobBlock00 ω * U0ᴴ) a1 a2 := by
      simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        ↓reduceIte, Fin.zero_ne_one, zero_mul, mul_zero, add_zero, star_zero]
    have hEval1 : (F * ω * Fᴴ) (a1, 1) (a2, 1) = (U1 * bobBlock00 ω * U1ᴴ) a1 a2 := by
      have hB1 (p1 p2 : Qubit) : ω (p1, 1) (p2, 1) = ω (p1, 0) (p2, 0) := (hEqB p1 p2).symm
      simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        ↓reduceIte, one_ne_zero, zero_mul, mul_zero, zero_add, star_zero, hB1]
    rw [hEval0, hEval1, hCommR]
  · have hZero : case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 = 0 := by
      ext ⟨pa, pb⟩ ⟨qa, qb⟩
      rw [hX_blk]
      by_cases hr1 : r1 = m
      · have hr2 : r2 ≠ m := fun h2 => h1 ⟨hr1, h2⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hCol r2 qa qb p q, if_neg hr2, star_zero, mul_zero]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hZ : (∑ x : Path, case4Block W r1 col (pa, pb) x * ω x y) = 0 :=
          Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hCol r1 pa pb p q, if_neg hr1, zero_mul]
        rw [hZ, zero_mul]
    rw [hZero, Matrix.mul_zero, Matrix.zero_mul]; simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **2×2 Bloch Joint-Commutant Rigidity:**
If `L0 = aliceBlock00 ω` is non-scalar (`ω(0,0;0,1) ≠ 0`), `VP` is unitary with
`(VPᴴ * L0 * VP) 0 0 = (VPᴴ * L0 * VP) 1 1` (so `[VP |0⟩⟨0| VPᴴ, L0] ≠ 0`), and unitaries
`V0, V1` satisfy BOTH `V0 * L0 * V0ᴴ = V1 * L0 * V1ᴴ` AND
`V0 * (VP * |0⟩⟨0| * VPᴴ) * V0ᴴ = V1 * (VP * |0⟩⟨0| * VPᴴ) * V1ᴴ`,
then `∃ c : ℂ, star c * c = 1 ∧ V1 = c • V0`! -/
private lemma prop_of_comm_L0_and_equatorial_proj
    (ω : CMatrix Path Path) (hEqB : EquatorB ω) (hL0_nb : ω (0, 0) (0, 1) ≠ 0)
    (VP V0 V1 : CMatrix Qubit Qubit)
    (hVP1 : VPᴴ * VP = 1) (hVP2 : VP * VPᴴ = 1)
    (hV0_1 : V0ᴴ * V0 = 1) (hV0_2 : V0 * V0ᴴ = 1)
    (hV1_1 : V1ᴴ * V1 = 1)
    (hVP_eq : (VPᴴ * aliceBlock00 ω * VP) 0 0 = (VPᴴ * aliceBlock00 ω * VP) 1 1)
    (hCommL : V0 * aliceBlock00 ω * V0ᴴ = V1 * aliceBlock00 ω * V1ᴴ)
    (hCommP : let E00 : CMatrix Qubit Qubit := fun i j => if i = 0 ∧ j = 0 then 1 else 0;
      V0 * (VP * E00 * VPᴴ) * V0ᴴ = V1 * (VP * E00 * VPᴴ) * V1ᴴ) :
    ∃ c : ℂ, star c * c = 1 ∧ V1 = c • V0 := by
  let E00 : CMatrix Qubit Qubit := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let M : CMatrix Qubit Qubit := VPᴴ * aliceBlock00 ω * VP
  let W : CMatrix Qubit Qubit := VPᴴ * (V0ᴴ * V1) * VP
  have hW1 : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc VPᴴ * (V1ᴴ * V0 * VP) * (VPᴴ * (V0ᴴ * V1) * VP)
        = VPᴴ * V1ᴴ * V0 * (VP * VPᴴ) * V0ᴴ * V1 * VP := by simp only [Matrix.mul_assoc]
      _ = VPᴴ * V1ᴴ * (V0 * V0ᴴ) * V1 * VP := by rw [hVP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = VPᴴ * (V1ᴴ * V1) * VP := by rw [hV0_2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV1_1, Matrix.mul_one, hVP1]
  have hCommU_L : (V0ᴴ * V1) * aliceBlock00 ω = aliceBlock00 ω * (V0ᴴ * V1) := by
    calc (V0ᴴ * V1) * aliceBlock00 ω
        = V0ᴴ * (V1 * aliceBlock00 ω * V1ᴴ) * V1 := by simp only [Matrix.mul_assoc, hV1_1, Matrix.mul_one]
      _ = V0ᴴ * (V0 * aliceBlock00 ω * V0ᴴ) * V1 := by rw [← hCommL]
      _ = (V0ᴴ * V0) * aliceBlock00 ω * (V0ᴴ * V1) := by simp only [Matrix.mul_assoc]
      _ = aliceBlock00 ω * (V0ᴴ * V1) := by rw [hV0_1, Matrix.one_mul]
  have hCommU_P : (V0ᴴ * V1) * (VP * E00 * VPᴴ) = (VP * E00 * VPᴴ) * (V0ᴴ * V1) := by
    calc (V0ᴴ * V1) * (VP * E00 * VPᴴ)
        = V0ᴴ * (V1 * (VP * E00 * VPᴴ) * V1ᴴ) * V1 := by simp only [Matrix.mul_assoc, hV1_1, Matrix.mul_one]
      _ = V0ᴴ * (V0 * (VP * E00 * VPᴴ) * V0ᴴ) * V1 := by rw [← hCommP]
      _ = (V0ᴴ * V0) * (VP * E00 * VPᴴ) * (V0ᴴ * V1) := by simp only [Matrix.mul_assoc]
      _ = (VP * E00 * VPᴴ) * (V0ᴴ * V1) := by rw [hV0_1, Matrix.one_mul]
  have hW_commE : W * E00 = E00 * W := by
    calc W * E00
        = VPᴴ * ((V0ᴴ * V1) * (VP * E00 * VPᴴ)) * VP := by
            simp only [W, Matrix.mul_assoc, hVP1, Matrix.mul_one]
      _ = VPᴴ * ((VP * E00 * VPᴴ) * (V0ᴴ * V1)) * VP := by rw [hCommU_P]
      _ = (VPᴴ * VP) * E00 * (VPᴴ * (V0ᴴ * V1) * VP) := by simp only [Matrix.mul_assoc]
      _ = E00 * W := by rw [hVP1, Matrix.one_mul]
  have hW_commM : W * M = M * W := by
    calc W * M
        = VPᴴ * (V0ᴴ * V1) * (VP * VPᴴ) * aliceBlock00 ω * VP := by simp only [W, M, Matrix.mul_assoc]
      _ = VPᴴ * ((V0ᴴ * V1) * aliceBlock00 ω) * VP := by rw [hVP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = VPᴴ * (aliceBlock00 ω * (V0ᴴ * V1)) * VP := by rw [hCommU_L]
      _ = VPᴴ * aliceBlock00 ω * (VP * VPᴴ) * (V0ᴴ * V1) * VP := by rw [hVP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M * W := by simp only [W, M, Matrix.mul_assoc]
  have hW01 : W 0 1 = 0 := by
    have h := congrFun (congrFun hW_commE 0) 1
    simpa [E00, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have hW10 : W 1 0 = 0 := by
    have h := congrFun (congrFun hW_commE 1) 0
    simpa [E00, Matrix.mul_apply, Fin.sum_univ_two] using h
  -- `M` cannot be diagonal because `M 0 0 = M 1 1` would make `M = d • 1`, contradicting `L0 0 1 ≠ 0`!
  have hM_off : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    have hMeq : M 1 1 = M 0 0 := hVP_eq.symm
    have hM_sc : M = M 0 0 • (1 : CMatrix Qubit Qubit) := by
      ext i j
      rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
        simp [hMeq, hBoth.1, hBoth.2]
    have hL0_sc : aliceBlock00 ω = M 0 0 • (1 : CMatrix Qubit Qubit) := by
      calc aliceBlock00 ω = (VP * VPᴴ) * aliceBlock00 ω * (VP * VPᴴ) := by rw [hVP2, Matrix.one_mul, Matrix.mul_one]
        _ = VP * M * VPᴴ := by simp only [M, Matrix.mul_assoc]
        _ = VP * (M 0 0 • (1 : CMatrix Qubit Qubit)) * VPᴴ := by conv_lhs => rw [hM_sc]
        _ = M 0 0 • (VP * VPᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = M 0 0 • (1 : CMatrix Qubit Qubit) := by rw [hVP2]
    have h01 := congrFun (congrFun hL0_sc 0) 1
    simp [aliceBlock00] at h01
    exact hL0_nb h01
  have hW_eq : W 0 0 = W 1 1 := by
    rcases hM_off with h01 | h10
    · have h := congrFun (congrFun hW_commM 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hW01, zero_mul, mul_zero, add_zero, zero_add] at h
      have hSub : (W 0 0 - W 1 1) * M 0 1 = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right h01)
    · have h := congrFun (congrFun hW_commM 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hW10, zero_mul, mul_zero, add_zero, zero_add] at h
      have hSub : (W 1 1 - W 0 0) * M 1 0 = 0 := by linear_combination h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right h10)).symm
  have hW_norm : star (W 0 0) * W 0 0 = 1 := by
    have h := congrFun (congrFun hW1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hW10] using h
  have hW_sc : W = W 0 0 • (1 : CMatrix Qubit Qubit) := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      simp [hW01, hW10, hW_eq]
  have hU_sc : V0ᴴ * V1 = W 0 0 • (1 : CMatrix Qubit Qubit) := by
    calc V0ᴴ * V1 = (VP * VPᴴ) * (V0ᴴ * V1) * (VP * VPᴴ) := by rw [hVP2, Matrix.one_mul, Matrix.mul_one]
      _ = VP * W * VPᴴ := by simp only [W, Matrix.mul_assoc]
      _ = VP * (W 0 0 • (1 : CMatrix Qubit Qubit)) * VPᴴ := by conv_lhs => rw [hW_sc]
      _ = W 0 0 • (VP * VPᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = W 0 0 • (1 : CMatrix Qubit Qubit) := by rw [hVP2]
  have _ := hEqB
  refine ⟨W 0 0, hW_norm, ?_⟩
  calc V1 = (V0 * V0ᴴ) * V1 := by rw [hV0_2, Matrix.one_mul]
    _ = V0 * (V0ᴴ * V1) := by simp only [Matrix.mul_assoc]
    _ = V0 * (W 0 0 • (1 : CMatrix Qubit Qubit)) := by rw [hU_sc]
    _ = W 0 0 • V0 := by rw [Matrix.mul_smul, Matrix.mul_one]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Closed-form Bob-equator rotation `UB` for `V0 * L0 * V0ᴴ = V1 * L0 * V1ᴴ` under `ω(0,0;0,1) ≠ 0`. -/
private lemma exists_UB_of_comm_nonbal_L0_s3
    (ω : CMatrix Path Path) (hHerm : ω.IsHermitian)
    (hEqA : EquatorA ω) (hEqB : EquatorB ω)
    (hL0_nb : ω (0, 0) (0, 1) ≠ 0)
    (V0 V1 : CMatrix Qubit Qubit)
    (hV0_1 : V0ᴴ * V0 = 1) (hV0_2 : V0 * V0ᴴ = 1)
    (hV1_1 : V1ᴴ * V1 = 1) (hV1_2 : V1 * V1ᴴ = 1)
    (hComm : V0 * aliceBlock00 ω * V0ᴴ = V1 * aliceBlock00 ω * V1ᴴ) :
    ∃ UB : CMatrix Qubit Qubit, UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
      (∀ (p q : Qubit),
        let Vp := if p = 0 then V0 else V1
        let Vq := if q = 0 then V0 else V1
        let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ω (p, b1) (q, b2)
        ((UB * Vp) * Lpq * (UB * Vq)ᴴ) 0 0 = ((UB * Vp) * Lpq * (UB * Vq)ᴴ) 1 1) := by
  let z : ℂ := ω (0, 0) (0, 1)
  have hz : z ≠ 0 := hL0_nb
  let az : ℝ := ‖z‖
  have haz_pos : 0 < az := norm_pos_iff.mpr hz
  have haz_ne : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz_pos.ne'
  let ζ : ℂ := z / (az : ℂ)
  have hζ_unit : star ζ * ζ = 1 := by
    have hnorm : star z * z = (az : ℂ) * (az : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [az, sq]
    dsimp only [ζ]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [haz_ne]
    simpa [Complex.star_def, sq] using hnorm
  have hζ_mul : ζ * star ζ = 1 := by simpa [mul_comm] using hζ_unit
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = 2 := by
    dsimp only [s2]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_star : star s2 = s2 := Complex.conj_ofReal _
  let invS : ℂ := s2⁻¹
  have hInv_star : star invS = invS := by dsimp only [invS]; rw [star_inv₀, hs2_star]
  have hInv_sq : invS * invS = (2 : ℂ)⁻¹ := by dsimp only [invS]; rw [← mul_inv, hs2_sq]
  let Q : CMatrix Qubit Qubit := invS • !![1, 1; star ζ, -star ζ]
  have hQ1 : Qᴴ * Q = 1 := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star];
       simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * ζ * (invS * star ζ)
          = (invS * invS) * (1 + ζ * star ζ) := by ring
        _ = 1 := by rw [hζ_mul, hInv_sq]; norm_num
    · calc invS * invS + invS * ζ * (invS * -star ζ)
          = (invS * invS) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc invS * invS + invS * -ζ * (invS * star ζ)
          = (invS * invS) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc invS * invS + invS * -ζ * (invS * -star ζ)
          = (invS * invS) * (1 + ζ * star ζ) := by ring
        _ = 1 := by rw [hζ_mul, hInv_sq]; norm_num
  have hQ2 : Q * Qᴴ = 1 := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star];
       simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * invS = 2 * (invS * invS) := by ring
        _ = 1 := by rw [hInv_sq]; norm_num
    · ring
    · ring
    · calc invS * star ζ * (invS * ζ) + invS * -star ζ * (invS * -ζ)
          = 2 * (invS * invS) * (star ζ * ζ) := by ring
        _ = 1 := by rw [hInv_sq, hζ_unit]; norm_num
  let W : CMatrix Qubit Qubit := V0ᴴ * V1
  have hW1 : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V1ᴴ * V0 * (V0ᴴ * V1) = V1ᴴ * (V0 * V0ᴴ) * V1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV0_2, Matrix.mul_one, hV1_1]
  have hW_comm : W * aliceBlock00 ω = aliceBlock00 ω * W := by
    have h1 : V0ᴴ * (V0 * aliceBlock00 ω * V0ᴴ) * V1 = V0ᴴ * (V1 * aliceBlock00 ω * V1ᴴ) * V1 := by
      rw [hComm]
    calc W * aliceBlock00 ω
        = V0ᴴ * (V1 * aliceBlock00 ω * V1ᴴ) * V1 := by
            simp only [W, Matrix.mul_assoc, hV1_1, Matrix.mul_one]
      _ = V0ᴴ * (V0 * aliceBlock00 ω * V0ᴴ) * V1 := h1.symm
      _ = (V0ᴴ * V0) * (aliceBlock00 ω * (V0ᴴ * V1)) := by simp only [Matrix.mul_assoc]
      _ = aliceBlock00 ω * W := by rw [hV0_1, Matrix.one_mul]
  have hL0_11 : ω (0, 1) (0, 1) = ω (0, 0) (0, 0) := (hEqB 0 0).symm
  have hL0_10 : ω (0, 1) (0, 0) = star z := by
    have h := congrFun (congrFun hHerm (0, 1)) (0, 0)
    simpa [Matrix.conjTranspose_apply, z] using h.symm
  have hL0_Q : Qᴴ * aliceBlock00 ω * Q = Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] := by
    have hz_eq : ω (0, 0) (0, 1) = (az : ℂ) * ζ := by dsimp only [ζ, z]; field_simp [haz_ne]
    have hzs_eq : star z = (az : ℂ) * star ζ := by
      have h0 : z = (az : ℂ) * ζ := hz_eq
      rw [h0, star_mul', Complex.star_def, Complex.conj_ofReal]
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Q, aliceBlock00, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star, hL0_11, hL0_10, ↓reduceIte, Fin.zero_ne_one, one_ne_zero,
        mul_one];
       rw [hzs_eq, hz_eq])
    · calc (invS * ω (0, 0) (0, 0) + invS * ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * ζ * ω (0, 0) (0, 0)) * (invS * star ζ)
          = 2 * (invS * invS) * (ω (0, 0) (0, 0) * ((1 + ζ * star ζ) / 2) + (az : ℂ) * (ζ * star ζ)) := by ring
        _ = ω (0, 0) (0, 0) + (az : ℂ) := by rw [hζ_mul, hInv_sq]; norm_num
    · calc (invS * ω (0, 0) (0, 0) + invS * ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * ζ * ω (0, 0) (0, 0)) * (invS * -star ζ)
          = (invS * invS) * (ω (0, 0) (0, 0) * (1 - ζ * star ζ) + (az : ℂ) * (ζ * star ζ - ζ * star ζ)) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc (invS * ω (0, 0) (0, 0) + invS * -ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * -ζ * ω (0, 0) (0, 0)) * (invS * star ζ)
          = (invS * invS) * (ω (0, 0) (0, 0) * (1 - ζ * star ζ) + (az : ℂ) * (ζ * star ζ - ζ * star ζ)) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc (invS * ω (0, 0) (0, 0) + invS * -ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * -ζ * ω (0, 0) (0, 0)) * (invS * -star ζ)
          = 2 * (invS * invS) * (ω (0, 0) (0, 0) * ((1 + ζ * star ζ) / 2) - (az : ℂ) * (ζ * star ζ)) := by ring
        _ = ω (0, 0) (0, 0) - (az : ℂ) := by rw [hζ_mul, hInv_sq]; norm_num
  let WQ : CMatrix Qubit Qubit := Qᴴ * W * Q
  have hWQ_comm : WQ * Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] =
      Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] * WQ := by
    rw [← hL0_Q]
    calc WQ * (Qᴴ * aliceBlock00 ω * Q)
        = Qᴴ * W * (Q * Qᴴ) * aliceBlock00 ω * Q := by simp only [WQ, Matrix.mul_assoc]
      _ = Qᴴ * (W * aliceBlock00 ω) * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᴴ * (aliceBlock00 ω * W) * Q := by rw [hW_comm]
      _ = Qᴴ * aliceBlock00 ω * (Q * Qᴴ) * W * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Qᴴ * aliceBlock00 ω * Q) * WQ := by simp only [WQ, Matrix.mul_assoc]
  have hWQ_01 : WQ 0 1 = 0 := by
    have h := congrFun (congrFun hWQ_comm 0) 1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.zero_ne_one,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have h2 : (2 * (az : ℂ)) * WQ 0 1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero haz_ne)
  have hWQ_10 : WQ 1 0 = 0 := by
    have h := congrFun (congrFun hWQ_comm 1) 0
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have h2 : (2 * (az : ℂ)) * WQ 1 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero haz_ne)
  have hWQ1 : WQᴴ * WQ = 1 := by
    simp only [WQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Qᴴ * (Wᴴ * Q) * (Qᴴ * W * Q)
        = Qᴴ * Wᴴ * (Q * Qᴴ) * W * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * (Wᴴ * W) * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW1, Matrix.mul_one, hQ1]
  let α : ℂ := WQ 0 0
  let β : ℂ := WQ 1 1
  have hα_u : star α * α = 1 := by
    have h := congrFun (congrFun hWQ1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_10, α] using h
  have hβ_u : star β * β = 1 := by
    have h := congrFun (congrFun hWQ1 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_01, β] using h
  let r : ℂ := α * star β
  have hr_u : star r * r = 1 := by
    calc star (α * star β) * (α * star β)
        = (star α * α) * (star β * β) := by simp [star_mul']; ring
      _ = 1 := by rw [hα_u, hβ_u, mul_one]
  have hr_norm : ‖r‖ = 1 := by
    have hns : Complex.normSq r = 1 := by
      have := congrArg Complex.re hr_u
      simpa [mul_comm, Complex.star_def, Complex.mul_conj] using this
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : r.re ^ 2 + r.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using hns
    rw [this, Real.sqrt_one]
  let θ : ℝ := Complex.arg r / 2
  let μ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hμ_u : star μ * μ = 1 := by
    have hS : star μ = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      dsimp only [μ]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [hS, ← Complex.exp_add]
    simp
  have hμ_sq : μ * μ = r := by
    dsimp only [μ, θ]
    rw [← Complex.exp_add]
    have hArg : Complex.I * ((Complex.arg r / 2 : ℝ) : ℂ) +
        Complex.I * ((Complex.arg r / 2 : ℝ) : ℂ) = (Complex.arg r : ℂ) * Complex.I := by
      push_cast; ring
    rw [hArg]
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr_norm, Complex.ofReal_one, one_mul] at h
    exact h
  let Hμ : CMatrix Qubit Qubit := invS • !![1, μ; 1, -μ]
  have hHμ1 : Hμᴴ * Hμ = 1 := by
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, hInv_star, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * invS = 2 * (invS * invS) := by ring
        _ = 1 := by rw [hInv_sq]; norm_num
    · ring
    · ring
    · calc invS * star μ * (invS * μ) + invS * -star μ * (invS * -μ)
          = 2 * (invS * invS) * (star μ * μ) := by ring
        _ = 1 := by rw [hInv_sq, hμ_u]; norm_num
  have hHμ2 : Hμ * Hμᴴ = 1 := by
    have hμ_mul : μ * star μ = 1 := by simpa [mul_comm] using hμ_u
    ext i j
    rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
      (simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, hInv_star, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * μ * (invS * star μ)
          = (invS * invS) * (1 + μ * star μ) := by ring
        _ = 1 := by rw [hμ_mul, hInv_sq]; norm_num
    · calc invS * invS + invS * μ * (invS * -star μ)
          = (invS * invS) * (1 - μ * star μ) := by ring
        _ = 0 := by rw [hμ_mul]; ring
    · calc invS * invS + invS * -μ * (invS * star μ)
          = (invS * invS) * (1 - μ * star μ) := by ring
        _ = 0 := by rw [hμ_mul]; ring
    · calc invS * invS + invS * -μ * (invS * -star μ)
          = (invS * invS) * (1 + μ * star μ) := by ring
        _ = 1 := by rw [hμ_mul, hInv_sq]; norm_num
  let UB : CMatrix Qubit Qubit := Hμ * Qᴴ * V0ᴴ
  have hUB1 : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V0 * (Q * Hμᴴ) * (Hμ * Qᴴ * V0ᴴ)
        = V0 * Q * (Hμᴴ * Hμ) * Qᴴ * V0ᴴ := by simp only [Matrix.mul_assoc]
      _ = V0 * (Q * Qᴴ) * V0ᴴ := by rw [hHμ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ2, Matrix.mul_one, hV0_2]
  have hUB2 : UB * UBᴴ = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Hμ * Qᴴ * V0ᴴ * (V0 * (Q * Hμᴴ))
        = Hμ * Qᴴ * (V0ᴴ * V0) * Q * Hμᴴ := by simp only [Matrix.mul_assoc]
      _ = Hμ * (Qᴴ * Q) * Hμᴴ := by rw [hV0_1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ1, Matrix.mul_one, hHμ2]
  have _ := hV1_2
  refine ⟨UB, hUB1, hUB2, fun p q => ?_⟩
  have hUB_V0 : UB * V0 = Hμ * Qᴴ := by
    calc Hμ * Qᴴ * V0ᴴ * V0 = Hμ * Qᴴ * (V0ᴴ * V0) := by simp only [Matrix.mul_assoc]
      _ = Hμ * Qᴴ := by rw [hV0_1, Matrix.mul_one]
  have hUB_V1 : UB * V1 = Hμ * WQ * Qᴴ := by
    calc Hμ * Qᴴ * V0ᴴ * V1 = Hμ * Qᴴ * W := by simp only [W, Matrix.mul_assoc]
      _ = Hμ * (Qᴴ * W * (Q * Qᴴ)) := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Hμ * WQ * Qᴴ := by simp only [WQ, Matrix.mul_assoc]
  have hM_skew (p' q' : Qubit) :
      let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ω (p', b1) (q', b2)
      (Qᴴ * Lpq * Q) 0 1 + (Qᴴ * Lpq * Q) 1 0 = 0 := by
    intro Lpq
    have hEq := hEqB p' q'
    simp only [Q, Lpq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', star_neg, star_one, star_star, hInv_star, mul_one]
    calc (invS * ω (p', 0) (q', 0) + invS * ζ * ω (p', 1) (q', 0)) * invS +
          (invS * ω (p', 0) (q', 1) + invS * ζ * ω (p', 1) (q', 1)) * (invS * -star ζ) +
          ((invS * ω (p', 0) (q', 0) + invS * -ζ * ω (p', 1) (q', 0)) * invS +
          (invS * ω (p', 0) (q', 1) + invS * -ζ * ω (p', 1) (q', 1)) * (invS * star ζ))
        = 2 * (invS * invS) * (ω (p', 0) (q', 0) - ω (p', 1) (q', 1) * (ζ * star ζ)) := by ring
      _ = 0 := by rw [hζ_mul, hEq]; ring
  have hHμ_diff (N : CMatrix Qubit Qubit) :
      (Hμ * N * Hμᴴ) 0 0 - (Hμ * N * Hμᴴ) 1 1 =
        (2 * (invS * invS)) * (star μ * N 0 1 + μ * N 1 0) := by
    simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', star_neg, star_one, hInv_star, mul_one]
    ring
  apply sub_eq_zero.mp
  rcases qubit_cases_s3 p with rfl | rfl <;> rcases qubit_cases_s3 q with rfl | rfl
  · let L00 : CMatrix Qubit Qubit := fun b1 b2 => ω (0, b1) (0, b2)
    change ((UB * V0) * L00 * (UB * V0)ᴴ) 0 0 - ((UB * V0) * L00 * (UB * V0)ᴴ) 1 1 = 0
    rw [hUB_V0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hAssoc : Hμ * Qᴴ * L00 * (Q * Hμᴴ) = Hμ * (Qᴴ * aliceBlock00 ω * Q) * Hμᴴ := by
      have hEqL : L00 = aliceBlock00 ω := rfl
      rw [hEqL]; simp only [Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff, hL0_Q]; simp
  · let L01 : CMatrix Qubit Qubit := fun b1 b2 => ω (0, b1) (1, b2)
    change ((UB * V0) * L01 * (UB * V1)ᴴ) 0 0 - ((UB * V0) * L01 * (UB * V1)ᴴ) 1 1 = 0
    rw [hUB_V0, hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    let M01 : CMatrix Qubit Qubit := Qᴴ * L01 * Q
    have hAssoc : Hμ * Qᴴ * L01 * (Q * (WQᴴ * Hμᴴ)) = Hμ * (M01 * WQᴴ) * Hμᴴ := by
      simp only [M01, Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff]
    have hN01 : (M01 * WQᴴ) 0 1 = M01 0 1 * star β := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_10, β]
    have hN10 : (M01 * WQᴴ) 1 0 = M01 1 0 * star α := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_01, α]
    rw [hN01, hN10]
    have hSk : M01 1 0 = -M01 0 1 := by linear_combination hM_skew 0 1
    rw [hSk]
    have hμ_ne : μ ≠ 0 := phase_ne_zero_s3 hμ_u
    have hC : star μ * star β - μ * star α = 0 := by
      have h1 : μ * (star μ * star β - μ * star α) = 0 := by
        calc μ * (star μ * star β - μ * star α)
            = (star μ * μ) * star β - (μ * μ) * star α := by ring
          _ = star β - (α * star β) * star α := by rw [hμ_u, hμ_sq, one_mul]
          _ = star β - (star α * α) * star β := by ring
          _ = 0 := by rw [hα_u]; ring
      exact (mul_eq_zero.mp h1).resolve_left hμ_ne
    calc (2 * (invS * invS)) * (star μ * (M01 0 1 * star β) + μ * (-M01 0 1 * star α))
        = (2 * (invS * invS)) * M01 0 1 * (star μ * star β - μ * star α) := by ring
      _ = 0 := by rw [hC, mul_zero]
  · let L10 : CMatrix Qubit Qubit := fun b1 b2 => ω (1, b1) (0, b2)
    change ((UB * V1) * L10 * (UB * V0)ᴴ) 0 0 - ((UB * V1) * L10 * (UB * V0)ᴴ) 1 1 = 0
    rw [hUB_V0, hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let M10 : CMatrix Qubit Qubit := Qᴴ * L10 * Q
    have hAssoc : Hμ * WQ * Qᴴ * L10 * (Q * Hμᴴ) = Hμ * (WQ * M10) * Hμᴴ := by
      simp only [M10, Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff]
    have hN01 : (WQ * M10) 0 1 = α * M10 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hWQ_01, α]
    have hN10 : (WQ * M10) 1 0 = β * M10 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hWQ_10, β]
    rw [hN01, hN10]
    have hSk : M10 1 0 = -M10 0 1 := by linear_combination hM_skew 1 0
    rw [hSk]
    have hμ_ne : μ ≠ 0 := phase_ne_zero_s3 hμ_u
    have hC : star μ * α - μ * β = 0 := by
      have h1 : μ * (star μ * α - μ * β) = 0 := by
        calc μ * (star μ * α - μ * β)
            = (star μ * μ) * α - (μ * μ) * β := by ring
          _ = α - (α * star β) * β := by rw [hμ_u, hμ_sq, one_mul]
          _ = α - α * (star β * β) := by ring
          _ = 0 := by rw [hβ_u]; ring
      exact (mul_eq_zero.mp h1).resolve_left hμ_ne
    calc (2 * (invS * invS)) * (star μ * (α * M10 0 1) + μ * (β * -M10 0 1))
        = (2 * (invS * invS)) * M10 0 1 * (star μ * α - μ * β) := by ring
      _ = 0 := by rw [hC, mul_zero]
  · let L11 : CMatrix Qubit Qubit := fun b1 b2 => ω (1, b1) (1, b2)
    change ((UB * V1) * L11 * (UB * V1)ᴴ) 0 0 - ((UB * V1) * L11 * (UB * V1)ᴴ) 1 1 = 0
    rw [hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hL11 : L11 = aliceBlock00 ω := by ext b1 b2; exact (hEqA b1 b2).symm
    have hAssoc : Hμ * WQ * Qᴴ * L11 * (Q * (WQᴴ * Hμᴴ)) =
        Hμ * (WQ * (Qᴴ * aliceBlock00 ω * Q) * WQᴴ) * Hμᴴ := by
      rw [hL11]; simp only [Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff, hL0_Q]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      hWQ_01, hWQ_10]

omit [Nonempty B] in
/-- **`TwoBranchB → FullRotatedEquatorB`:**
If column `col` of `W` splits into Alice-input branches `p = 0` (`A0 r a * V0 b q`) and `p = 1`
(`A1 r a * V1 b q`) with `V0 * L0 * V0ᴴ = V1 * L0 * V1ᴴ` and `ω(0,0;0,1) ≠ 0`, then
`FullRotatedEquatorB (W * (ω ⊗ₖ matUnit col col) * Wᴴ)` holds! -/
theorem b1_case4_twoBranchB_fullEq
    (ω : CMatrix Path Path) (hHerm : ω.IsHermitian)
    (hEqA : EquatorA ω) (hEqB : EquatorB ω)
    (hL0_nb : ω (0, 0) (0, 1) ≠ 0)
    (W : Circuit B) (col : Bus B)
    (A0 A1 : Bus B → Qubit → ℂ) (V0 V1 : CMatrix Qubit Qubit)
    (hV0_1 : V0ᴴ * V0 = 1) (hV0_2 : V0 * V0ᴴ = 1)
    (hV1_1 : V1ᴴ * V1 = 1) (hV1_2 : V1 * V1ᴴ = 1)
    (hComm : V0 * aliceBlock00 ω * V0ᴴ = V1 * aliceBlock00 ω * V1ᴴ)
    (hCol : ∀ (r : Bus B) (a b p q : Qubit),
      case4Block W r col (a, b) (p, q) =
        if p = 0 then A0 r a * V0 b q else A1 r a * V1 b q) :
    FullRotatedEquatorB (W * (ω ⊗ₖ matUnit col col) * Wᴴ) := by
  obtain ⟨UB, hUB1, hUB2, hRot⟩ :=
    exists_UB_of_comm_nonbal_L0_s3 ω hHerm hEqA hEqB hL0_nb V0 V1 hV0_1 hV0_2 hV1_1 hV1_2 hComm
  refine ⟨UB, hUB1, hUB2, fun r1 r2 a1 a2 => ?_⟩
  have hX_blk (x y : Path) :
      case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 x y =
        (case4Block W r1 col * ω * (case4Block W r2 col)ᴴ) x y := by
    simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single col]
    · congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single col]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ col)).elim
    · intro k _ hk
      have hZ : (∑ z : Whole (Bus B),
          W (x, r1) z * (ω z.1 y' * if z.2 = col ∧ k = col then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun z _ => by simp [hk]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ col)).elim
  have hXeq : case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 =
      case4Block W r1 col * ω * (case4Block W r2 col)ᴴ := by
    ext x y; exact hX_blk x y
  rw [hXeq]
  have hAssoc (c : Qubit) :
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * (case4Block W r1 col * ω * (case4Block W r2 col)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (a1, c) (a2, c) =
      ((((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r1 col) * ω *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r2 col)ᴴ) (a1, c) (a2, c) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc 0, hAssoc 1]
  have hLeft (r : Bus B) (a c p q : Qubit) :
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r col) (a, c) (p, q) =
        if p = 0 then A0 r a * (UB * V0) c q else A1 r a * (UB * V1) c q := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a]
    · rcases qubit_cases_s3 p with rfl | rfl
      · simp only [↓reduceIte, one_mul, hCol r a _ 0 q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      · simp only [↓reduceIte, one_ne_zero, one_mul, hCol r a _ 1 q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    · intro x _ hx; exact Finset.sum_eq_zero fun d _ => by simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ a)).elim
  let W0 : CMatrix Qubit Qubit := UB * V0
  let W1 : CMatrix Qubit Qubit := UB * V1
  have hEval (c : Qubit) :
      ((((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r1 col) * ω *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r2 col)ᴴ) (a1, c) (a2, c) =
      ∑ p1 : Qubit, ∑ p2 : Qubit,
        let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ω (p1, b1) (p2, b2)
        (if p1 = 0 then A0 r1 a1 else A1 r1 a1) * star (if p2 = 0 then A0 r2 a2 else A1 r2 a2) *
        (((if p1 = 0 then W0 else W1) * Lpq * (if p2 = 0 then W0 else W1)ᴴ) c c) := by
    let F1 : CMatrix Path Path := ((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r1 col
    let F2 : CMatrix Path Path := ((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block W r2 col
    have hL1 (p q : Qubit) : F1 (a1, c) (p, q) = if p = 0 then A0 r1 a1 * W0 c q else A1 r1 a1 * W1 c q :=
      hLeft r1 a1 c p q
    have hL2 (p q : Qubit) : F2 (a2, c) (p, q) = if p = 0 then A0 r2 a2 * W0 c q else A1 r2 a2 * W1 c q :=
      hLeft r2 a2 c p q
    change (F1 * ω * F2ᴴ) (a1, c) (a2, c) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      hL1, hL2, ↓reduceIte, one_ne_zero, star_mul']
    ring
  rw [hEval 0, hEval 1]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  dsimp only
  congr 1
  have hR := hRot p1 p2
  rcases qubit_cases_s3 p1 with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;>
    simpa [W0, W1] using hR

end Case4Step3Return

/-! ## Part 3: Circuit, Block, Adjoint & Positivity Helpers -/

section Case4Step3Helpers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_mul_s3 (U V : Circuit B) (r m : Bus B) :
    case4Block (U * V) r m = ∑ k : Bus B, case4Block U r k * case4Block V k m := by
  ext p q
  simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  rw [Finset.sum_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_adj_s3 (U : Circuit B) (r m : Bus B) :
    case4Block Uᴴ r m = (case4Block U m r)ᴴ := by
  ext p q; rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftA_s3 (g : SiteGate B) (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftA g) r m (a, b) (p, q) =
      if b = q then g (a, r) (p, m) else 0 := by
  simp [case4Block, localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftB_s3 (h : SiteGate B) (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftB h) r m (a, b) (p, q) =
      if a = p then h (b, r) (q, m) else 0 := by
  simp [case4Block, localLiftB, bgLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftA_mul_s3 (g : SiteGate B) (W : Circuit B)
    (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftA g * W) r m (a, b) (p, q) =
      ∑ k : Bus B, ∑ c : Qubit, g (a, r) (c, k) * case4Block W k m (c, b) (p, q) := by
  rw [case4Block_mul_s3]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [case4Block_localLiftA_s3, if_pos rfl]
  · intro d _ hd; rw [case4Block_localLiftA_s3, if_neg hd.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ b)).elim

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftB_mul_s3 (h : SiteGate B) (W : Circuit B)
    (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftB h * W) r m (a, b) (p, q) =
      ∑ k : Bus B, ∑ d : Qubit, h (b, r) (d, k) * case4Block W k m (a, d) (p, q) := by
  rw [case4Block_mul_s3]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun d _ => by rw [case4Block_localLiftB_s3, if_pos rfl]
  · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by rw [case4Block_localLiftB_s3, if_neg hc.symm, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ a)).elim

omit [Nonempty B] in
private lemma partialTraceRight_offdiag_s3 (W : Circuit B) (S : CMatrix Path Path) (m1 m2 : Bus B) :
    partialTraceRight (W * (S ⊗ₖ matUnit m1 m2) * Wᴴ) =
      ∑ r : Bus B, case4Block W r m1 * S * (case4Block W r m2)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, matUnit, case4Block]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single m2]
  · congr 1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single m1]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ m1)).elim
  · intro x _ hx
    have hZ : (∑ y : Whole (Bus B),
        W (p, r) y * (S y.1 b * if y.2 = m1 ∧ x = m2 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [hx]
    rw [hZ, zero_mul]
  · intro h; exact (h (Finset.mem_univ m2)).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def adjLetter : LocalLetter B → LocalLetter B
  | .siteA g => .siteA gᴴ
  | .siteB h => .siteB hᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma adjLetter_toMatrix (l : LocalLetter B) :
    (adjLetter l).toMatrix = (l.toMatrix)ᴴ := by
  cases l with
  | siteA g =>
    ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
    simp only [adjLetter, LocalLetter.toMatrix, localLiftA, agLayout, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk, eq_comm]
    split_ifs <;> simp
  | siteB h =>
    ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
    simp only [adjLetter, LocalLetter.toMatrix, localLiftB, bgLayout, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk, eq_comm]
    split_ifs <;> simp

omit [Nonempty B] in
private lemma localCircuit_adj_word (w : List (LocalLetter B)) :
    localCircuit (w.reverse.map adjLetter) = (localCircuit w)ᴴ := by
  induction w with
  | nil => simp [localCircuit]
  | cons l rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, localCircuit_append]
    simp only [localCircuit, Matrix.one_mul, adjLetter_toMatrix, ih, Matrix.conjTranspose_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma L0_trace_ne_zero (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqA : EquatorA ω.matrix) :
    (aliceBlock00 ω.matrix) 0 0 + (aliceBlock00 ω.matrix) 1 1 ≠ 0 := by
  have hL0 := b1_case4_L0_posDef_of_ker ω hKer hEqA
  have hP0 := hL0.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
  have hP1 := hL0.dotProduct_mulVec_pos (x := ![0, 1]) (by intro h; have := congrFun h 1; simp at this)
  have hV0 : star (![1, 0] : Qubit → ℂ) ⬝ᵥ (aliceBlock00 ω.matrix).mulVec ![1, 0] =
      (aliceBlock00 ω.matrix) 0 0 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hV1 : star (![0, 1] : Qubit → ℂ) ⬝ᵥ (aliceBlock00 ω.matrix).mulVec ![0, 1] =
      (aliceBlock00 ω.matrix) 1 1 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hV0] at hP0; rw [hV1] at hP1
  intro hZ
  have hSumPos : (0 : ℂ) < (aliceBlock00 ω.matrix) 0 0 + (aliceBlock00 ω.matrix) 1 1 := add_pos hP0 hP1
  rw [hZ] at hSumPos
  exact lt_irrefl 0 hSumPos

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma R0_trace_ne_zero (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqB : EquatorB ω.matrix) :
    (bobBlock00 ω.matrix) 0 0 + (bobBlock00 ω.matrix) 1 1 ≠ 0 := by
  have hR0 := b1_case4_R0_posDef_of_ker ω hKer hEqB
  have hP0 := hR0.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
  have hP1 := hR0.dotProduct_mulVec_pos (x := ![0, 1]) (by intro h; have := congrFun h 1; simp at this)
  have hV0 : star (![1, 0] : Qubit → ℂ) ⬝ᵥ (bobBlock00 ω.matrix).mulVec ![1, 0] =
      (bobBlock00 ω.matrix) 0 0 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hV1 : star (![0, 1] : Qubit → ℂ) ⬝ᵥ (bobBlock00 ω.matrix).mulVec ![0, 1] =
      (bobBlock00 ω.matrix) 1 1 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hV0] at hP0; rw [hV1] at hP1
  intro hZ
  have hSumPos : (0 : ℂ) < (bobBlock00 ω.matrix) 0 0 + (bobBlock00 ω.matrix) 1 1 := add_pos hP0 hP1
  rw [hZ] at hSumPos
  exact lt_irrefl 0 hSumPos

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma L0_ne_zero (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqA : EquatorA ω.matrix) :
    aliceBlock00 ω.matrix ≠ 0 := by
  intro hZ
  apply L0_trace_ne_zero ω hKer hEqA
  simp [hZ]

private lemma localLiftA_adj_mem_s3 (ctx : QuantumContext B) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) : localLiftA gᴴ ∈ ctx.G := by
  have hAdj : localLiftA gᴴ = (localLiftA g)ᴴ := adjLetter_toMatrix (.siteA g)
  rw [hAdj]
  exact ctx.hG_adj _ hg

private lemma localLiftB_adj_mem_s3 (ctx : QuantumContext B) (h : SiteGate B)
    (hh : localLiftB h ∈ ctx.G) : localLiftB hᴴ ∈ ctx.G := by
  have hAdj : localLiftB hᴴ = (localLiftB h)ᴴ := adjLetter_toMatrix (.siteB h)
  rw [hAdj]
  exact ctx.hG_adj _ hh

omit [Nonempty B] in
private lemma localLiftA_unitary_s3 (g : SiteGate B) (hU : (localLiftA g)ᴴ * localLiftA g = 1) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  have h1 : gᴴ * g = 1 := by
    ext ⟨a1, r1⟩ ⟨a2, r2⟩
    have h := congrFun (congrFun hU ((a1, 0), r1)) ((a2, 0), r2)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at h ⊢
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)] at h
    have hSimp : (∑ x : Path, ∑ r : Bus B,
        star (localLiftA g (x, r) ((a1, 0), r1)) * localLiftA g (x, r) ((a2, 0), r2)) =
        ∑ r : Bus B, ∑ c : Qubit, star (g (c, r) (a1, r1)) * g (c, r) (a2, r2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single 0]
      · simp [localLiftA, agLayout, Matrix.kroneckerMap_apply]
      · intro d _ hd; simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, hd]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    rw [hSimp] at h
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm]
    simpa [and_true] using h
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

omit [Nonempty B] in
private lemma localLiftB_unitary_s3 (h : SiteGate B) (hU : (localLiftB h)ᴴ * localLiftB h = 1) :
    hᴴ * h = 1 ∧ h * hᴴ = 1 := by
  have h1 : hᴴ * h = 1 := by
    ext ⟨b1, r1⟩ ⟨b2, r2⟩
    have h0 := congrFun (congrFun hU ((0, b1), r1)) ((0, b2), r2)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at h0 ⊢
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)] at h0
    have hSimp : (∑ x : Path, ∑ r : Bus B,
        star (localLiftB h (x, r) ((0, b1), r1)) * localLiftB h (x, r) ((0, b2), r2)) =
        ∑ r : Bus B, ∑ d : Qubit, star (h (d, r) (b1, r1)) * h (d, r) (b2, r2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single 0]
      · refine Finset.sum_congr rfl fun d _ => by
          simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply]
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by
          simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, hc]
      · intro hm; exact (hm (Finset.mem_univ 0)).elim
    rw [hSimp] at h0
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm]
    simpa [true_and] using h0
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Norm-saturation helper: if a unitary matrix `W` already has squared-norm sum `= 1` in row `i`
over a subset `S` of columns, then every entry outside `S` in row `i` is `0`! -/
private lemma unitary_row_zero_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : CMatrix ι ι) (hW2 : W * Wᴴ = 1) (i : ι) (S : Finset ι)
    (hSat : ∑ j ∈ S, W i j * star (W i j) = 1) :
    ∀ j : ι, j ∉ S → W i j = 0 := by
  have hTot : ∑ j : ι, W i j * star (W i j) = 1 := by
    have h := congrFun (congrFun hW2 i) i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSplit := (Finset.sum_sdiff (Finset.subset_univ S) (f := fun j => W i j * star (W i j)))
  rw [hSat, hTot] at hSplit
  have hRest : ∑ j ∈ Finset.univ \ S, W i j * star (W i j) = 0 := by
    linear_combination hSplit
  have hRe : ∑ j ∈ Finset.univ \ S, Complex.normSq (W i j) = 0 := by
    have h0 := congrArg Complex.re hRest
    simpa [Complex.re_sum, Complex.star_def, Complex.mul_conj] using h0
  intro j hj
  have hMem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hNS : Complex.normSq (W i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hRe j hMem
  exact Complex.normSq_eq_zero.mp hNS

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma isZMonomial_conjTranspose {U : CMatrix Qubit Qubit} (h : IsZMonomial2x2 U) :
    IsZMonomial2x2 Uᴴ := by
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · left; exact ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
  · right; exact ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩

end Case4Step3Helpers

/-! ## Part 4: Component Split (`HasBReach` / `HasAReach`) & Complete Case I (`¬ HasBReach`) Closure -/

section Case4Step3CaseI

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A column `m` of a site gate `g` is split if no single output bus holds all entries of column `m`. -/
def IsSplitCol (g : SiteGate B) (m : Bus B) : Prop :=
  ¬ ∃ (r : Bus B) (U : CMatrix Qubit Qubit),
    ∀ (a c : Qubit) (r' : Bus B), g (c, r') (a, m) = if r' = r then U c a else 0

/-- `HasBReach ctx m`: `m` lies in a `G_A ∪ G_B`-connected component containing at least one `SplitB` bus. -/
inductive HasBReach (ctx : QuantumContext B) : Bus B → Prop
  | base {m : Bus B} (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hSp : IsSplitCol h m) :
      HasBReach ctx m
  | stepA {m r : Bus B} (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (a c : Qubit) (hNz : g (c, r) (a, m) ≠ 0) : HasBReach ctx m → HasBReach ctx r
  | stepB {m r : Bus B} (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
      (b d : Qubit) (hNz : h (d, r) (b, m) ≠ 0) : HasBReach ctx m → HasBReach ctx r

/-- `HasAReach ctx m`: `m` lies in a `G_A ∪ G_B`-connected component containing at least one `SplitA` bus. -/
inductive HasAReach (ctx : QuantumContext B) : Bus B → Prop
  | base {m : Bus B} (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hSp : IsSplitCol g m) :
      HasAReach ctx m
  | stepA {m r : Bus B} (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (a c : Qubit) (hNz : g (c, r) (a, m) ≠ 0) : HasAReach ctx m → HasAReach ctx r
  | stepB {m r : Bus B} (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
      (b d : Qubit) (hNz : h (d, r) (b, m) ≠ 0) : HasAReach ctx m → HasAReach ctx r

private lemma hasBReach_stepA_rev {ctx : QuantumContext B} {m r : Bus B}
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (a c : Qubit) (hNz : g (c, r) (a, m) ≠ 0)
    (hr : HasBReach ctx r) : HasBReach ctx m :=
  HasBReach.stepA gᴴ (localLiftA_adj_mem_s3 ctx g hg) c a
    (by simpa [Matrix.conjTranspose_apply] using star_ne_zero.mpr hNz) hr

private lemma hasBReach_stepB_rev {ctx : QuantumContext B} {m r : Bus B}
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (b d : Qubit) (hNz : h (d, r) (b, m) ≠ 0)
    (hr : HasBReach ctx r) : HasBReach ctx m :=
  HasBReach.stepB hᴴ (localLiftB_adj_mem_s3 ctx h hh) d b
    (by simpa [Matrix.conjTranspose_apply] using star_ne_zero.mpr hNz) hr

private lemma hasAReach_stepA_rev {ctx : QuantumContext B} {m r : Bus B}
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (a c : Qubit) (hNz : g (c, r) (a, m) ≠ 0)
    (hr : HasAReach ctx r) : HasAReach ctx m :=
  HasAReach.stepA gᴴ (localLiftA_adj_mem_s3 ctx g hg) c a
    (by simpa [Matrix.conjTranspose_apply] using star_ne_zero.mpr hNz) hr

private lemma hasAReach_stepB_rev {ctx : QuantumContext B} {m r : Bus B}
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (b d : Qubit) (hNz : h (d, r) (b, m) ≠ 0)
    (hr : HasAReach ctx r) : HasAReach ctx m :=
  HasAReach.stepB hᴴ (localLiftB_adj_mem_s3 ctx h hh) d b
    (by simpa [Matrix.conjTranspose_apply] using star_ne_zero.mpr hNz) hr

omit [Nonempty B] in
/-- Column dichotomy from `IsR3EquatorGate`: every column `m` is either `Mono` (unitary on one bus)
or `Split` (`IsSplitCol` with partner `m' ≠ m` and two distinct outputs `k0 ≠ k1`). -/
private lemma isR3EquatorGate_col_dichotomy
    (g : SiteGate B) (hg : IsR3EquatorGate g) (m : Bus B) :
    (∃ (r : Bus B) (U : CMatrix Qubit Qubit),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (a c : Qubit) (r' : Bus B), g (c, r') (a, m) = if r' = r then U c a else 0) ∨
    (IsSplitCol g m ∧
      ∃ (m' k0 k1 : Bus B) (s : Qubit) (α β γ δ : ℂ),
        m' ≠ m ∧ k0 ≠ k1 ∧
        star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
        α * δ + β * γ = 0 ∧
        (∀ c r', g (c, r') (0, m) = if c = s ∧ r' = k0 then α else 0) ∧
        (∀ c r', g (c, r') (1, m) = if c = s ∧ r' = k1 then β else 0) ∧
        (∀ c r', g (c, r') (0, m') = if c ≠ s ∧ r' = k0 then γ else 0) ∧
        (∀ c r', g (c, r') (1, m') = if c ≠ s ∧ r' = k1 then δ else 0)) := by
  obtain ⟨isM, hM, hS⟩ := hg
  by_cases hm : isM m
  · left; exact hM m hm
  · right
    obtain ⟨m', k0, k1, s, α, β, γ, δ, _, hne, hk01, hα, hβ, hγ, hδ, hRel, h0m, h1m, h0p, h1p⟩ :=
      hS m hm
    refine ⟨?_, m', k0, k1, s, α, β, γ, δ, hne, hk01, hα, hβ, hγ, hδ, hRel, h0m, h1m, h0p, h1p⟩
    rintro ⟨r, U, hU⟩
    have h0 : k0 = r := by
      by_contra h0ne
      have hz := hU 0 s k0
      rw [h0m s k0, if_pos ⟨rfl, rfl⟩, if_neg h0ne] at hz
      exact phase_ne_zero_s3 hα hz
    have h1 : k1 = r := by
      by_contra h1ne
      have hz := hU 1 s k1
      rw [h1m s k1, if_pos ⟨rfl, rfl⟩, if_neg h1ne] at hz
      exact phase_ne_zero_s3 hβ hz
    exact hk01 (h0.trans h1.symm)

omit [Nonempty B] in
private lemma unitary_col_has_nonzero (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (a : Qubit) :
    ∃ c : Qubit, U c a ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  have h := congrFun (congrFun hU1 a) a
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h

/-- If `¬ HasBReach ctx m` and `localLiftB h ∈ ctx.G`, then `h` acts as `MonoB` on `m` and its
output bus `r` also satisfies `¬ HasBReach ctx r`. -/
private lemma monoB_of_not_hasBReach
    (ctx : QuantumContext B) (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    {m : Bus B} (hNB : ¬ HasBReach ctx m) (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) :
    ∃ (r : Bus B) (V : CMatrix Qubit Qubit),
      ¬ HasBReach ctx r ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ (b d : Qubit) (r' : Bus B), h (d, r') (b, m) = if r' = r then V d b else 0 := by
  rcases isR3EquatorGate_col_dichotomy h (hGenB h hh) m with
    ⟨r, V, hV1, hV2, hCol⟩ | ⟨hSp, _⟩
  · refine ⟨r, V, ?_, hV1, hV2, hCol⟩
    intro hr
    obtain ⟨d, hd⟩ := unitary_col_has_nonzero V hV1 0
    have hNz : h (d, r) (0, m) ≠ 0 := by rw [hCol 0 d r, if_pos rfl]; exact hd
    exact hNB (hasBReach_stepB_rev h hh 0 d hNz hr)
  · exact (hNB (HasBReach.base h hh hSp)).elim

/-- If `¬ HasAReach ctx m` and `localLiftA g ∈ ctx.G`, then `g` acts as `MonoA` on `m` and its
output bus `r` also satisfies `¬ HasAReach ctx r`. -/
private lemma monoA_of_not_hasAReach
    (ctx : QuantumContext B) (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    {m : Bus B} (hNA : ¬ HasAReach ctx m) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (r : Bus B) (U : CMatrix Qubit Qubit),
      ¬ HasAReach ctx r ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (a c : Qubit) (r' : Bus B), g (c, r') (a, m) = if r' = r then U c a else 0 := by
  rcases isR3EquatorGate_col_dichotomy g (hGenA g hg) m with
    ⟨r, U, hU1, hU2, hCol⟩ | ⟨hSp, _⟩
  · refine ⟨r, U, ?_, hU1, hU2, hCol⟩
    intro hr
    obtain ⟨c, hc⟩ := unitary_col_has_nonzero U hU1 0
    have hNz : g (c, r) (0, m) ≠ 0 := by rw [hCol 0 c r, if_pos rfl]; exact hc
    exact hNA (hasAReach_stepA_rev g hg 0 c hNz hr)
  · exact (hNA (HasAReach.base g hg hSp)).elim

/-- `SplitA`-witness at bus `m` inside a `¬ HasBReach` component:
a circuit `S ∈ ctx.G` mapping `(m, m') ↦ (r0, r1)` as an exact Alice split with constant Bob
unitaries `V` on `m` and `V'` on `m'`, and `¬ HasBReach ctx m'`. -/
private def HasSplitAWitness (ctx : QuantumContext B) (m : Bus B) : Prop :=
  ∃ (S : Circuit B) (m' r0 r1 : Bus B) (p0 sA : Qubit) (α β γ δ : ℂ)
    (V V' : CMatrix Qubit Qubit),
    S ∈ ctx.G ∧ m' ≠ m ∧ r0 ≠ r1 ∧ ¬ HasBReach ctx m' ∧
    star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
    α * δ + β * γ = 0 ∧
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V'ᴴ * V' = 1 ∧ V' * V'ᴴ = 1 ∧
    (∀ r a b p q, case4Block S r m (a, b) (p, q) =
      if a = sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then α else β) * V b q else 0) ∧
    (∀ r a b p q, case4Block S r m' (a, b) (p, q) =
      if a ≠ sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then γ else δ) * V' b q else 0)

/-- Row-saturation for a `HasSplitAWitness`: no column `k ∉ {m, m'}` has any nonzero entry on rows
`r0` or `r1`. -/
private lemma splitAWitness_row_zero_outside
    (ctx : QuantumContext B) {S : Circuit B} (hS : S ∈ ctx.G)
    {m m' r0 r1 : Bus B} (hm' : m' ≠ m) (hr01 : r0 ≠ r1) {p0 sA : Qubit}
    {α β γ δ : ℂ} (hα : star α * α = 1) (hβ : star β * β = 1)
    (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    {V V' : CMatrix Qubit Qubit} (hV2 : V * Vᴴ = 1) (hV'2 : V' * V'ᴴ = 1)
    (hSm : ∀ r a b p q, case4Block S r m (a, b) (p, q) =
      if a = sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then α else β) * V b q else 0)
    (hSm' : ∀ r a b p q, case4Block S r m' (a, b) (p, q) =
      if a ≠ sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then γ else δ) * V' b q else 0)
    {r : Bus B} (hr : r = r0 ∨ r = r1) {k : Bus B} (hkm : k ≠ m) (hkm' : k ≠ m') :
    case4Block S r k = 0 := by
  have hS2 : S * Sᴴ = 1 := (ctx.hG_unit S hS).2
  ext ⟨a, b⟩ ⟨p, q⟩
  change S ((a, b), r) ((p, q), k) = 0
  let tgtP : Qubit := if r = r0 then p0 else 1 - p0
  let colTgt : Bus B := if a = sA then m else m'
  let Sset : Finset (Whole (Bus B)) := Finset.univ.image fun q' : Qubit => ((tgtP, q'), colTgt)
  have hSat : ∑ j ∈ Sset, S ((a, b), r) j * star (S ((a, b), r) j) = 1 := by
    have hInj : Function.Injective (fun q' : Qubit => ((tgtP, q'), colTgt)) := fun x y hxy => by
      injection hxy with h1 _; injection h1 with _ h2
    rw [Finset.sum_image (fun x _ y _ h => hInj h)]
    by_cases ha : a = sA
    · rcases hr with hrEq | hrEq
      · have hα' : α * star α = 1 := by simpa [mul_comm] using hα
        have hVbb : ∑ q' : Qubit, V b q' * star (V b q') = 1 := by
          have h := congrFun (congrFun hV2 b) b
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hTerm (q' : Qubit) : S ((a, b), r) ((tgtP, q'), colTgt) = α * V b q' := by
          have h := hSm r a b tgtP q'
          simpa [case4Block, tgtP, colTgt, ha, hrEq] using h
        calc ∑ q' : Qubit, S ((a, b), r) ((tgtP, q'), colTgt) * star (S ((a, b), r) ((tgtP, q'), colTgt))
            = (α * star α) * ∑ q' : Qubit, V b q' * star (V b q') := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => by rw [hTerm q', star_mul']; ring
          _ = 1 := by rw [hα', hVbb, mul_one]
      · have hβ' : β * star β = 1 := by simpa [mul_comm] using hβ
        have hVbb : ∑ q' : Qubit, V b q' * star (V b q') = 1 := by
          have h := congrFun (congrFun hV2 b) b
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hTerm (q' : Qubit) : S ((a, b), r) ((tgtP, q'), colTgt) = β * V b q' := by
          have h := hSm r a b tgtP q'
          simpa [case4Block, tgtP, colTgt, ha, hrEq, hr01.symm] using h
        calc ∑ q' : Qubit, S ((a, b), r) ((tgtP, q'), colTgt) * star (S ((a, b), r) ((tgtP, q'), colTgt))
            = (β * star β) * ∑ q' : Qubit, V b q' * star (V b q') := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => by rw [hTerm q', star_mul']; ring
          _ = 1 := by rw [hβ', hVbb, mul_one]
    · rcases hr with hrEq | hrEq
      · have hγ' : γ * star γ = 1 := by simpa [mul_comm] using hγ
        have hVbb : ∑ q' : Qubit, V' b q' * star (V' b q') = 1 := by
          have h := congrFun (congrFun hV'2 b) b
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hTerm (q' : Qubit) : S ((a, b), r) ((tgtP, q'), colTgt) = γ * V' b q' := by
          have h := hSm' r a b tgtP q'
          simpa [case4Block, tgtP, colTgt, ha, hrEq] using h
        calc ∑ q' : Qubit, S ((a, b), r) ((tgtP, q'), colTgt) * star (S ((a, b), r) ((tgtP, q'), colTgt))
            = (γ * star γ) * ∑ q' : Qubit, V' b q' * star (V' b q') := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => by rw [hTerm q', star_mul']; ring
          _ = 1 := by rw [hγ', hVbb, mul_one]
      · have hδ' : δ * star δ = 1 := by simpa [mul_comm] using hδ
        have hVbb : ∑ q' : Qubit, V' b q' * star (V' b q') = 1 := by
          have h := congrFun (congrFun hV'2 b) b
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hTerm (q' : Qubit) : S ((a, b), r) ((tgtP, q'), colTgt) = δ * V' b q' := by
          have h := hSm' r a b tgtP q'
          simpa [case4Block, tgtP, colTgt, ha, hrEq, hr01.symm] using h
        calc ∑ q' : Qubit, S ((a, b), r) ((tgtP, q'), colTgt) * star (S ((a, b), r) ((tgtP, q'), colTgt))
            = (δ * star δ) * ∑ q' : Qubit, V' b q' * star (V' b q') := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => by rw [hTerm q', star_mul']; ring
          _ = 1 := by rw [hδ', hVbb, mul_one]
  have hNotMem : ((p, q), k) ∉ Sset := by
    intro hMem
    rcases Finset.mem_image.mp hMem with ⟨q', _, hEq⟩
    have hk : colTgt = k := congrArg Prod.snd hEq
    by_cases ha : a = sA
    · simp only [colTgt, if_pos ha] at hk; exact hkm hk.symm
    · simp only [colTgt, if_neg ha] at hk; exact hkm' hk.symm
  have _ := hm'
  exact unitary_row_zero_outside S hS2 ((a, b), r) Sset hSat ((p, q), k) hNotMem

/-- **Core Lemma of Pillar 1 (`SplitA`-Witness Monomial & Proportionality Lock):**
If bus `m` carries a `SplitA`-witness `S` (partner `m' ≠ m`) and `g ∈ G_A` acts as `MonoA(U)` on `m`
(`m ↦ m_out`), then:
1. `g` MUST also act as `MonoA(U')` on `m'` (`m' ↦ m'_out`),
2. `∃ c, star c * c = 1 ∧ U' = c • U`, and
3. `IsZMonomial2x2 U` (and `IsZMonomial2x2 U'`)! -/
private lemma splitAWitness_monoA_lock
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    {m : Bus B} {S : Circuit B} {m' r0 r1 : Bus B} {p0 sA : Qubit} {α β γ δ : ℂ}
    {V V' : CMatrix Qubit Qubit}
    (hS : S ∈ ctx.G) (hm' : m' ≠ m) (hr01 : r0 ≠ r1)
    (hα : star α * α = 1) (hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hRel : α * δ + β * γ = 0)
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) (hV'1 : V'ᴴ * V' = 1) (hV'2 : V' * V'ᴴ = 1)
    (hSm : ∀ r a b p q, case4Block S r m (a, b) (p, q) =
      if a = sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then α else β) * V b q else 0)
    (hSm' : ∀ r a b p q, case4Block S r m' (a, b) (p, q) =
      if a ≠ sA ∧ ((r = r0 ∧ p = p0) ∨ (r = r1 ∧ p = 1 - p0)) then
        (if r = r0 then γ else δ) * V' b q else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (m_out : Bus B) (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hg_m : ∀ a c r', g (c, r') (a, m) = if r' = m_out then U c a else 0) :
    IsZMonomial2x2 U ∧
    ∃ (m'_out : Bus B) (U' : CMatrix Qubit Qubit) (c : ℂ),
      m'_out ≠ m_out ∧ star c * c = 1 ∧ U' = c • U ∧
      U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 ∧
      ∀ a c' r', g (c', r') (a, m') = if r' = m'_out then U' c' a else 0 := by
  have h1p0 : (1 - p0 : Qubit) ≠ p0 := sub_one_ne_self_s3 p0
  have h1sA : (1 - sA : Qubit) ≠ sA := sub_one_ne_self_s3 sA
  have hα_ne : α ≠ 0 := phase_ne_zero_s3 hα
  have hβ_ne : β ≠ 0 := phase_ne_zero_s3 hβ
  have hγ_ne : γ ≠ 0 := phase_ne_zero_s3 hγ
  have hδ_ne : δ ≠ 0 := phase_ne_zero_s3 hδ
  have hOutZero : ∀ r : Bus B, r = r0 ∨ r = r1 → ∀ k : Bus B, k ≠ m → k ≠ m' →
      case4Block S r k = 0 := fun r hr k hkm hkm' =>
    splitAWitness_row_zero_outside ctx hS hm' hr01 hα hβ hγ hδ hV2 hV'2 hSm hSm' hr hkm hkm'
  -- Compute `case4Block (localLiftA g * Sᴴ) r r0` and `r r1`!
  let W1 : Circuit B := localLiftA g * Sᴴ
  have hW1 : W1 ∈ ctx.G := ctx.hG_mul _ hg _ (ctx.hG_adj _ hS)
  have hW1_blk (r rIn : Bus B) (hrIn : rIn = r0 ∨ rIn = r1) (a b p q : Qubit) :
      case4Block W1 r rIn (a, b) (p, q) =
        let pTgt := if rIn = r0 then p0 else 1 - p0
        let c1 := if rIn = r0 then star α else star β
        let c2 := if rIn = r0 then star γ else star δ
        (if p = sA then g (a, r) (pTgt, m) * c1 * star (V q b) else 0) +
        (if p ≠ sA then g (a, r) (pTgt, m') * c2 * star (V' q b) else 0) := by
    rw [case4Block_localLiftA_mul_s3]
    rw [← Finset.sum_subset (s₁ := {m, m'}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hm'.symm]
      have hTermM : (∑ c : Qubit, g (a, r) (c, m) * case4Block Sᴴ m rIn (c, b) (p, q)) =
          if p = sA then g (a, r) (if rIn = r0 then p0 else 1 - p0, m) *
            (if rIn = r0 then star α else star β) * star (V q b) else 0 := by
        rw [Finset.sum_eq_single (if rIn = r0 then p0 else 1 - p0)]
        · rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hSm rIn p q _ b]
          rcases hrIn with rfl | rfl
          · by_cases hp : p = sA
            · simp [hp, star_mul', mul_assoc]
            · simp [hp]
          · by_cases hp : p = sA
            · simp [hp, hr01.symm, star_mul', mul_assoc]
            · simp [hp]
        · intro c _ hc
          rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hSm rIn p q c b]
          rcases hrIn with rfl | rfl
          · simp only [↓reduceIte] at hc
            rw [if_neg (by rintro ⟨_, ⟨_, hEq⟩ | ⟨hEq, _⟩⟩; exact hc hEq; exact hr01 hEq), star_zero, mul_zero]
          · simp only [hr01.symm, ↓reduceIte] at hc
            rw [if_neg (by rintro ⟨_, ⟨hEq, _⟩ | ⟨_, hEq⟩⟩; exact hr01 hEq.symm; exact hc hEq), star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hTermM' : (∑ c : Qubit, g (a, r) (c, m') * case4Block Sᴴ m' rIn (c, b) (p, q)) =
          if p ≠ sA then g (a, r) (if rIn = r0 then p0 else 1 - p0, m') *
            (if rIn = r0 then star γ else star δ) * star (V' q b) else 0 := by
        rw [Finset.sum_eq_single (if rIn = r0 then p0 else 1 - p0)]
        · rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hSm' rIn p q _ b]
          rcases hrIn with rfl | rfl
          · by_cases hp : p = sA
            · simp [hp]
            · simp [hp, star_mul', mul_assoc]
          · by_cases hp : p = sA
            · simp [hp]
            · simp [hp, hr01.symm, star_mul', mul_assoc]
        · intro c _ hc
          rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hSm' rIn p q c b]
          rcases hrIn with rfl | rfl
          · simp only [↓reduceIte] at hc
            rw [if_neg (by rintro ⟨_, ⟨_, hEq⟩ | ⟨hEq, _⟩⟩; exact hc hEq; exact hr01 hEq), star_zero, mul_zero]
          · simp only [hr01.symm, ↓reduceIte] at hc
            rw [if_neg (by rintro ⟨_, ⟨hEq, _⟩ | ⟨_, hEq⟩⟩; exact hr01 hEq.symm; exact hc hEq), star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hTermM, hTermM']
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hOutZero rIn hrIn k hk.1 hk.2]
      simp
  -- Step 1: Compute `Tr_B` of `hAnn(W1)` on `E_{r0, r1}`!
  have hAnnW1 := (ctx.hAnn W1 hW1 (matUnit r0 r1) (hB1 r0 r1 hr01)).1
  rw [partialTraceRight_offdiag_s3] at hAnnW1
  have hTrB_eq (a1 a2 : Qubit) :
      (∑ b : Qubit, ∑ r : Bus B, (case4Block W1 r r0 * ctx.ω.matrix * (case4Block W1 r r1)ᴴ) (a1, b) (a2, b)) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have h := congrFun (congrFun hAnnW1 (a1, b)) (a2, b)
    simpa [Matrix.sum_apply] using h
  -- Note `Tr(Vᴴ L0 V) = Tr(L0)` and `Tr(V'ᴴ L0 V') = Tr(L0)`!
  have hTrL0 (Q : CMatrix Qubit Qubit) (hQ2 : Q * Qᴴ = 1) (aIn : Qubit) :
      ∑ b : Qubit, ∑ q1 : Qubit, ∑ q2 : Qubit, star (Q q1 b) * ctx.ω.matrix (aIn, q1) (aIn, q2) * Q q2 b =
        (aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1 := by
    have hEq (q1 q2 : Qubit) : ctx.ω.matrix (aIn, q1) (aIn, q2) = ctx.ω.matrix (0, q1) (0, q2) := by
      rcases qubit_cases_s3 aIn with rfl | rfl
      · rfl
      · exact (hEqA q1 q2).symm
    have hSum : (∑ b : Qubit, ∑ q1 : Qubit, ∑ q2 : Qubit,
        star (Q q1 b) * ctx.ω.matrix (aIn, q1) (aIn, q2) * Q q2 b) =
        ∑ q1 : Qubit, ∑ q2 : Qubit, ctx.ω.matrix (0, q1) (0, q2) * (∑ b : Qubit, Q q2 b * star (Q q1 b)) := by
      simp only [hEq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hSum]
    have hQent (q2 q1 : Qubit) : (∑ b : Qubit, Q q2 b * star (Q q1 b)) = if q2 = q1 then 1 else 0 := by
      have h := congrFun (congrFun hQ2 q2) q1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp only [hQent, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add, aliceBlock00]
  -- Also note: `g` on `m` hits ONLY `m_out`; check `g` on `m'` via `isR3EquatorGate_col_dichotomy`!
  rcases isR3EquatorGate_col_dichotomy g (hGenA g hg) m' with
    ⟨m'_out, U', hU'1, hU'2, hg_m'⟩ | ⟨_, _, k0', k1', s', α', β', γ', δ', _, hk01', hα', hβ', _, _, _, h0m', h1m', _, _⟩
  · -- `g` is `MonoA(U')` on `m'`!
    have hm'_out_ne : m'_out ≠ m_out := by
      intro hEq
      have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).1
      have hZeroU : Uᴴ * U' = 0 := by
        ext a1 a2
        have h0 := congrFun (congrFun hgU (a1, m)) (a2, m')
        rw [Matrix.one_apply, if_neg (fun h => hm'.symm (congrArg Prod.snd h))] at h0
        rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
          Finset.sum_eq_single m_out] at h0
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hg_m, hg_m', hEq] using h0
        · intro r _ hr; exact Finset.sum_eq_zero fun c _ => by simp [Matrix.conjTranspose_apply, hg_m, hr]
        · intro h; exact (h (Finset.mem_univ m_out)).elim
      have hU'0 : U' = 0 := by
        calc U' = (U * Uᴴ) * U' := by rw [hU2, Matrix.one_mul]
          _ = U * (Uᴴ * U') := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hZeroU, Matrix.mul_zero]
      have h1 := congrFun (congrFun hU'1 0) 0
      simp [hU'0] at h1
    -- Compute `hTrB_eq a1 a2` explicitly: `r = m_out` gives `star α * β * U a1 p0 * star (U a2 (1-p0)) * Tr(L0)`
    -- and `r = m'_out` gives `star γ * δ * U' a1 p0 * star (U' a2 (1-p0)) * Tr(L0)`!
    have hPhaseRel : star γ * δ = -(star α * β) := by
      have h1 : α * (star α * β) = β := by
        calc α * (star α * β) = (star α * α) * β := by ring
          _ = β := by rw [hα, one_mul]
      have h2 : γ * (star γ * δ) = δ := by
        calc γ * (star γ * δ) = (star γ * γ) * δ := by ring
          _ = δ := by rw [hγ, one_mul]
      have h3 : (α * γ) * (star γ * δ + star α * β) = 0 := by
        calc (α * γ) * (star γ * δ + star α * β)
            = α * (γ * (star γ * δ)) + γ * (α * (star α * β)) := by ring
          _ = α * δ + β * γ := by rw [h1, h2]; ring
          _ = 0 := hRel
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero hα_ne hγ_ne))
    have hE01_eq (a1 a2 : Qubit) :
        U a1 p0 * star (U a2 (1 - p0)) = U' a1 p0 * star (U' a2 (1 - p0)) := by
      have hTr := hTrB_eq a1 a2
      have hRowSum (b : Qubit) :
          (∑ r : Bus B, (case4Block W1 r r0 * ctx.ω.matrix * (case4Block W1 r r1)ᴴ) (a1, b) (a2, b)) =
          (case4Block W1 m_out r0 * ctx.ω.matrix * (case4Block W1 m_out r1)ᴴ) (a1, b) (a2, b) +
          (case4Block W1 m'_out r0 * ctx.ω.matrix * (case4Block W1 m'_out r1)ᴴ) (a1, b) (a2, b) := by
        rw [← Finset.sum_subset (s₁ := {m_out, m'_out}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hm'_out_ne.symm]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hZ : (∑ x : Path, case4Block W1 r r0 (a1, b) x * ctx.ω.matrix x y) = 0 :=
            Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
              rw [hW1_blk r r0 (Or.inl rfl) a1 b p q]
              simp [hg_m, hg_m', hr.1, hr.2]
          rw [hZ, zero_mul]
      simp only [hRowSum, Finset.sum_add_distrib] at hTr
      have hPart1 : (∑ b : Qubit, (case4Block W1 m_out r0 * ctx.ω.matrix * (case4Block W1 m_out r1)ᴴ) (a1, b) (a2, b)) =
          (star α * β) * (U a1 p0 * star (U a2 (1 - p0))) *
            ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) := by
        rw [← hTrL0 V hV2 sA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hB1 (p q : Qubit) : case4Block W1 m_out r0 (a1, b) (p, q) =
            if p = sA then U a1 p0 * star α * star (V q b) else 0 := by
          rw [hW1_blk m_out r0 (Or.inl rfl) a1 b p q]
          simp [hg_m, hg_m', hm'_out_ne.symm]
        have hB2 (p q : Qubit) : case4Block W1 m_out r1 (a2, b) (p, q) =
            if p = sA then U a2 (1 - p0) * star β * star (V q b) else 0 := by
          rw [hW1_blk m_out r1 (Or.inr rfl) a2 b p q]
          simp [hg_m, hg_m', hm'_out_ne.symm, hr01.symm]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single sA]
        · have hIn (q2 : Qubit) :
              (∑ p1 : Qubit, ∑ q1 : Qubit, case4Block W1 m_out r0 (a1, b) (p1, q1) * ctx.ω.matrix (p1, q1) (sA, q2)) =
              ∑ q1 : Qubit, (U a1 p0 * star α * star (V q1 b)) * ctx.ω.matrix (sA, q1) (sA, q2) := by
            rw [Finset.sum_eq_single sA]
            · refine Finset.sum_congr rfl fun q1 _ => by rw [hB1 sA q1, if_pos rfl]
            · intro p1 _ hp1; exact Finset.sum_eq_zero fun q1 _ => by rw [hB1 p1 q1, if_neg hp1, zero_mul]
            · intro h; exact (h (Finset.mem_univ sA)).elim
          simp only [hIn]
          simp only [hB2 sA, ↓reduceIte, star_mul', star_star, Fin.sum_univ_two]
          ring
        · intro p2 _ hp2; exact Finset.sum_eq_zero fun q2 _ => by rw [hB2 p2 q2, if_neg hp2, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ sA)).elim
      have hPart2 : (∑ b : Qubit, (case4Block W1 m'_out r0 * ctx.ω.matrix * (case4Block W1 m'_out r1)ᴴ) (a1, b) (a2, b)) =
          (star γ * δ) * (U' a1 p0 * star (U' a2 (1 - p0))) *
            ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) := by
        rw [← hTrL0 V' hV'2 (1 - sA), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hB1 (p q : Qubit) : case4Block W1 m'_out r0 (a1, b) (p, q) =
            if p = 1 - sA then U' a1 p0 * star γ * star (V' q b) else 0 := by
          rw [hW1_blk m'_out r0 (Or.inl rfl) a1 b p q]
          simp [hg_m, hg_m', hm'_out_ne, eq_sub_one_iff_ne_s3 sA p]
        have hB2 (p q : Qubit) : case4Block W1 m'_out r1 (a2, b) (p, q) =
            if p = 1 - sA then U' a2 (1 - p0) * star δ * star (V' q b) else 0 := by
          rw [hW1_blk m'_out r1 (Or.inr rfl) a2 b p q]
          simp [hg_m, hg_m', hm'_out_ne, hr01.symm, eq_sub_one_iff_ne_s3 sA p]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single (1 - sA)]
        · have hIn (q2 : Qubit) :
              (∑ p1 : Qubit, ∑ q1 : Qubit, case4Block W1 m'_out r0 (a1, b) (p1, q1) * ctx.ω.matrix (p1, q1) (1 - sA, q2)) =
              ∑ q1 : Qubit, (U' a1 p0 * star γ * star (V' q1 b)) * ctx.ω.matrix (1 - sA, q1) (1 - sA, q2) := by
            rw [Finset.sum_eq_single (1 - sA)]
            · refine Finset.sum_congr rfl fun q1 _ => by rw [hB1 (1 - sA) q1, if_pos rfl]
            · intro p1 _ hp1; exact Finset.sum_eq_zero fun q1 _ => by rw [hB1 p1 q1, if_neg hp1, zero_mul]
            · intro h; exact (h (Finset.mem_univ (1 - sA))).elim
          simp only [hIn]
          simp only [hB2 (1 - sA), ↓reduceIte, star_mul', star_star, Fin.sum_univ_two]
          ring
        · intro p2 _ hp2; exact Finset.sum_eq_zero fun q2 _ => by rw [hB2 p2 q2, if_neg hp2, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ (1 - sA))).elim
      rw [hPart1, hPart2, hPhaseRel] at hTr
      have hFac : (star α * β) * ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) *
          (U a1 p0 * star (U a2 (1 - p0)) - U' a1 p0 * star (U' a2 (1 - p0))) = 0 := by
        linear_combination hTr
      have hPre : (star α * β) * ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hα_ne) hβ_ne) (L0_trace_ne_zero ctx.ω hKer hEqA)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPre)
    -- Deduce `∃ c, |c| = 1 ∧ U' = c • U` via `prop_of_unitary_conj_E01_eq`!
    obtain ⟨c, hc_u, hU'_eq⟩ : ∃ c : ℂ, star c * c = 1 ∧ U' = c • U := by
      rcases qubit_cases_s3 p0 with rfl | rfl
      · exact prop_of_unitary_conj_E01_eq U U' hU1 hU2 hU'1 (fun a1 a2 => by simpa using hE01_eq a1 a2)
      · have hE01' (a1 a2 : Qubit) : U a1 0 * star (U a2 1) = U' a1 0 * star (U' a2 1) := by
          have h := congrArg star (hE01_eq a2 a1)
          have h11 : (1 - (1 : Qubit) : Qubit) = 0 := by decide
          rw [h11] at h
          simpa [star_mul', mul_comm] using h
        exact prop_of_unitary_conj_E01_eq U U' hU1 hU2 hU'1 hE01'
    -- Now use `hAnn(W1ᴴ)` = `hAnn(S * (localLiftA g)ᴴ)` on `E_{m_out, m'_out}` to get `EquatorA((Uᴴ ⊗ 1) ω (U ⊗ 1))`!
    have hW2 : W1ᴴ ∈ ctx.G := ctx.hG_adj _ hW1
    have hAnnW2 := (ctx.hAnn W1ᴴ hW2 (matUnit m_out m'_out) (hB1 m_out m'_out hm'_out_ne.symm)).1
    rw [partialTraceRight_offdiag_s3] at hAnnW2
    have hW2_eq : W1ᴴ = S * (localLiftA g)ᴴ := by
      simp [W1, Matrix.conjTranspose_mul]
    have hW2_m (r : Bus B) (a b p q : Qubit) :
        case4Block W1ᴴ r m_out (a, b) (p, q) =
          if a = sA ∧ r = r0 then α * star (U p p0) * V b q
          else if a = sA ∧ r = r1 then β * star (U p (1 - p0)) * V b q else 0 := by
      rw [hW2_eq, case4Block_mul_s3]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single m]
      · have hGadj (x y : Qubit) : case4Block (localLiftA g)ᴴ m m_out (x, y) (p, q) =
            if y = q then star (U p x) else 0 := by
          rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftA_s3, hg_m x p m_out, if_pos rfl]
          by_cases h : y = q
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_comm, Finset.sum_eq_single q]
        · by_cases ha : a = sA
          · by_cases hr0 : r = r0
            · rw [Finset.sum_eq_single p0]
              · rw [hSm r a b p0 q, hGadj p0 q]; simp [ha, hr0]; ring
              · intro x _ hx; rw [hSm r a b x q]; simp [ha, hr0, hx, hr01]
              · intro h; exact (h (Finset.mem_univ p0)).elim
            · by_cases hr1 : r = r1
              · rw [Finset.sum_eq_single (1 - p0)]
                · rw [hSm r a b (1 - p0) q, hGadj (1 - p0) q]; simp [ha, hr1, hr01.symm]; ring
                · intro x _ hx; rw [hSm r a b x q]; simp [ha, hr1, hr01.symm, hx]
                · intro h; exact (h (Finset.mem_univ (1 - p0))).elim
              · simp only [hr0, hr1, and_false, ↓reduceIte]
                exact Finset.sum_eq_zero fun x _ => by rw [hSm r a b x q]; simp [hr0, hr1]
          · simp only [ha, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun x _ => by rw [hSm r a b x q]; simp [ha]
        · intro y _ hy; exact Finset.sum_eq_zero fun x _ => by rw [hGadj x y, if_neg hy, mul_zero]
        · intro h; exact (h (Finset.mem_univ q)).elim
      · intro k _ hk
        -- For `k ≠ m`, `g` maps `m` onto `m_out` with unitary `U`, so `g (p, m_out) (x, k) = 0`!
        have hgZero (x : Qubit) : g (p, m_out) (x, k) = 0 := by
          have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).2
          let Sset : Finset (Qubit × Bus B) := Finset.univ.image fun a' : Qubit => (a', m)
          have hSat : ∑ j ∈ Sset, g (p, m_out) j * star (g (p, m_out) j) = 1 := by
            rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
            have hUpp : ∑ a' : Qubit, U p a' * star (U p a') = 1 := by
              have h := congrFun (congrFun hU2 p) p
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            simpa [hg_m] using hUpp
          exact unitary_row_zero_outside g hgU (p, m_out) Sset hSat (x, k) (by
            intro hMem; rcases Finset.mem_image.mp hMem with ⟨a', _, hEq⟩
            exact hk (congrArg Prod.snd hEq).symm)
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftA_s3]
        simp [hgZero x]
      · intro h; exact (h (Finset.mem_univ m)).elim
    have hW2_m' (r : Bus B) (a b p q : Qubit) :
        case4Block W1ᴴ r m'_out (a, b) (p, q) =
          if a ≠ sA ∧ r = r0 then γ * star (U' p p0) * V' b q
          else if a ≠ sA ∧ r = r1 then δ * star (U' p (1 - p0)) * V' b q else 0 := by
      rw [hW2_eq, case4Block_mul_s3]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single m']
      · have hGadj (x y : Qubit) : case4Block (localLiftA g)ᴴ m' m'_out (x, y) (p, q) =
            if y = q then star (U' p x) else 0 := by
          rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftA_s3, hg_m' x p m'_out, if_pos rfl]
          by_cases h : y = q
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_comm, Finset.sum_eq_single q]
        · by_cases ha : a ≠ sA
          · by_cases hr0 : r = r0
            · rw [Finset.sum_eq_single p0]
              · rw [hSm' r a b p0 q, hGadj p0 q]; simp [ha, hr0]; ring
              · intro x _ hx; rw [hSm' r a b x q]; simp [ha, hr0, hx, hr01]
              · intro h; exact (h (Finset.mem_univ p0)).elim
            · by_cases hr1 : r = r1
              · rw [Finset.sum_eq_single (1 - p0)]
                · rw [hSm' r a b (1 - p0) q, hGadj (1 - p0) q]; simp [ha, hr1, hr01.symm]; ring
                · intro x _ hx; rw [hSm' r a b x q]; simp [ha, hr1, hr01.symm, hx]
                · intro h; exact (h (Finset.mem_univ (1 - p0))).elim
              · simp only [hr0, hr1, and_false, ↓reduceIte]
                exact Finset.sum_eq_zero fun x _ => by rw [hSm' r a b x q]; simp [hr0, hr1]
          · simp only [ha, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun x _ => by rw [hSm' r a b x q]; simp [ha]
        · intro y _ hy; exact Finset.sum_eq_zero fun x _ => by rw [hGadj x y, if_neg hy, mul_zero]
        · intro h; exact (h (Finset.mem_univ q)).elim
      · intro k _ hk
        have hgZero (x : Qubit) : g (p, m'_out) (x, k) = 0 := by
          have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).2
          let Sset : Finset (Qubit × Bus B) := Finset.univ.image fun a' : Qubit => (a', m')
          have hSat : ∑ j ∈ Sset, g (p, m'_out) j * star (g (p, m'_out) j) = 1 := by
            rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
            have hUpp : ∑ a' : Qubit, U' p a' * star (U' p a') = 1 := by
              have h := congrFun (congrFun hU'2 p) p
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            simpa [hg_m'] using hUpp
          exact unitary_row_zero_outside g hgU (p, m'_out) Sset hSat (x, k) (by
            intro hMem; rcases Finset.mem_image.mp hMem with ⟨a', _, hEq⟩
            exact hk (congrArg Prod.snd hEq).symm)
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftA_s3]
        simp [hgZero x]
      · intro h; exact (h (Finset.mem_univ m')).elim
    -- Extract the `(sA, b1; 1-sA, b2)` matrix identity from `hAnnW2`: `V * N0 * V'ᴴ = V * N1 * V'ᴴ`!
    let M_rot : CMatrix Path Path := (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    let N0 : CMatrix Qubit Qubit := fun b1 b2 => M_rot (p0, b1) (p0, b2)
    let N1 : CMatrix Qubit Qubit := fun b1 b2 => M_rot (1 - p0, b1) (1 - p0, b2)
    have hMrot_ent (pIn b1 b2 : Qubit) :
        M_rot (pIn, b1) (pIn, b2) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, star (U a1 pIn) * ctx.ω.matrix (a1, b1) (a2, b2) * U a2 pIn := by
      simp only [M_rot, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      rcases qubit_cases_s3 b1 with rfl | rfl <;> rcases qubit_cases_s3 b2 with rfl | rfl <;>
        (simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add,
          star_zero, star_star]; ring)
    have hVN_eq : V * N0 * V'ᴴ = V * N1 * V'ᴴ := by
      have hPhase2 : β * star δ = -(α * star γ) := by
        have h2 : β * star δ + α * star γ = 0 := by
          have h3 : (γ * δ) * (β * star δ + α * star γ) = 0 := by
            calc (γ * δ) * (β * star δ + α * star γ)
                = β * γ * (star δ * δ) + α * δ * (star γ * γ) := by ring
              _ = α * δ + β * γ := by rw [hδ, hγ]; ring
              _ = 0 := hRel
          exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hγ_ne hδ_ne)
        exact eq_neg_of_add_eq_zero_left h2
      ext b1 b2
      have hEnt := congrFun (congrFun hAnnW2 (sA, b1)) (1 - sA, b2)
      simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
      rw [← Finset.sum_subset (s₁ := {r0, r1}) (Finset.subset_univ _)] at hEnt
      · rw [Finset.sum_pair hr01] at hEnt
        have hR0 : (case4Block W1ᴴ r0 m_out * ctx.ω.matrix * (case4Block W1ᴴ r0 m'_out)ᴴ) (sA, b1) (1 - sA, b2) =
            (α * star γ * c) * (V * N0 * V'ᴴ) b1 b2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), hW2_m, hW2_m', hU'_eq,
            Matrix.smul_apply, smul_eq_mul, eq_true h1sA, N0, hMrot_ent, and_self, ↓reduceIte]
          simp only [star_mul', star_star, Fin.sum_univ_two]
          ring
        have hR1 : (case4Block W1ᴴ r1 m_out * ctx.ω.matrix * (case4Block W1ᴴ r1 m'_out)ᴴ) (sA, b1) (1 - sA, b2) =
            (β * star δ * c) * (V * N1 * V'ᴴ) b1 b2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), hW2_m, hW2_m', hU'_eq,
            Matrix.smul_apply, smul_eq_mul, eq_true h1sA, hr01.symm, N1, hMrot_ent,
            and_self, and_false, ↓reduceIte]
          simp only [star_mul', star_star, Fin.sum_univ_two]
          ring
        rw [hR0, hR1, hPhase2] at hEnt
        have hFac : (α * star γ * c) * ((V * N0 * V'ᴴ) b1 b2 - (V * N1 * V'ᴴ) b1 b2) = 0 := by
          linear_combination hEnt
        have hPre : α * star γ * c ≠ 0 :=
          mul_ne_zero (mul_ne_zero hα_ne (star_ne_zero.mpr hγ_ne)) (phase_ne_zero_s3 hc_u)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPre)
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hZ : (∑ x : Path, case4Block W1ᴴ r m_out (sA, b1) x * ctx.ω.matrix x y) = 0 :=
          Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hW2_m r sA b1 p q]; simp [hr.1, hr.2]
        rw [hZ, zero_mul]
    have hN_eq : N0 = N1 := by
      calc N0 = (Vᴴ * V) * N0 * (V'ᴴ * V') := by rw [hV1, hV'1, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * N0 * V'ᴴ) * V' := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (V * N1 * V'ᴴ) * V' := by rw [hVN_eq]
        _ = (Vᴴ * V) * N1 * (V'ᴴ * V') := by simp only [Matrix.mul_assoc]
        _ = N1 := by rw [hV1, hV'1, Matrix.one_mul, Matrix.mul_one]
    have hEqA_rot : EquatorA M_rot := fun b1 b2 => by
      have h := congrFun (congrFun hN_eq b1) b2
      dsimp only [N0, N1] at h
      rcases qubit_cases_s3 p0 with rfl | rfl
      · simpa using h
      · have h11 : (1 - (1 : Qubit) : Qubit) = 0 := by decide
        rw [h11] at h
        exact h.symm
    have hMonoUh : IsZMonomial2x2 Uᴴ :=
      b1_case4_r3_mono_of_eqA ctx.ω.matrix hr3 hEqA Uᴴ (by simpa using hU2) (by simpa using hU1) hEqA_rot
    have hMonoU : IsZMonomial2x2 U := by
      simpa using isZMonomial_conjTranspose hMonoUh
    exact ⟨hMonoU, m'_out, U', c, hm'_out_ne, hc_u, hU'_eq, hU'1, hU'2, hg_m'⟩
  · -- `g` is `SplitA` on `m'` ⇒ impossible! Every row `r ≠ m_out` has `g(_, r)(p0, m') * g(_, r)(1-p0, m')* = 0`!
    exfalso
    have hg_m'_disj : k0' ≠ m_out ∧ k1' ≠ m_out := by
      have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).2
      let Sset : Finset (Qubit × Bus B) := Finset.univ.image fun a' : Qubit => (a', m)
      have hZero_m_out (a' c' : Qubit) : g (c', m_out) (a', m') = 0 := by
        have hSat : ∑ j ∈ Sset, g (c', m_out) j * star (g (c', m_out) j) = 1 := by
          rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
          have hUpp : ∑ x : Qubit, U c' x * star (U c' x) = 1 := by
            have h := congrFun (congrFun hU2 c') c'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          simpa [hg_m] using hUpp
        exact unitary_row_zero_outside g hgU (c', m_out) Sset hSat (a', m') (by
          intro hMem; rcases Finset.mem_image.mp hMem with ⟨x, _, hEq⟩
          exact hm' (congrArg Prod.snd hEq).symm)
      constructor
      · intro hk0; subst hk0
        have h := hZero_m_out 0 s'
        rw [h0m' s' k0', if_pos ⟨rfl, rfl⟩] at h
        exact phase_ne_zero_s3 hα' h
      · intro hk1; subst hk1
        have h := hZero_m_out 1 s'
        rw [h1m' s' k1', if_pos ⟨rfl, rfl⟩] at h
        exact phase_ne_zero_s3 hβ' h
    obtain ⟨a1, ha1⟩ := unitary_col_has_nonzero U hU1 p0
    obtain ⟨a2, ha2⟩ := unitary_col_has_nonzero U hU1 (1 - p0)
    have hTr := hTrB_eq a1 a2
    -- Every row `r ≠ m_out` contributes `0` because `g(_, r)(p0, m')` and `g(_, r)(1-p0, m')` have disjoint row supports `{k0'}` and `{k1'}`!
    have hRowZero (b : Qubit) (r : Bus B) (hr : r ≠ m_out) :
        (case4Block W1 r r0 * ctx.ω.matrix * (case4Block W1 r r1)ᴴ) (a1, b) (a2, b) = 0 := by
      have hOneZero : (∀ p q, case4Block W1 r r0 (a1, b) (p, q) = 0) ∨
                      (∀ p q, case4Block W1 r r1 (a2, b) (p, q) = 0) := by
        by_cases hr0 : r = k0'
        · rcases qubit_cases_s3 p0 with rfl | rfl
          · right; intro p q
            rw [hW1_blk r r1 (Or.inr rfl) a2 b p q]; dsimp only
            have h10 : (1 - (0 : Qubit) : Qubit) = 1 := by decide
            simp [hg_m, hr0, hg_m'_disj.1, h10, h1m', hk01', hr01.symm]
          · left; intro p q
            rw [hW1_blk r r0 (Or.inl rfl) a1 b p q]; dsimp only
            simp [hg_m, hr0, hg_m'_disj.1, h1m', hk01']
        · rcases qubit_cases_s3 p0 with rfl | rfl
          · left; intro p q
            rw [hW1_blk r r0 (Or.inl rfl) a1 b p q]; dsimp only
            simp [hg_m, hr, h0m', hr0]
          · right; intro p q
            rw [hW1_blk r r1 (Or.inr rfl) a2 b p q]; dsimp only
            simp [hg_m, hr, h0m', hr0, hr01.symm]
      rcases hOneZero with hL | hR
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hZ : (∑ x : Path, case4Block W1 r r0 (a1, b) x * ctx.ω.matrix x y) = 0 :=
          Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hL p q, zero_mul]
        rw [hZ, zero_mul]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hR p q, star_zero, mul_zero]
    have hOnlyM (b : Qubit) :
        (∑ r : Bus B, (case4Block W1 r r0 * ctx.ω.matrix * (case4Block W1 r r1)ᴴ) (a1, b) (a2, b)) =
        (case4Block W1 m_out r0 * ctx.ω.matrix * (case4Block W1 m_out r1)ᴴ) (a1, b) (a2, b) :=
      Finset.sum_eq_single m_out (fun r _ hr => hRowZero b r hr) (fun h => (h (Finset.mem_univ m_out)).elim)
    simp only [hOnlyM] at hTr
    have hVal : (∑ b : Qubit, (case4Block W1 m_out r0 * ctx.ω.matrix * (case4Block W1 m_out r1)ᴴ) (a1, b) (a2, b)) =
        (star α * β) * (U a1 p0 * star (U a2 (1 - p0))) *
          ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) := by
      rw [← hTrL0 V hV2 sA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hB1 (p q : Qubit) : case4Block W1 m_out r0 (a1, b) (p, q) =
          if p = sA then U a1 p0 * star α * star (V q b) else 0 := by
        rw [hW1_blk m_out r0 (Or.inl rfl) a1 b p q]
        rcases qubit_cases_s3 p0 with rfl | rfl
        · simp [hg_m, h0m', hg_m'_disj.1.symm]
        · simp [hg_m, h1m', hg_m'_disj.2.symm]
      have hB2 (p q : Qubit) : case4Block W1 m_out r1 (a2, b) (p, q) =
          if p = sA then U a2 (1 - p0) * star β * star (V q b) else 0 := by
        rw [hW1_blk m_out r1 (Or.inr rfl) a2 b p q]
        rcases qubit_cases_s3 p0 with rfl | rfl
        · have h10 : (1 - (0 : Qubit) : Qubit) = 1 := by decide
          simp [hg_m, h10, h1m', hg_m'_disj.2.symm, hr01.symm]
        · have h11 : (1 - (1 : Qubit) : Qubit) = 0 := by decide
          simp [hg_m, h0m', hg_m'_disj.1.symm, hr01.symm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single sA]
      · have hIn (q2 : Qubit) :
            (∑ p1 : Qubit, ∑ q1 : Qubit, case4Block W1 m_out r0 (a1, b) (p1, q1) * ctx.ω.matrix (p1, q1) (sA, q2)) =
            ∑ q1 : Qubit, (U a1 p0 * star α * star (V q1 b)) * ctx.ω.matrix (sA, q1) (sA, q2) := by
          rw [Finset.sum_eq_single sA]
          · refine Finset.sum_congr rfl fun q1 _ => by rw [hB1 sA q1, if_pos rfl]
          · intro p1 _ hp1; exact Finset.sum_eq_zero fun q1 _ => by rw [hB1 p1 q1, if_neg hp1, zero_mul]
          · intro h; exact (h (Finset.mem_univ sA)).elim
        simp only [hIn]
        simp only [hB2 sA, ↓reduceIte, star_mul', star_star, Fin.sum_univ_two]
        ring
      · intro p2 _ hp2; exact Finset.sum_eq_zero fun q2 _ => by rw [hB2 p2 q2, if_neg hp2, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    rw [hVal] at hTr
    have hNz : (star α * β) * (U a1 p0 * star (U a2 (1 - p0))) *
        ((aliceBlock00 ctx.ω.matrix) 0 0 + (aliceBlock00 ctx.ω.matrix) 1 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hα_ne) hβ_ne)
        (mul_ne_zero ha1 (star_ne_zero.mpr ha2))) (L0_trace_ne_zero ctx.ω hKer hEqA)
    exact hNz hTr

/-- Helper: if `g` splits `(m, m') ↦ (k0, k1)` then `gᴴ` splits `(k0, k1) ↦ (m, m')` (so both `k0` and `k1`
have `IsSplitCol gᴴ`). -/
private lemma split_adj_witness
    (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    {m m' k0 k1 : Bus B} (hNB : ¬ HasBReach ctx m) (hm' : m' ≠ m) (hk01 : k0 ≠ k1)
    (s : Qubit) (α β γ δ : ℂ) (hα : star α * α = 1) (hβ : star β * β = 1)
    (hγ : star γ * γ = 1) (hδ : star δ * δ = 1) (hRel : α * δ + β * γ = 0)
    (h0m : ∀ c r', g (c, r') (0, m) = if c = s ∧ r' = k0 then α else 0)
    (h1m : ∀ c r', g (c, r') (1, m) = if c = s ∧ r' = k1 then β else 0)
    (h0p : ∀ c r', g (c, r') (0, m') = if c ≠ s ∧ r' = k0 then γ else 0)
    (h1p : ∀ c r', g (c, r') (1, m') = if c ≠ s ∧ r' = k1 then δ else 0) :
    HasSplitAWitness ctx k0 ∧ HasSplitAWitness ctx k1 := by
  have h1s : (1 - s : Qubit) ≠ s := sub_one_ne_self_s3 s
  have hNB_k0 : ¬ HasBReach ctx k0 := fun h =>
    hNB (hasBReach_stepA_rev g hg 0 s (by rw [h0m s k0, if_pos ⟨rfl, rfl⟩]; exact phase_ne_zero_s3 hα) h)
  have hNB_k1 : ¬ HasBReach ctx k1 := fun h =>
    hNB (hasBReach_stepA_rev g hg 1 s (by rw [h1m s k1, if_pos ⟨rfl, rfl⟩]; exact phase_ne_zero_s3 hβ) h)
  have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).2
  have hRowK (k : Bus B) (hk : k = k0 ∨ k = k1) (c : Qubit) (a : Qubit) (col0 : Bus B) :
      g (c, k) (a, col0) =
        if (k = k0 ∧ a = 0) ∨ (k = k1 ∧ a = 1) then
          if c = s ∧ col0 = m then (if k = k0 then α else β)
          else if c ≠ s ∧ col0 = m' then (if k = k0 then γ else δ) else 0
        else 0 := by
    by_cases hc : c = s
    · by_cases hcol : col0 = m
      · rcases qubit_cases_s3 a with rfl | rfl
        · rw [hcol, h0m c k]; rcases hk with rfl | rfl <;> simp [hc, hk01, hk01.symm]
        · rw [hcol, h1m c k]; rcases hk with rfl | rfl <;> simp [hc, hk01, hk01.symm]
      · -- Row `(s, k)` is saturated by `((if k = k0 then 0 else 1), m)`!
        let aTgt : Qubit := if k = k0 then 0 else 1
        have hSat : ∑ j ∈ ({(aTgt, m)} : Finset (Qubit × Bus B)), g (c, k) j * star (g (c, k) j) = 1 := by
          simp only [Finset.sum_singleton]
          rcases hk with hkEq | hkEq
          · rw [hkEq]; dsimp only [aTgt]; rw [if_pos hkEq, h0m c k0, if_pos ⟨hc, rfl⟩]
            simpa [mul_comm] using hα
          · rw [hkEq]; dsimp only [aTgt]; rw [if_neg (by rw [hkEq]; exact hk01.symm), h1m c k1, if_pos ⟨hc, rfl⟩]
            simpa [mul_comm] using hβ
        have hNot : (a, col0) ∉ ({(aTgt, m)} : Finset (Qubit × Bus B)) := by
          simp [hcol]
        rw [unitary_row_zero_outside g hgU (c, k) {(aTgt, m)} hSat (a, col0) hNot]
        simp [hc, hcol]
    · by_cases hcol : col0 = m'
      · rcases qubit_cases_s3 a with rfl | rfl
        · rw [hcol, h0p c k]; rcases hk with rfl | rfl <;> simp [hc, hk01, hk01.symm]
        · rw [hcol, h1p c k]; rcases hk with rfl | rfl <;> simp [hc, hk01, hk01.symm]
      · let aTgt : Qubit := if k = k0 then 0 else 1
        have hSat : ∑ j ∈ ({(aTgt, m')} : Finset (Qubit × Bus B)), g (c, k) j * star (g (c, k) j) = 1 := by
          simp only [Finset.sum_singleton]
          rcases hk with hkEq | hkEq
          · rw [hkEq]; dsimp only [aTgt]; rw [if_pos hkEq, h0p c k0, if_pos ⟨hc, rfl⟩]
            simpa [mul_comm] using hγ
          · rw [hkEq]; dsimp only [aTgt]; rw [if_neg (by rw [hkEq]; exact hk01.symm), h1p c k1, if_pos ⟨hc, rfl⟩]
            simpa [mul_comm] using hδ
        have hNot : (a, col0) ∉ ({(aTgt, m')} : Finset (Qubit × Bus B)) := by
          simp [hcol]
        rw [unitary_row_zero_outside g hgU (c, k) {(aTgt, m')} hSat (a, col0) hNot]
        simp [hc, hcol]
  have hRelStar : star α * star δ + star γ * star β = 0 := by
    have h := congrArg star hRel
    simpa [star_add, star_mul', mul_comm] using h
  have hRelStar' : star β * star γ + star δ * star α = 0 := by
    linear_combination hRelStar
  constructor
  · refine ⟨localLiftA gᴴ, k1, m, m', s, 0, star α, star γ, star β, star δ, 1, 1,
      localLiftA_adj_mem_s3 ctx g hg, hk01.symm, hm'.symm, hNB_k1,
      by simpa [mul_comm] using hα, by simpa [mul_comm] using hγ,
      by simpa [mul_comm] using hβ, by simpa [mul_comm] using hδ, hRelStar,
      by simp, by simp, by simp, by simp, ?_, ?_⟩
    · intro r a b p q
      rw [case4Block_localLiftA_s3]
      by_cases hbq : b = q
      · subst hbq; rw [if_pos rfl, Matrix.conjTranspose_apply, hRowK k0 (Or.inl rfl) p a r]
        rcases qubit_cases_s3 a with rfl | rfl <;> by_cases hr : r = m <;> by_cases hr' : r = m' <;>
          by_cases hp : p = s
        all_goals
          first
          | exact (hm' (hr'.symm.trans hr)).elim
          | (have h1p : p = 1 - s := (eq_sub_one_iff_ne_s3 s p).mp hp;
             simp [hr, hr', h1p, h1s, hm', hm'.symm, hk01])
          | simp [hr, hr', hp, hm', hm'.symm, hk01, h1s.symm]
      · simp [hbq]
    · intro r a b p q
      rw [case4Block_localLiftA_s3]
      by_cases hbq : b = q
      · subst hbq; rw [if_pos rfl, Matrix.conjTranspose_apply, hRowK k1 (Or.inr rfl) p a r]
        rcases qubit_cases_s3 a with rfl | rfl <;> by_cases hr : r = m <;> by_cases hr' : r = m' <;>
          by_cases hp : p = s
        all_goals
          first
          | exact (hm' (hr'.symm.trans hr)).elim
          | (have h1p : p = 1 - s := (eq_sub_one_iff_ne_s3 s p).mp hp;
             simp [hr, hr', h1p, h1s, hm', hm'.symm, hk01.symm])
          | simp [hr, hr', hp, hm', hm'.symm, hk01.symm, h1s.symm]
      · simp [hbq]
  · refine ⟨localLiftA gᴴ, k0, m, m', s, 1, star β, star δ, star α, star γ, 1, 1,
      localLiftA_adj_mem_s3 ctx g hg, hk01, hm'.symm, hNB_k0,
      by simpa [mul_comm] using hβ, by simpa [mul_comm] using hδ,
      by simpa [mul_comm] using hα, by simpa [mul_comm] using hγ, hRelStar',
      by simp, by simp, by simp, by simp, ?_, ?_⟩
    · intro r a b p q
      rw [case4Block_localLiftA_s3]
      by_cases hbq : b = q
      · subst hbq; rw [if_pos rfl, Matrix.conjTranspose_apply, hRowK k1 (Or.inr rfl) p a r]
        rcases qubit_cases_s3 a with rfl | rfl <;> by_cases hr : r = m <;> by_cases hr' : r = m' <;>
          by_cases hp : p = s
        all_goals
          first
          | exact (hm' (hr'.symm.trans hr)).elim
          | (have h1p : p = 1 - s := (eq_sub_one_iff_ne_s3 s p).mp hp;
             simp [hr, hr', h1p, h1s, hm', hm'.symm, hk01.symm])
          | simp [hr, hr', hp, hm', hm'.symm, hk01.symm, h1s.symm]
      · simp [hbq]
    · intro r a b p q
      rw [case4Block_localLiftA_s3]
      by_cases hbq : b = q
      · subst hbq; rw [if_pos rfl, Matrix.conjTranspose_apply, hRowK k0 (Or.inl rfl) p a r]
        rcases qubit_cases_s3 a with rfl | rfl <;> by_cases hr : r = m <;> by_cases hr' : r = m' <;>
          by_cases hp : p = s
        all_goals
          first
          | exact (hm' (hr'.symm.trans hr)).elim
          | (have h1p : p = 1 - s := (eq_sub_one_iff_ne_s3 s p).mp hp;
             simp [hr, hr', h1p, h1s, hm', hm'.symm, hk01])
          | simp [hr, hr', hp, hm', hm'.symm, hk01, h1s.symm]
      · simp [hbq]

/-- **Propagation of `HasSplitAWitness` across ALL of `HasAReach ∩ ¬ HasBReach`:** -/
private lemma hasSplitAWitness_of_hasAReach_not_hasBReach
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    {m : Bus B} (hAR : HasAReach ctx m) (hNB : ¬ HasBReach ctx m) :
    HasSplitAWitness ctx m := by
  induction hAR with
  | @base m0 g0 hg0 hSp0 =>
    rcases isR3EquatorGate_col_dichotomy g0 (hGenA g0 hg0) m0 with ⟨r, U, _, _, hCol⟩ |
      ⟨_, m', k0, k1, s, α, β, γ, δ, hm', hk01, hα, hβ, hγ, hδ, hRel, h0m, h1m, h0p, h1p⟩
    · exact (hSp0 ⟨r, U, hCol⟩).elim
    · have hNB' : ¬ HasBReach ctx m' := by
        intro hm'_b
        have hk0_b : HasBReach ctx k0 :=
          HasBReach.stepA g0 hg0 0 (1 - s) (by rw [h0p (1 - s) k0, if_pos ⟨sub_one_ne_self_s3 s, rfl⟩]; exact phase_ne_zero_s3 hγ) hm'_b
        exact hNB (hasBReach_stepA_rev g0 hg0 0 s
          (by rw [h0m s k0, if_pos ⟨rfl, rfl⟩]; exact phase_ne_zero_s3 hα) hk0_b)
      refine ⟨localLiftA g0, m', k0, k1, 0, s, α, β, γ, δ, 1, 1,
        hg0, hm', hk01, hNB', hα, hβ, hγ, hδ, hRel, by simp, by simp, by simp, by simp, ?_, ?_⟩
      · intro r a b p q
        rw [case4Block_localLiftA_s3]
        by_cases hbq : b = q
        · rcases qubit_cases_s3 p with rfl | rfl
          · simp only [hbq, h0m a r, Matrix.one_apply, ↓reduceIte, mul_one]; split_ifs <;> simp_all
          · simp only [hbq, h1m a r, Matrix.one_apply, ↓reduceIte, mul_one]; split_ifs <;> simp_all [hk01.symm]
        · simp [hbq]
      · intro r a b p q
        rw [case4Block_localLiftA_s3]
        by_cases hbq : b = q
        · rcases qubit_cases_s3 p with rfl | rfl
          · simp only [hbq, h0p a r, Matrix.one_apply, ↓reduceIte, mul_one]; split_ifs <;> simp_all
          · simp only [hbq, h1p a r, Matrix.one_apply, ↓reduceIte, mul_one]; split_ifs <;> simp_all [hk01.symm]
        · simp [hbq]
  | @stepA m0 r g hg a c hNz hAR0 ih =>
    have hNB0 : ¬ HasBReach ctx m0 := fun h => hNB (HasBReach.stepA g hg a c hNz h)
    rcases isR3EquatorGate_col_dichotomy g (hGenA g hg) m0 with
      ⟨r_out, U, hU1, hU2, hg_m0⟩ | ⟨_, m0', k0, k1, s, α, β, γ, δ, hm0', hk01, hα, hβ, hγ, hδ, hRel, h0m, h1m, h0p, h1p⟩
    · -- `g` is `MonoA(U)` on `m0`, so `r = r_out`!
      have hrEq : r = r_out := by
        by_contra hne; rw [hg_m0 a c r, if_neg hne] at hNz; exact hNz rfl
      subst hrEq
      obtain ⟨S, m', r0, r1, p0, sA, α, β, γ, δ, V, V', hS, hm', hr01, hNB',
        hα, hβ, hγ, hδ, hRel, hV1, hV2, hV'1, hV'2, hSm, hSm'⟩ := ih hNB0
      obtain ⟨hMonoU, r', U', cu, hr'_ne, hcu_u, hU'_eq, hU'1, hU'2, hg_m'⟩ :=
        splitAWitness_monoA_lock ctx hB1 hr3 hKer hEqA hGenA hS hm' hr01 hα hβ hγ hδ hRel
          hV1 hV2 hV'1 hV'2 hSm hSm' g hg r U hU1 hU2 hg_m0
      have hNB_r' : ¬ HasBReach ctx r' := by
        intro hr'_b
        obtain ⟨c', hc'⟩ := unitary_col_has_nonzero U' hU'1 0
        exact hNB' (hasBReach_stepA_rev g hg 0 c' (by rw [hg_m' 0 c' r', if_pos rfl]; exact hc') hr'_b)
      -- Helper: for `x ∈ {m0, m'}` mapped to `y ∈ {r, r'}` with unitary `Q`, `S * (localLiftA g)ᴴ` on `y`!
      have hGadj_col (x y : Bus B) (Q : CMatrix Qubit Qubit) (hQ2 : Q * Qᴴ = 1)
          (hg_x : ∀ a' c' r'', g (c', r'') (a', x) = if r'' = y then Q c' a' else 0)
          (k : Bus B) (p0' q0' p q : Qubit) :
          case4Block (localLiftA g)ᴴ k y (p0', q0') (p, q) =
            if k = x ∧ q0' = q then star (Q p p0') else 0 := by
        rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftA_s3]
        by_cases hk : k = x
        · subst hk; rw [hg_x p0' p y, if_pos rfl]
          by_cases hq : q0' = q
          · simp [hq]
          · simp [hq, Ne.symm hq]
        · have hgZ : g (p, y) (p0', k) = 0 := by
            have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hg).1).2
            let Sset : Finset (Qubit × Bus B) := Finset.univ.image fun a' : Qubit => (a', x)
            have hSat : ∑ j ∈ Sset, g (p, y) j * star (g (p, y) j) = 1 := by
              rw [Finset.sum_image (fun i _ j _ h => congrArg Prod.fst h)]
              have hQpp : ∑ a' : Qubit, Q p a' * star (Q p a') = 1 := by
                have h := congrFun (congrFun hQ2 p) p
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
              simpa [hg_x] using hQpp
            exact unitary_row_zero_outside g hgU (p, y) Sset hSat (p0', k) (by
              intro hMem; rcases Finset.mem_image.mp hMem with ⟨a', _, hEq⟩
              exact hk (congrArg Prod.snd hEq).symm)
          simp [hk, hgZ]
      -- Propagate `S' := S * (localLiftA g)ᴴ` across the 2 monomial cases of `U` (diagonal vs anti-diagonal)!
      let S' : Circuit B := S * (localLiftA g)ᴴ
      have hS' : S' ∈ ctx.G := ctx.hG_mul _ hS _ (ctx.hG_adj _ hg)
      have hUnitDiag (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) :
          star (U 0 0) * U 0 0 = 1 ∧ star (U 1 1) * U 1 1 = 1 := by
        constructor
        · have h := congrFun (congrFun hU1 0) 0
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
        · have h := congrFun (congrFun hU1 1) 1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
      have hUnitAnti (h00 : U 0 0 = 0) (h11 : U 1 1 = 0) :
          star (U 1 0) * U 1 0 = 1 ∧ star (U 0 1) * U 0 1 = 1 := by
        constructor
        · have h := congrFun (congrFun hU1 0) 0
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h
        · have h := congrFun (congrFun hU1 1) 1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h
      rcases hMonoU with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · -- Diagonal `U`: `p0` unchanged, `α ↦ α * star (U p0 p0)`, `β ↦ β * star (U (1-p0) (1-p0))`!
        obtain ⟨hn0, hn1⟩ := hUnitDiag h01 h10
        have hu_p0 : star (U p0 p0) * U p0 p0 = 1 := by rcases qubit_cases_s3 p0 with rfl | rfl <;> assumption
        have hu_p1 : star (U (1 - p0) (1 - p0)) * U (1 - p0) (1 - p0) = 1 := by
          rcases qubit_cases_s3 p0 with rfl | rfl <;> simpa using (by first | exact hn0 | exact hn1)
        have hu_off (x y : Qubit) (hxy : x ≠ y) : U x y = 0 := by
          rcases qubit_cases_s3 x with rfl | rfl <;> rcases qubit_cases_s3 y with rfl | rfl
          · exact (hxy rfl).elim
          · exact h01
          · exact h10
          · exact (hxy rfl).elim
        refine ⟨S', r', r0, r1, p0, sA,
          α * star (U p0 p0), β * star (U (1 - p0) (1 - p0)),
          γ * star (cu * U p0 p0), δ * star (cu * U (1 - p0) (1 - p0)),
          V, V', hS', hr'_ne, hr01, hNB_r',
          ?_, ?_, ?_, ?_, ?_, hV1, hV2, hV'1, hV'2, ?_, ?_⟩
        · calc star (α * star (U p0 p0)) * (α * star (U p0 p0))
              = (star α * α) * (star (U p0 p0) * U p0 p0) := by simp [star_mul']; ring
            _ = 1 := by rw [hα, hu_p0, mul_one]
        · calc star (β * star (U (1 - p0) (1 - p0))) * (β * star (U (1 - p0) (1 - p0)))
              = (star β * β) * (star (U (1 - p0) (1 - p0)) * U (1 - p0) (1 - p0)) := by simp [star_mul']; ring
            _ = 1 := by rw [hβ, hu_p1, mul_one]
        · calc star (γ * star (cu * U p0 p0)) * (γ * star (cu * U p0 p0))
              = (star γ * γ) * (star cu * cu) * (star (U p0 p0) * U p0 p0) := by simp [star_mul']; ring
            _ = 1 := by rw [hγ, hcu_u, hu_p0]; ring
        · calc star (δ * star (cu * U (1 - p0) (1 - p0))) * (δ * star (cu * U (1 - p0) (1 - p0)))
              = (star δ * δ) * (star cu * cu) * (star (U (1 - p0) (1 - p0)) * U (1 - p0) (1 - p0)) := by simp [star_mul']; ring
            _ = 1 := by rw [hδ, hcu_u, hu_p1]; ring
        · calc α * star (U p0 p0) * (δ * star (cu * U (1 - p0) (1 - p0))) +
                β * star (U (1 - p0) (1 - p0)) * (γ * star (cu * U p0 p0))
              = star (cu * U p0 p0) * star (U (1 - p0) (1 - p0)) * (α * δ + β * γ) := by
                  simp only [star_mul']; ring
            _ = 0 := by rw [hRel, mul_zero]
        · intro r2 a2 b2 p2 q2
          rw [case4Block_mul_s3]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single m0]
          · rw [Finset.sum_eq_single p2]
            · rw [Finset.sum_eq_single q2]
              · rw [hGadj_col m0 r U hU2 hg_m0 m0 p2 q2 p2 q2, if_pos ⟨rfl, rfl⟩, hSm r2 a2 b2 p2 q2]
                by_cases ha2 : a2 = sA
                · by_cases hr2 : r2 = r0
                  · by_cases hp2 : p2 = p0
                    · simp [ha2, hr2, hp2]; ring
                    · simp [ha2, hr2, hp2, hr01]
                  · by_cases hr2' : r2 = r1
                    · by_cases hp2 : p2 = 1 - p0
                      · simp [ha2, hr2', hr01.symm, hp2]; ring
                      · simp [ha2, hr2', hr01.symm, hp2]
                    · simp [ha2, hr2, hr2']
                · simp [ha2]
              · intro y _ hy; rw [hGadj_col m0 r U hU2 hg_m0 m0 p2 y p2 q2, if_neg (fun h => hy h.2), mul_zero]
              · intro h; exact (h (Finset.mem_univ q2)).elim
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
                rw [hGadj_col m0 r U hU2 hg_m0 m0 x y p2 q2]
                simp [hu_off p2 x hx.symm]
            · intro h; exact (h (Finset.mem_univ p2)).elim
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [hGadj_col m0 r U hU2 hg_m0 k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
          · intro h; exact (h (Finset.mem_univ m0)).elim
        · intro r2 a2 b2 p2 q2
          rw [case4Block_mul_s3]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single m']
          · rw [Finset.sum_eq_single p2]
            · rw [Finset.sum_eq_single q2]
              · rw [hGadj_col m' r' U' hU'2 hg_m' m' p2 q2 p2 q2, if_pos ⟨rfl, rfl⟩, hSm' r2 a2 b2 p2 q2,
                  hU'_eq, Matrix.smul_apply, smul_eq_mul]
                by_cases ha2 : a2 ≠ sA
                · by_cases hr2 : r2 = r0
                  · by_cases hp2 : p2 = p0
                    · simp [ha2, hr2, hp2]; ring
                    · simp [ha2, hr2, hp2, hr01]
                  · by_cases hr2' : r2 = r1
                    · by_cases hp2 : p2 = 1 - p0
                      · simp [ha2, hr2', hr01.symm, hp2]; ring
                      · simp [ha2, hr2', hr01.symm, hp2]
                    · simp [ha2, hr2, hr2']
                · simp [ha2]
              · intro y _ hy; rw [hGadj_col m' r' U' hU'2 hg_m' m' p2 y p2 q2, if_neg (fun h => hy h.2), mul_zero]
              · intro h; exact (h (Finset.mem_univ q2)).elim
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
                rw [hGadj_col m' r' U' hU'2 hg_m' m' x y p2 q2]
                simp [hU'_eq, Matrix.smul_apply, smul_eq_mul, hu_off p2 x hx.symm]
            · intro h; exact (h (Finset.mem_univ p2)).elim
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [hGadj_col m' r' U' hU'2 hg_m' k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
          · intro h; exact (h (Finset.mem_univ m')).elim
      · -- Anti-diagonal `U`: `p0 ↦ 1 - p0`, `U (1 - p0) p0` & `U p0 (1 - p0)`!
        obtain ⟨hn10, hn01⟩ := hUnitAnti h00 h11
        have hu_p0 : star (U (1 - p0) p0) * U (1 - p0) p0 = 1 := by
          rcases qubit_cases_s3 p0 with rfl | rfl <;> simpa using (by first | exact hn10 | exact hn01)
        have hu_p1 : star (U p0 (1 - p0)) * U p0 (1 - p0) = 1 := by
          rcases qubit_cases_s3 p0 with rfl | rfl <;> simpa using (by first | exact hn01 | exact hn10)
        have hu_diag (x : Qubit) : U x x = 0 := by rcases qubit_cases_s3 x with rfl | rfl <;> assumption
        have h11p : (1 - (1 - p0) : Qubit) = p0 := by rcases qubit_cases_s3 p0 with rfl | rfl <;> decide
        refine ⟨S', r', r0, r1, 1 - p0, sA,
          α * star (U (1 - p0) p0), β * star (U p0 (1 - p0)),
          γ * star (cu * U (1 - p0) p0), δ * star (cu * U p0 (1 - p0)),
          V, V', hS', hr'_ne, hr01, hNB_r',
          ?_, ?_, ?_, ?_, ?_, hV1, hV2, hV'1, hV'2, ?_, ?_⟩
        · calc star (α * star (U (1 - p0) p0)) * (α * star (U (1 - p0) p0))
              = (star α * α) * (star (U (1 - p0) p0) * U (1 - p0) p0) := by simp [star_mul']; ring
            _ = 1 := by rw [hα, hu_p0, mul_one]
        · calc star (β * star (U p0 (1 - p0))) * (β * star (U p0 (1 - p0)))
              = (star β * β) * (star (U p0 (1 - p0)) * U p0 (1 - p0)) := by simp [star_mul']; ring
            _ = 1 := by rw [hβ, hu_p1, mul_one]
        · calc star (γ * star (cu * U (1 - p0) p0)) * (γ * star (cu * U (1 - p0) p0))
              = (star γ * γ) * (star cu * cu) * (star (U (1 - p0) p0) * U (1 - p0) p0) := by simp [star_mul']; ring
            _ = 1 := by rw [hγ, hcu_u, hu_p0]; ring
        · calc star (δ * star (cu * U p0 (1 - p0))) * (δ * star (cu * U p0 (1 - p0)))
              = (star δ * δ) * (star cu * cu) * (star (U p0 (1 - p0)) * U p0 (1 - p0)) := by simp [star_mul']; ring
            _ = 1 := by rw [hδ, hcu_u, hu_p1]; ring
        · calc α * star (U (1 - p0) p0) * (δ * star (cu * U p0 (1 - p0))) +
                β * star (U p0 (1 - p0)) * (γ * star (cu * U (1 - p0) p0))
              = star (cu * U (1 - p0) p0) * star (U p0 (1 - p0)) * (α * δ + β * γ) := by
                  simp only [star_mul']; ring
            _ = 0 := by rw [hRel, mul_zero]
        · intro r2 a2 b2 p2 q2
          rw [case4Block_mul_s3]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single m0]
          · rw [Finset.sum_eq_single (1 - p2)]
            · rw [Finset.sum_eq_single q2]
              · rw [hGadj_col m0 r U hU2 hg_m0 m0 (1 - p2) q2 p2 q2, if_pos ⟨rfl, rfl⟩, hSm r2 a2 b2 (1 - p2) q2]
                have hFlip1 : (1 - p2 = p0) ↔ (p2 = 1 - p0) := by
                  rcases qubit_cases_s3 p0 with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;> decide
                have hFlip2 : (1 - p2 = 1 - p0) ↔ (p2 = 1 - (1 - p0)) := by
                  rcases qubit_cases_s3 p0 with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;> decide
                by_cases ha2 : a2 = sA
                · by_cases hr2 : r2 = r0
                  · by_cases hp2 : p2 = 1 - p0
                    · simp [ha2, hr2, hp2]; ring
                    · have h1p2 : 1 - p2 ≠ p0 := fun h => hp2 (hFlip1.mp h)
                      simp [ha2, hr2, hp2, h1p2, hr01]
                  · by_cases hr2' : r2 = r1
                    · by_cases hp2 : p2 = 1 - (1 - p0)
                      · simp [ha2, hr2', hr01.symm, hp2, h11p]; ring
                      · have h1p2 : 1 - p2 ≠ 1 - p0 := fun h => hp2 (hFlip2.mp h)
                        have hp2' : p2 ≠ p0 := fun h => hp2 (h.trans h11p.symm)
                        simp [ha2, hr2', hr01.symm, hp2', h1p2, h11p]
                    · simp [ha2, hr2, hr2']
                · simp [ha2]
              · intro y _ hy; rw [hGadj_col m0 r U hU2 hg_m0 m0 (1 - p2) y p2 q2, if_neg (fun h => hy h.2), mul_zero]
              · intro h; exact (h (Finset.mem_univ q2)).elim
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
                have hxp : x = p2 := by
                  rcases qubit_cases_s3 p2 with rfl | rfl <;> rcases qubit_cases_s3 x with rfl | rfl <;>
                    first | rfl | exact (hx (by decide)).elim
                rw [hGadj_col m0 r U hU2 hg_m0 m0 x y p2 q2, hxp]
                simp [hu_diag p2]
            · intro h; exact (h (Finset.mem_univ (1 - p2))).elim
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [hGadj_col m0 r U hU2 hg_m0 k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
          · intro h; exact (h (Finset.mem_univ m0)).elim
        · intro r2 a2 b2 p2 q2
          rw [case4Block_mul_s3]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single m']
          · rw [Finset.sum_eq_single (1 - p2)]
            · rw [Finset.sum_eq_single q2]
              · rw [hGadj_col m' r' U' hU'2 hg_m' m' (1 - p2) q2 p2 q2, if_pos ⟨rfl, rfl⟩,
                  hSm' r2 a2 b2 (1 - p2) q2, hU'_eq, Matrix.smul_apply, smul_eq_mul]
                have hFlip1 : (1 - p2 = p0) ↔ (p2 = 1 - p0) := by
                  rcases qubit_cases_s3 p0 with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;> decide
                have hFlip2 : (1 - p2 = 1 - p0) ↔ (p2 = 1 - (1 - p0)) := by
                  rcases qubit_cases_s3 p0 with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;> decide
                by_cases ha2 : a2 ≠ sA
                · by_cases hr2 : r2 = r0
                  · by_cases hp2 : p2 = 1 - p0
                    · simp [ha2, hr2, hp2]; ring
                    · have h1p2 : 1 - p2 ≠ p0 := fun h => hp2 (hFlip1.mp h)
                      simp [ha2, hr2, hp2, h1p2, hr01]
                  · by_cases hr2' : r2 = r1
                    · by_cases hp2 : p2 = 1 - (1 - p0)
                      · simp [ha2, hr2', hr01.symm, hp2, h11p]; ring
                      · have h1p2 : 1 - p2 ≠ 1 - p0 := fun h => hp2 (hFlip2.mp h)
                        have hp2' : p2 ≠ p0 := fun h => hp2 (h.trans h11p.symm)
                        simp [ha2, hr2', hr01.symm, hp2', h1p2, h11p]
                    · simp [ha2, hr2, hr2']
                · simp [ha2]
              · intro y _ hy; rw [hGadj_col m' r' U' hU'2 hg_m' m' (1 - p2) y p2 q2, if_neg (fun h => hy h.2), mul_zero]
              · intro h; exact (h (Finset.mem_univ q2)).elim
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
                have hxp : x = p2 := by
                  rcases qubit_cases_s3 p2 with rfl | rfl <;> rcases qubit_cases_s3 x with rfl | rfl <;>
                    first | rfl | exact (hx (by decide)).elim
                rw [hGadj_col m' r' U' hU'2 hg_m' m' x y p2 q2, hxp]
                simp [hU'_eq, Matrix.smul_apply, smul_eq_mul, hu_diag p2]
            · intro h; exact (h (Finset.mem_univ (1 - p2))).elim
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [hGadj_col m' r' U' hU'2 hg_m' k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
          · intro h; exact (h (Finset.mem_univ m')).elim
    · -- `g` is `SplitA` on `m0`, so `r ∈ {k0, k1}` and `split_adj_witness` supplies fresh witness at `r`!
      have hSw := split_adj_witness ctx g hg hNB0 hm0' hk01 s α β γ δ hα hβ hγ hδ hRel h0m h1m h0p h1p
      rcases qubit_cases_s3 a with rfl | rfl
      · have hrEq : r = k0 := by
          by_contra hne; rw [h0m c r, if_neg (by simp [hne])] at hNz; exact hNz rfl
        rw [hrEq]; exact hSw.1
      · have hrEq : r = k1 := by
          by_contra hne; rw [h1m c r, if_neg (by simp [hne])] at hNz; exact hNz rfl
        rw [hrEq]; exact hSw.2
  | @stepB m0 r h hh b d hNz hAR0 ih =>
    have hNB0 : ¬ HasBReach ctx m0 := fun h0 => hNB (HasBReach.stepB h hh b d hNz h0)
    obtain ⟨S, m', r0, r1, p0, sA, α, β, γ, δ, V, V', hS, hm', hr01, hNB',
      hα, hβ, hγ, hδ, hRel, hV1, hV2, hV'1, hV'2, hSm, hSm'⟩ := ih hNB0
    obtain ⟨r_out, B0, _, hB0_1, hB0_2, hh_m0⟩ := monoB_of_not_hasBReach ctx hGenB hNB0 h hh
    obtain ⟨r', B1, hNB_r', hB1_1, hB1_2, hh_m'⟩ := monoB_of_not_hasBReach ctx hGenB hNB' h hh
    have hrEq : r = r_out := by
      by_contra hne; rw [hh_m0 b d r, if_neg hne] at hNz; exact hNz rfl
    subst hrEq
    have hr'_ne : r' ≠ r := by
      intro hEq
      have hhU := (localLiftB_unitary_s3 h (ctx.hG_unit _ hh).1).1
      have hZeroB : B0ᴴ * B1 = 0 := by
        ext b1 b2
        have h0 := congrFun (congrFun hhU (b1, m0)) (b2, m')
        rw [Matrix.one_apply, if_neg (fun h => hm'.symm (congrArg Prod.snd h))] at h0
        rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
          Finset.sum_eq_single r] at h0
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hh_m0, hh_m', hEq] using h0
        · intro k _ hk; exact Finset.sum_eq_zero fun c _ => by simp [Matrix.conjTranspose_apply, hh_m0, hk]
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hB1_0 : B1 = 0 := by
        calc B1 = (B0 * B0ᴴ) * B1 := by rw [hB0_2, Matrix.one_mul]
          _ = B0 * (B0ᴴ * B1) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hZeroB, Matrix.mul_zero]
      have h1 := congrFun (congrFun hB1_1 0) 0
      simp [hB1_0] at h1
    have hHadj_col (x y : Bus B) (Q : CMatrix Qubit Qubit) (hQ2 : Q * Qᴴ = 1)
        (hh_x : ∀ b' d' r'', h (d', r'') (b', x) = if r'' = y then Q d' b' else 0)
        (k : Bus B) (p0' q0' p q : Qubit) :
        case4Block (localLiftB h)ᴴ k y (p0', q0') (p, q) =
          if k = x ∧ p0' = p then star (Q q q0') else 0 := by
      rw [case4Block_adj_s3, Matrix.conjTranspose_apply, case4Block_localLiftB_s3]
      by_cases hk : k = x
      · subst hk; rw [hh_x q0' q y, if_pos rfl]
        by_cases hp : p0' = p
        · simp [hp]
        · simp [hp, Ne.symm hp]
      · have hhZ : h (q, y) (q0', k) = 0 := by
          have hhU := (localLiftB_unitary_s3 h (ctx.hG_unit _ hh).1).2
          let Sset : Finset (Qubit × Bus B) := Finset.univ.image fun b' : Qubit => (b', x)
          have hSat : ∑ j ∈ Sset, h (q, y) j * star (h (q, y) j) = 1 := by
            rw [Finset.sum_image (fun i _ j _ h => congrArg Prod.fst h)]
            have hQqq : ∑ b' : Qubit, Q q b' * star (Q q b') = 1 := by
              have h0 := congrFun (congrFun hQ2 q) q
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h0
            simpa [hh_x] using hQqq
          exact unitary_row_zero_outside h hhU (q, y) Sset hSat (q0', k) (by
            intro hMem; rcases Finset.mem_image.mp hMem with ⟨b', _, hEq⟩
            exact hk (congrArg Prod.snd hEq).symm)
        simp [hk, hhZ]
    refine ⟨S * (localLiftB h)ᴴ, r', r0, r1, p0, sA, α, β, γ, δ, V * B0ᴴ, V' * B1ᴴ,
      ctx.hG_mul _ hS _ (ctx.hG_adj _ hh), hr'_ne, hr01, hNB_r', hα, hβ, hγ, hδ, hRel,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc (V * B0ᴴ)ᴴ * (V * B0ᴴ) = B0 * (Vᴴ * V) * B0ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hV1, Matrix.mul_one, hB0_2]
    · calc (V * B0ᴴ) * (V * B0ᴴ)ᴴ = V * (B0ᴴ * B0) * Vᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hB0_1, Matrix.mul_one, hV2]
    · calc (V' * B1ᴴ)ᴴ * (V' * B1ᴴ) = B1 * (V'ᴴ * V') * B1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hV'1, Matrix.mul_one, hB1_2]
    · calc (V' * B1ᴴ) * (V' * B1ᴴ)ᴴ = V' * (B1ᴴ * B1) * V'ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hB1_1, Matrix.mul_one, hV'2]
    · intro r2 a2 b2 p2 q2
      rw [case4Block_mul_s3]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single m0]
      · rw [Finset.sum_eq_single p2]
        · simp only [hHadj_col m0 r B0 hB0_2 hh_m0 m0 p2 _ p2 q2, and_self, ↓reduceIte, hSm r2 a2 b2 p2]
          split_ifs with h1 h2
          · simp only [Matrix.conjTranspose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp only [Matrix.conjTranspose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
            rw [hHadj_col m0 r B0 hB0_2 hh_m0 m0 x y p2 q2, if_neg (fun h => hx h.2), mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ p2)).elim
      · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
          rw [hHadj_col m0 r B0 hB0_2 hh_m0 k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ m0)).elim
    · intro r2 a2 b2 p2 q2
      rw [case4Block_mul_s3]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single p2]
        · simp only [hHadj_col m' r' B1 hB1_2 hh_m' m' p2 _ p2 q2, and_self, ↓reduceIte, hSm' r2 a2 b2 p2]
          split_ifs with h1 h2
          · simp only [Matrix.conjTranspose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp only [Matrix.conjTranspose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
            rw [hHadj_col m' r' B1 hB1_2 hh_m' m' x y p2 q2, if_neg (fun h => hx h.2), mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ p2)).elim
      · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
          rw [hHadj_col m' r' B1 hB1_2 hh_m' k x y p2 q2, if_neg (fun h => hk h.1), mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ m')).elim

/-- **Corollary (Pillar 1 Monomiality):** On `HasAReach ∩ ¬ HasBReach`, EVERY `MonoA(U)` gate is `IsZMonomial2x2 U`! -/
private lemma isZMonomial_of_hasAReach_not_hasBReach
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    {m : Bus B} (hAR : HasAReach ctx m) (hNB : ¬ HasBReach ctx m)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (m_out : Bus B) (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hg_m : ∀ a c r', g (c, r') (a, m) = if r' = m_out then U c a else 0) :
    IsZMonomial2x2 U := by
  obtain ⟨S, m', r0, r1, p0, sA, α, β, γ, δ, V, V', hS, hm', hr01, _,
    hα, hβ, hγ, hδ, hRel, hV1, hV2, hV'1, hV'2, hSm, hSm'⟩ :=
    hasSplitAWitness_of_hasAReach_not_hasBReach ctx hB1 hr3 hKer hEqA hGenA hGenB hAR hNB
  exact (splitAWitness_monoA_lock ctx hB1 hr3 hKer hEqA hGenA hS hm' hr01 hα hβ hγ hδ hRel
    hV1 hV2 hV'1 hV'2 hSm hSm' g hg m_out U hU1 hU2 hg_m).1

/-- Membership of `localCircuit w` in `ctx.G` when all letters are in `ctx.G`. -/
private lemma localCircuit_mem_of_letters_s3
    (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    localCircuit w ∈ ctx.G := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 : localCircuit ([] : List (LocalLetter B)) = 1 := rfl
    rw [h1]
    have hT := ctx.hT_mem
    have hU := (ctx.hG_unit ctx.T hT).1
    have hMul := ctx.hG_mul _ (ctx.hG_adj _ hT) _ hT
    rwa [hU] at hMul
  | append_singleton rest l ih =>
    have hApp : localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
      rw [localCircuit_append]; simp [localCircuit]
    rw [hApp]
    exact ctx.hG_mul _ (hw l (by simp)) _ (ih (fun l' hl' => hw l' (by simp [hl'])))

/-- A nonzero matrix block of `localCircuit w` preserves both `HasAReach` and `HasBReach`. -/
private lemma reach_iff_of_localCircuit_nz
    (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    ∀ {r col : Bus B} {a b p q : Qubit},
      case4Block (localCircuit w) r col (a, b) (p, q) ≠ 0 →
      (HasAReach ctx col ↔ HasAReach ctx r) ∧ (HasBReach ctx col ↔ HasBReach ctx r) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro r col a b p q hNz
    have hEq : r = col := by
      by_contra hne
      apply hNz
      simp [localCircuit, case4Block, hne]
    subst hEq
    exact ⟨Iff.rfl, Iff.rfl⟩
  | append_singleton rest l ih =>
    intro r col a b p q hNz
    have hApp : localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
      rw [localCircuit_append]; simp [localCircuit]
    rw [hApp, case4Block_mul_s3] at hNz
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hNz
    have hEx : ∃ k : Bus B, ∃ x : Qubit, ∃ y : Qubit,
        case4Block l.toMatrix r k (a, b) (x, y) * case4Block (localCircuit rest) k col (x, y) (p, q) ≠ 0 := by
      by_contra hAll
      push_neg at hAll
      apply hNz
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hAll k x y
    rcases hEx with ⟨k, x, y, hProd⟩
    have hL := left_ne_zero_of_mul hProd
    have hR := right_ne_zero_of_mul hProd
    have hIH := ih (fun l' hl' => hw l' (by simp [hl'])) hR
    have hlMem := hw l (by simp)
    cases l with
    | siteA g =>
      simp only [LocalLetter.toMatrix] at hL
      rw [case4Block_localLiftA_s3] at hL
      have hgNz : g (a, r) (x, k) ≠ 0 := by
        intro h0; apply hL; simp [h0]
      exact ⟨hIH.1.trans ⟨HasAReach.stepA g hlMem x a hgNz, hasAReach_stepA_rev g hlMem x a hgNz⟩,
        hIH.2.trans ⟨HasBReach.stepA g hlMem x a hgNz, hasBReach_stepA_rev g hlMem x a hgNz⟩⟩
    | siteB h =>
      simp only [LocalLetter.toMatrix] at hL
      rw [case4Block_localLiftB_s3] at hL
      have hhNz : h (b, r) (y, k) ≠ 0 := by
        intro h0; apply hL; simp [h0]
      exact ⟨hIH.1.trans ⟨HasAReach.stepB h hlMem y b hhNz, hasAReach_stepB_rev h hlMem y b hhNz⟩,
        hIH.2.trans ⟨HasBReach.stepB h hlMem y b hhNz, hasBReach_stepB_rev h hlMem y b hhNz⟩⟩

/-- **Subcase 4A (`¬ HasAReach ∧ ¬ HasBReach`):**
Every circuit maps `col` to a single bus with tensor product `UA ⊗ VB`. -/
private lemma b1_case4_neither_reach_singleBus
    (ctx : QuantumContext B)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    ∀ col : Bus B, ¬ HasAReach ctx col → ¬ HasBReach ctx col →
      ∃ (m : Bus B) (UA VB : CMatrix Qubit Qubit),
        ¬ HasAReach ctx m ∧ ¬ HasBReach ctx m ∧
        UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ VBᴴ * VB = 1 ∧ VB * VBᴴ = 1 ∧
        ∀ (r : Bus B) (a b p q : Qubit),
          case4Block (localCircuit w) r col (a, b) (p, q) =
            if r = m then UA a p * VB b q else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    intro col hNA hNB
    refine ⟨col, 1, 1, hNA, hNB, by simp, by simp, by simp, by simp, fun r a b p q => ?_⟩
    simp only [localCircuit, case4Block, Matrix.one_apply, Prod.mk.injEq]
    by_cases hr : r = col
    · by_cases ha : a = p <;> by_cases hb : b = q <;> simp [hr, ha, hb]
    · simp [hr]
  | append_singleton rest l ih =>
    intro col hNA hNB
    obtain ⟨m, UA, VB, hNA_m, hNB_m, hUA1, hUA2, hVB1, hVB2, hBlk⟩ :=
      ih (fun l' hl' => hw l' (by simp [hl'])) col hNA hNB
    have hlMem := hw l (by simp)
    have hCons : localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
      rw [localCircuit_append]; simp [localCircuit]
    cases l with
    | siteA g =>
      obtain ⟨m', U, hNA', hU1, hU2, hg_m⟩ := monoA_of_not_hasAReach ctx hGenA hNA_m g hlMem
      obtain ⟨c0, hU_nz⟩ := unitary_col_has_nonzero U hU1 0
      have hNB' : ¬ HasBReach ctx m' := fun h =>
        hNB_m (hasBReach_stepA_rev g hlMem 0 c0 (by rw [hg_m 0 c0 m', if_pos rfl]; exact hU_nz) h)
      refine ⟨m', U * UA, VB, hNA', hNB', ?_, ?_, hVB1, hVB2, fun r a b p q => ?_⟩
      · calc (U * UA)ᴴ * (U * UA) = UAᴴ * (Uᴴ * U) * UA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hU1, Matrix.mul_one, hUA1]
      · calc (U * UA) * (U * UA)ᴴ = U * (UA * UAᴴ) * Uᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUA2, Matrix.mul_one, hU2]
      · rw [hCons, case4Block_mul_s3]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_comm, Finset.sum_eq_single b]
          · simp only [LocalLetter.toMatrix, case4Block_localLiftA_s3, ↓reduceIte, hg_m _ a r, hBlk m _ b p q]
            by_cases hr : r = m'
            · simp only [hr, ↓reduceIte, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            · simp [hr]
          · intro y _ hy; exact Finset.sum_eq_zero fun x _ => by
              simp [LocalLetter.toMatrix, case4Block_localLiftA_s3, hy.symm]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [hBlk k x y p q, hk]
        · intro h; exact (h (Finset.mem_univ m)).elim
    | siteB h =>
      obtain ⟨m', V, hNB', hV1, hV2, hh_m⟩ := monoB_of_not_hasBReach ctx hGenB hNB_m h hlMem
      obtain ⟨d0, hV_nz⟩ := unitary_col_has_nonzero V hV1 0
      have hNA' : ¬ HasAReach ctx m' := fun h0 =>
        hNA_m (hasAReach_stepB_rev h hlMem 0 d0 (by rw [hh_m 0 d0 m', if_pos rfl]; exact hV_nz) h0)
      refine ⟨m', UA, V * VB, hNA', hNB', hUA1, hUA2, ?_, ?_, fun r a b p q => ?_⟩
      · calc (V * VB)ᴴ * (V * VB) = VBᴴ * (Vᴴ * V) * VB := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hV1, Matrix.mul_one, hVB1]
      · calc (V * VB) * (V * VB)ᴴ = V * (VB * VBᴴ) * Vᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hVB2, Matrix.mul_one, hV2]
      · rw [hCons, case4Block_mul_s3]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single a]
          · simp only [LocalLetter.toMatrix, case4Block_localLiftB_s3, ↓reduceIte, hh_m _ b r, hBlk m a _ p q]
            by_cases hr : r = m'
            · simp only [hr, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            · simp [hr]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by
              simp [LocalLetter.toMatrix, case4Block_localLiftB_s3, hx.symm]
          · intro h; exact (h (Finset.mem_univ a)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [hBlk k x y p q, hk]
        · intro h; exact (h (Finset.mem_univ m)).elim

/-- Uniform monomial column action of ANY `g ∈ G_A` on `HasAReach ∩ ¬ HasBReach` (combines `MonoA` + Pillar 1 and `SplitA`). -/
private lemma gateA_col_monomial_of_hasAReach_not_hasBReach
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    {m : Bus B} (hAR : HasAReach ctx m) (hNB : ¬ HasBReach ctx m)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (a : Qubit) :
    ∃ (a' : Qubit) (r' : Bus B) (c : ℂ),
      HasAReach ctx r' ∧ ¬ HasBReach ctx r' ∧ star c * c = 1 ∧
      ∀ (x : Qubit) (k : Bus B), g (x, k) (a, m) = if k = r' ∧ x = a' then c else 0 := by
  rcases isR3EquatorGate_col_dichotomy g (hGenA g hg) m with
    ⟨m_out, U, hU1, hU2, hg_m⟩ | ⟨_, m', k0, k1, s, α, β, γ, δ, _, _, hα, hβ, _, _, _, h0m, h1m, _, _⟩
  · have hZ := isZMonomial_of_hasAReach_not_hasBReach ctx hB1 hr3 hKer hEqA hGenA hGenB hAR hNB g hg
      m_out U hU1 hU2 hg_m
    rcases hZ with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · have hUa : star (U a a) * U a a = 1 := by
        have h0 := congrFun (congrFun hU1 a) a
        rcases qubit_cases_s3 a with rfl | rfl
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h0
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h0
      have hNz : g (a, m_out) (a, m) ≠ 0 := by
        rw [hg_m a a m_out, if_pos rfl]; exact phase_ne_zero_s3 hUa
      refine ⟨a, m_out, U a a, HasAReach.stepA g hg a a hNz hAR,
        fun h => hNB (hasBReach_stepA_rev g hg a a hNz h), hUa, fun x k => ?_⟩
      rw [hg_m a x k]
      by_cases hk : k = m_out
      · subst hk; rw [if_pos rfl]
        rcases qubit_cases_s3 a with rfl | rfl <;> rcases qubit_cases_s3 x with rfl | rfl <;>
          simp [h01, h10]
      · simp [hk]
    · have hUa : star (U (1 - a) a) * U (1 - a) a = 1 := by
        have h0 := congrFun (congrFun hU1 a) a
        rcases qubit_cases_s3 a with rfl | rfl
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h0
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h0
      have hNz : g (1 - a, m_out) (a, m) ≠ 0 := by
        rw [hg_m a (1 - a) m_out, if_pos rfl]; exact phase_ne_zero_s3 hUa
      refine ⟨1 - a, m_out, U (1 - a) a, HasAReach.stepA g hg a (1 - a) hNz hAR,
        fun h => hNB (hasBReach_stepA_rev g hg a (1 - a) hNz h), hUa, fun x k => ?_⟩
      rw [hg_m a x k]
      by_cases hk : k = m_out
      · subst hk; rw [if_pos rfl]
        rcases qubit_cases_s3 a with rfl | rfl <;> rcases qubit_cases_s3 x with rfl | rfl <;>
          simp [h00, h11]
      · simp [hk]
  · rcases qubit_cases_s3 a with rfl | rfl
    · have hNz : g (s, k0) (0, m) ≠ 0 := by rw [h0m s k0, if_pos ⟨rfl, rfl⟩]; exact phase_ne_zero_s3 hα
      refine ⟨s, k0, α, HasAReach.stepA g hg 0 s hNz hAR,
        fun h => hNB (hasBReach_stepA_rev g hg 0 s hNz h), hα, fun x k => ?_⟩
      rw [h0m x k]; by_cases hx : x = s <;> by_cases hk : k = k0 <;> simp [hx, hk]
    · have hNz : g (s, k1) (1, m) ≠ 0 := by rw [h1m s k1, if_pos ⟨rfl, rfl⟩]; exact phase_ne_zero_s3 hβ
      refine ⟨s, k1, β, HasAReach.stepA g hg 1 s hNz hAR,
        fun h => hNB (hasBReach_stepA_rev g hg 1 s hNz h), hβ, fun x k => ?_⟩
      rw [h1m x k]; by_cases hx : x = s <;> by_cases hk : k = k1 <;> simp [hx, hk]

/-- **Subcase 4B invariant (`HasAReach ∩ ¬ HasBReach`):**
Every circuit column `col` is Alice-monomial two-branch with matching Bob conjugates `V0 L0 V0ᴴ = V1 L0 V1ᴴ`. -/
private def IsCase4AMonoTwoBranch (ctx : QuantumContext B) (W : Circuit B) (col : Bus B) : Prop :=
  ∃ (r0 r1 : Bus B) (a0 a1 : Qubit) (V0 V1 : CMatrix Qubit Qubit),
    HasAReach ctx r0 ∧ ¬ HasBReach ctx r0 ∧
    HasAReach ctx r1 ∧ ¬ HasBReach ctx r1 ∧
    (r0 ≠ r1 ∨ a0 ≠ a1) ∧
    V0ᴴ * V0 = 1 ∧ V0 * V0ᴴ = 1 ∧
    V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1 ∧
    V0 * aliceBlock00 ctx.ω.matrix * V0ᴴ = V1 * aliceBlock00 ctx.ω.matrix * V1ᴴ ∧
    ∀ (r : Bus B) (a b p q : Qubit),
      case4Block W r col (a, b) (p, q) =
        if p = 0 then (if r = r0 ∧ a = a0 then V0 b q else 0)
        else (if r = r1 ∧ a = a1 then V1 b q else 0)

/-- **Subcase 4B Induction (`HasAReach ∩ ¬ HasBReach`):**
Preserves `IsCase4AMonoTwoBranch` across ALL local letters (using Pillar 1 on `siteA` and
`hAnn(W')` + `hAnn(W'ᴴ)` + `cayley_hamilton_sq_eq_imp_eq` on `siteB`)! -/
private lemma b1_case4_hasAReach_not_hasBReach_twoBranch
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    ∀ col : Bus B, HasAReach ctx col → ¬ HasBReach ctx col →
      IsCase4AMonoTwoBranch ctx (localCircuit w) col := by
  induction w using List.reverseRecOn with
  | nil =>
    intro col hAR hNB
    refine ⟨col, col, 0, 1, 1, 1, hAR, hNB, hAR, hNB, Or.inr Fin.zero_ne_one,
      by simp, by simp, by simp, by simp, rfl, fun r a b p q => ?_⟩
    simp only [localCircuit, case4Block, Matrix.one_apply, Prod.mk.injEq]
    rcases qubit_cases_s3 p with rfl | rfl <;> by_cases hr : r = col <;>
      by_cases ha : a = 0 <;> by_cases hb : b = q
    all_goals
      first
      | (have ha1 : a = 1 := (eq_sub_one_iff_ne_s3 0 a).mp ha; simp [hr, ha1, hb])
      | simp [hr, ha, hb]
  | append_singleton rest l ih =>
    have hwRest : ∀ l' ∈ rest, l'.toMatrix ∈ ctx.G := fun l' hl' => hw l' (by simp [hl'])
    have hIH := ih hwRest
    have hlMem := hw l (by simp)
    have hW'_mem : localCircuit (rest ++ [l]) ∈ ctx.G := localCircuit_mem_of_letters_s3 ctx (rest ++ [l]) hw
    have hCons : localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
      rw [localCircuit_append]; simp [localCircuit]
    cases l with
    | siteA g =>
      intro col hAR hNB
      obtain ⟨r0, r1, a0, a1, V0, V1, hAR0, hNB0, hAR1, hNB1, hDist,
        hV0_1, hV0_2, hV1_1, hV1_2, hComm, hBlk⟩ := hIH col hAR hNB
      obtain ⟨a0', r0', c0, hAR0', hNB0', hc0, hg0⟩ :=
        gateA_col_monomial_of_hasAReach_not_hasBReach ctx hB1 hr3 hKer hEqA hGenA hGenB hAR0 hNB0 g hlMem a0
      obtain ⟨a1', r1', c1, hAR1', hNB1', hc1, hg1⟩ :=
        gateA_col_monomial_of_hasAReach_not_hasBReach ctx hB1 hr3 hKer hEqA hGenA hGenB hAR1 hNB1 g hlMem a1
      have hDist' : r0' ≠ r1' ∨ a0' ≠ a1' := by
        by_contra hSame
        push_neg at hSame
        rcases hSame with ⟨hrEq, haEq⟩
        have hgU := (localLiftA_unitary_s3 g (ctx.hG_unit _ hlMem).1).1
        have hColNe : (a0, r0) ≠ (a1, r1) := by
          intro h; rcases hDist with hr | ha
          · exact hr (congrArg Prod.snd h)
          · exact ha (congrArg Prod.fst h)
        have h0 := congrFun (congrFun hgU (a0, r0)) (a1, r1)
        rw [Matrix.one_apply, if_neg hColNe] at h0
        rw [Matrix.mul_apply, Finset.sum_eq_single (a0', r0')] at h0
        · rw [Matrix.conjTranspose_apply, hg0 a0' r0', hg1 a0' r0', hrEq, haEq] at h0
          simp only [and_self, ↓reduceIte] at h0
          exact mul_ne_zero (star_ne_zero.mpr (phase_ne_zero_s3 hc0)) (phase_ne_zero_s3 hc1) h0
        · intro ⟨x, k⟩ _ hx
          simp only [Matrix.conjTranspose_apply, hg0 x k]
          by_cases hk : k = r0' ∧ x = a0'
          · exact (hx (Prod.ext hk.2 hk.1)).elim
          · simp [hk]
        · intro h; exact (h (Finset.mem_univ (a0', r0'))).elim
      have hV0'_1 : (c0 • V0)ᴴ * (c0 • V0) = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV0_1, hc0, one_smul]
      have hV0'_2 : (c0 • V0) * (c0 • V0)ᴴ = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV0_2,
          show c0 * star c0 = 1 by simpa [mul_comm] using hc0, one_smul]
      have hV1'_1 : (c1 • V1)ᴴ * (c1 • V1) = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV1_1, hc1, one_smul]
      have hV1'_2 : (c1 • V1) * (c1 • V1)ᴴ = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV1_2,
          show c1 * star c1 = 1 by simpa [mul_comm] using hc1, one_smul]
      have hComm' : (c0 • V0) * aliceBlock00 ctx.ω.matrix * (c0 • V0)ᴴ =
          (c1 • V1) * aliceBlock00 ctx.ω.matrix * (c1 • V1)ᴴ := by
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hc0, hc1, one_smul, hComm]
      refine ⟨r0', r1', a0', a1', c0 • V0, c1 • V1, hAR0', hNB0', hAR1', hNB1', hDist',
        hV0'_1, hV0'_2, hV1'_1, hV1'_2, hComm', fun r a b p q => ?_⟩
      rw [hCons, case4Block_mul_s3]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rcases qubit_cases_s3 p with rfl | rfl
      · rw [Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single a0]
          · rw [Finset.sum_eq_single b]
            · simp only [LocalLetter.toMatrix, case4Block_localLiftA_s3, ↓reduceIte, hg0 a r, hBlk r0 a0 b 0 q]
              by_cases h : r = r0' ∧ a = a0' <;> simp [h, Matrix.smul_apply, smul_eq_mul]
            · intro y _ hy; simp [LocalLetter.toMatrix, case4Block_localLiftA_s3, hy.symm]
            · intro h; exact (h (Finset.mem_univ b)).elim
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hBlk r0 x y 0 q, hx]
          · intro h; exact (h (Finset.mem_univ a0)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [hBlk k x y 0 q, hk]
        · intro h; exact (h (Finset.mem_univ r0)).elim
      · rw [Finset.sum_eq_single r1]
        · rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single b]
            · simp only [LocalLetter.toMatrix, case4Block_localLiftA_s3, ↓reduceIte, hg1 a r, hBlk r1 a1 b 1 q,
                one_ne_zero]
              by_cases h : r = r1' ∧ a = a1' <;> simp [h, Matrix.smul_apply, smul_eq_mul]
            · intro y _ hy; simp [LocalLetter.toMatrix, case4Block_localLiftA_s3, hy.symm]
            · intro h; exact (h (Finset.mem_univ b)).elim
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hBlk r1 x y 1 q, hx]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [hBlk k x y 1 q, hk]
        · intro h; exact (h (Finset.mem_univ r1)).elim
    | siteB h =>
      -- Step 1: For EVERY `c ∈ HasAReach ∩ ¬ HasBReach`, compute the exact two-branch form of `W' = localLiftB h * W`!
      have hTwoB (c : Bus B) (hARc : HasAReach ctx c) (hNBc : ¬ HasBReach ctx c) :
          ∃ (r0' r1' : Bus B) (a0 a1 : Qubit) (V0' V1' : CMatrix Qubit Qubit),
            HasAReach ctx r0' ∧ ¬ HasBReach ctx r0' ∧
            HasAReach ctx r1' ∧ ¬ HasBReach ctx r1' ∧
            (r0' ≠ r1' ∨ a0 ≠ a1) ∧
            V0'ᴴ * V0' = 1 ∧ V0' * V0'ᴴ = 1 ∧
            V1'ᴴ * V1' = 1 ∧ V1' * V1'ᴴ = 1 ∧
            (r0' = r1' → V0' * aliceBlock00 ctx.ω.matrix * V0'ᴴ = V1' * aliceBlock00 ctx.ω.matrix * V1'ᴴ) ∧
            ∀ (r : Bus B) (a b p q : Qubit),
              case4Block (localCircuit (rest ++ [.siteB h])) r c (a, b) (p, q) =
                if p = 0 then (if r = r0' ∧ a = a0 then V0' b q else 0)
                else (if r = r1' ∧ a = a1 then V1' b q else 0) := by
        obtain ⟨r0, r1, a0, a1, V0, V1, hAR0, hNB0, hAR1, hNB1, hDist,
          hV0_1, hV0_2, hV1_1, hV1_2, hComm, hBlk⟩ := hIH c hARc hNBc
        obtain ⟨r0', B0, hNB0', hB0_1, hB0_2, hh0⟩ := monoB_of_not_hasBReach ctx hGenB hNB0 h hlMem
        obtain ⟨r1', B1, hNB1', hB1_1, hB1_2, hh1⟩ := monoB_of_not_hasBReach ctx hGenB hNB1 h hlMem
        obtain ⟨d0, hB0_nz⟩ := unitary_col_has_nonzero B0 hB0_1 0
        obtain ⟨d1, hB1_nz⟩ := unitary_col_has_nonzero B1 hB1_1 0
        have hAR0' : HasAReach ctx r0' :=
          HasAReach.stepB h hlMem 0 d0 (by rw [hh0 0 d0 r0', if_pos rfl]; exact hB0_nz) hAR0
        have hAR1' : HasAReach ctx r1' :=
          HasAReach.stepB h hlMem 0 d1 (by rw [hh1 0 d1 r1', if_pos rfl]; exact hB1_nz) hAR1
        have hInj : r0' = r1' → r0 = r1 := by
          intro hEq
          by_contra hne
          have hhU := (localLiftB_unitary_s3 h (ctx.hG_unit _ hlMem).1).1
          have hZero : B0ᴴ * B1 = 0 := by
            ext x y
            have h0 := congrFun (congrFun hhU (x, r0)) (y, r1)
            rw [Matrix.one_apply, if_neg (fun h' => hne (congrArg Prod.snd h'))] at h0
            rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
              Finset.sum_eq_single r0'] at h0
            · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hh0, hh1, hEq] using h0
            · intro k _ hk; exact Finset.sum_eq_zero fun d _ => by simp [Matrix.conjTranspose_apply, hh0, hk]
            · intro h'; exact (h' (Finset.mem_univ r0')).elim
          have hB1_0 : B1 = 0 := by
            calc B1 = (B0 * B0ᴴ) * B1 := by rw [hB0_2, Matrix.one_mul]
              _ = B0 * (B0ᴴ * B1) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hZero, Matrix.mul_zero]
          have h1 := congrFun (congrFun hB1_1 0) 0
          simp [hB1_0] at h1
        have hDist' : r0' ≠ r1' ∨ a0 ≠ a1 := by
          by_cases hr' : r0' = r1'
          · exact Or.inr (hDist.resolve_left (not_not.mpr (hInj hr')))
          · exact Or.inl hr'
        have hEqB : r0' = r1' → B0 = B1 := by
          intro hEq
          have hrEq := hInj hEq
          ext d b
          have h1 := hh0 b d r0'
          have h2 := hh1 b d r0'
          rw [hrEq, hEq] at h1
          rw [hEq] at h2
          simp only [↓reduceIte] at h1 h2
          exact h1.symm.trans h2
        refine ⟨r0', r1', a0, a1, B0 * V0, B1 * V1, hAR0', hNB0', hAR1', hNB1', hDist',
          ?_, ?_, ?_, ?_, ?_, fun r a b p q => ?_⟩
        · calc (B0 * V0)ᴴ * (B0 * V0) = V0ᴴ * (B0ᴴ * B0) * V0 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hB0_1, Matrix.mul_one, hV0_1]
        · calc (B0 * V0) * (B0 * V0)ᴴ = B0 * (V0 * V0ᴴ) * B0ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hV0_2, Matrix.mul_one, hB0_2]
        · calc (B1 * V1)ᴴ * (B1 * V1) = V1ᴴ * (B1ᴴ * B1) * V1 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hB1_1, Matrix.mul_one, hV1_1]
        · calc (B1 * V1) * (B1 * V1)ᴴ = B1 * (V1 * V1ᴴ) * B1ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hV1_2, Matrix.mul_one, hB1_2]
        · intro hEq
          rw [hEqB hEq]
          calc (B1 * V0) * aliceBlock00 ctx.ω.matrix * (B1 * V0)ᴴ
              = B1 * (V0 * aliceBlock00 ctx.ω.matrix * V0ᴴ) * B1ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = B1 * (V1 * aliceBlock00 ctx.ω.matrix * V1ᴴ) * B1ᴴ := by rw [hComm]
            _ = (B1 * V1) * aliceBlock00 ctx.ω.matrix * (B1 * V1)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        · rw [hCons, case4Block_mul_s3]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rcases qubit_cases_s3 p with rfl | rfl
          · rw [Finset.sum_eq_single r0]
            · rw [Finset.sum_eq_single a0]
              · simp only [LocalLetter.toMatrix, case4Block_localLiftB_s3, hBlk r0 a0 _ 0 q, ↓reduceIte,
                  hh0 _ b r, and_self]
                by_cases ha : a = a0 <;> by_cases hr : r = r0' <;> simp [ha, hr]
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hBlk r0 x y 0 q, hx]
              · intro h'; exact (h' (Finset.mem_univ a0)).elim
            · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
                simp [hBlk k x y 0 q, hk]
            · intro h'; exact (h' (Finset.mem_univ r0)).elim
          · rw [Finset.sum_eq_single r1]
            · rw [Finset.sum_eq_single a1]
              · simp only [LocalLetter.toMatrix, case4Block_localLiftB_s3, hBlk r1 a1 _ 1 q, ↓reduceIte,
                  one_ne_zero, hh1 _ b r, and_self]
                by_cases ha : a = a1 <;> by_cases hr : r = r1' <;> simp [ha, hr]
              · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hBlk r1 x y 1 q, hx]
              · intro h'; exact (h' (Finset.mem_univ a1)).elim
            · intro k _ hk; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
                simp [hBlk k x y 1 q, hk]
            · intro h'; exact (h' (Finset.mem_univ r1)).elim
      -- Step 2: Prove `V0' L0 V0'ᴴ = V1' L0 V1'ᴴ` when `r0' ≠ r1'` via `hAnn(W')` + `hAnn(W'ᴴ)` + Cayley-Hamilton!
      intro col hAR hNB
      obtain ⟨r0', r1', a0, a1, V0', V1', hAR0', hNB0', hAR1', hNB1', hDist',
        hV0'_1, hV0'_2, hV1'_1, hV1'_2, hCommEq, hBlk'⟩ := hTwoB col hAR hNB
      refine ⟨r0', r1', a0, a1, V0', V1', hAR0', hNB0', hAR1', hNB1', hDist',
        hV0'_1, hV0'_2, hV1'_1, hV1'_2, ?_, hBlk'⟩
      by_cases hrEq : r0' = r1'
      · exact hCommEq hrEq
      · -- `r0' ≠ r1'`: find the unique preimage `(p_hit, col')` hitting `(1 - a0, r0')`!
        let W' : Circuit B := localCircuit (rest ++ [.siteB h])
        have hrNe : r0' ≠ r1' := hrEq
        have hBlkW' : ∀ (r : Bus B) (a b p q : Qubit),
            case4Block W' r col (a, b) (p, q) =
              if p = 0 then (if r = r0' ∧ a = a0 then V0' b q else 0)
              else (if r = r1' ∧ a = a1 then V1' b q else 0) := hBlk'
        have hW'U := ctx.hG_unit W' hW'_mem
        have h1a0 : (1 - a0 : Qubit) ≠ a0 := sub_one_ne_self_s3 a0
        have hPreEx : ∃ col' : Bus B, ∃ p' q' : Qubit,
            case4Block W' r0' col' (1 - a0, 0) (p', q') ≠ 0 := by
          by_contra hAll
          push_neg at hAll
          have h1 := congrFun (congrFun hW'U.2 ((1 - a0, 0), r0')) ((1 - a0, 0), r0')
          rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
          have hZ : (∑ z : Whole (Bus B), W' ((1 - a0, 0), r0') z * W'ᴴ z ((1 - a0, 0), r0')) = 0 :=
            Finset.sum_eq_zero fun ⟨⟨p', q'⟩, col'⟩ _ => by
              have h0 : W' ((1 - a0, 0), r0') ((p', q'), col') = 0 := hAll col' p' q'
              rw [h0, zero_mul]
          rw [hZ] at h1
          exact zero_ne_one h1
        rcases hPreEx with ⟨col', p_hit, q_hit, hHitNz⟩
        have hReachCol' := reach_iff_of_localCircuit_nz ctx (rest ++ [.siteB h]) hw hHitNz
        have hAR' : HasAReach ctx col' := hReachCol'.1.mpr hAR0'
        have hNB' : ¬ HasBReach ctx col' := fun h0 => hNB0' (hReachCol'.2.mp h0)
        have hColNe : col' ≠ col := by
          intro hEq
          subst hEq
          rw [hBlk' r0' (1 - a0) 0 p_hit q_hit] at hHitNz
          rcases qubit_cases_s3 p_hit with rfl | rfl
          · simp [h1a0] at hHitNz
          · simp [hrEq] at hHitNz
        obtain ⟨s0', s1', b0, b1, U0', U1', _, _, _, _, _,
          hU0'_1, hU0'_2, hU1'_1, hU1'_2, _, hBlkC'⟩ := hTwoB col' hAR' hNB'
        -- Apply `hAnn(W')` on `E_{col, col'}` (`col ≠ col'`)!
        have hAnnW' := (ctx.hAnn W' hW'_mem (matUnit col col') (hB1 col col' hColNe.symm)).1
        rw [partialTraceRight_offdiag_s3] at hAnnW'
        -- Define the hitting/other branches of `col'` according to `p_hit`:
        let U_hit : CMatrix Qubit Qubit := if p_hit = 0 then U0' else U1'
        let U_oth : CMatrix Qubit Qubit := if p_hit = 0 then U1' else U0'
        let s_oth : Bus B := if p_hit = 0 then s1' else s0'
        let b_oth : Qubit := if p_hit = 0 then b1 else b0
        have hUhit_1 : U_hitᴴ * U_hit = 1 := by rcases qubit_cases_s3 p_hit with rfl | rfl <;> simpa [U_hit]
        have hUhit_2 : U_hit * U_hitᴴ = 1 := by rcases qubit_cases_s3 p_hit with rfl | rfl <;> simpa [U_hit]
        have hUoth_1 : U_othᴴ * U_oth = 1 := by rcases qubit_cases_s3 p_hit with rfl | rfl <;> simpa [U_oth]
        have hUoth_2 : U_oth * U_othᴴ = 1 := by rcases qubit_cases_s3 p_hit with rfl | rfl <;> simpa [U_oth]
        have hHitEq : (if p_hit = 0 then s0' else s1') = r0' ∧ (if p_hit = 0 then b0 else b1) = 1 - a0 := by
          rw [hBlkC' r0' (1 - a0) 0 p_hit q_hit] at hHitNz
          rcases qubit_cases_s3 p_hit with rfl | rfl
          · simp only [↓reduceIte] at hHitNz ⊢
            by_contra hN; rw [if_neg (fun h' => hN ⟨h'.1.symm, h'.2.symm⟩)] at hHitNz; exact hHitNz rfl
          · simp only [one_ne_zero, ↓reduceIte] at hHitNz ⊢
            by_contra hN; rw [if_neg (fun h' => hN ⟨h'.1.symm, h'.2.symm⟩)] at hHitNz; exact hHitNz rfl
        have hBlkC'_p (r : Bus B) (a b p q : Qubit) :
            case4Block W' r col' (a, b) (p, q) =
              if p = p_hit then (if r = r0' ∧ a = 1 - a0 then U_hit b q else 0)
              else (if r = s_oth ∧ a = b_oth then U_oth b q else 0) := by
          change case4Block (localCircuit (rest ++ [.siteB h])) r col' (a, b) (p, q) = _
          rw [hBlkC' r a b p q]
          rcases qubit_cases_s3 p_hit with rfl | rfl <;> rcases qubit_cases_s3 p with rfl | rfl
          · simp only [↓reduceIte] at hHitEq
            simp [U_hit, hHitEq.1, hHitEq.2]
          · simp [U_oth, s_oth, b_oth]
          · simp [U_oth, s_oth, b_oth]
          · simp only [one_ne_zero, ↓reduceIte] at hHitEq
            simp [U_hit, hHitEq.1, hHitEq.2]
        -- Helper: `r0'` slice of `hAnnW'` at `(a0, q1; 1 - a0, q2)` equals `(V0' * L_{0, p_hit} * U_hitᴴ) q1 q2`!
        let L_0p : CMatrix Qubit Qubit := fun q1 q2 => ctx.ω.matrix (0, q1) (p_hit, q2)
        let L_1q : CMatrix Qubit Qubit := fun q1 q2 => ctx.ω.matrix (1, q1) (1 - p_hit, q2)
        have hL0p_ne : L_0p ≠ 0 := by
          rcases qubit_cases_s3 p_hit with rfl | rfl
          · exact L0_ne_zero ctx.ω hKer hEqA
          · exact b1_case4_L01_ne_zero ctx.ω.matrix hr3 hEqA
        have hTermR0 (q1 q2 : Qubit) :
            (case4Block W' r0' col * ctx.ω.matrix * (case4Block W' r0' col')ᴴ) (a0, q1) (1 - a0, q2) =
              (V0' * L_0p * U_hitᴴ) q1 q2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single p_hit]
          · have hIn (y : Qubit) :
                (∑ p1 : Qubit, ∑ x : Qubit, case4Block W' r0' col (a0, q1) (p1, x) * ctx.ω.matrix (p1, x) (p_hit, y)) =
                ∑ x : Qubit, V0' q1 x * ctx.ω.matrix (0, x) (p_hit, y) := by
              rw [Finset.sum_eq_single 0]
              · refine Finset.sum_congr rfl fun x _ => by simp [hBlkW' r0' a0 q1 0 x]
              · intro p1 _ hp1; exact Finset.sum_eq_zero fun x _ => by
                  rw [hBlkW' r0' a0 q1 p1 x, if_neg hp1, if_neg (fun h' => hrNe h'.1), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ 0)).elim
            simp only [hIn, hBlkC'_p r0' (1 - a0) q2 p_hit, ↓reduceIte, and_self, L_0p]
          · intro p2 _ hp2; exact Finset.sum_eq_zero fun y _ => by
              rw [hBlkC'_p r0' (1 - a0) q2 p2 y, if_neg hp2]
              have hNotBoth : ¬ (r0' = s_oth ∧ 1 - a0 = b_oth) := by
                intro ⟨hs, hb⟩
                let Srow : Finset (Whole (Bus B)) := Finset.univ.image fun q' : Qubit => ((p_hit, q'), col')
                have hSat : ∑ j ∈ Srow, W' ((1 - a0, 0), r0') j * star (W' ((1 - a0, 0), r0') j) = 1 := by
                  rw [Finset.sum_image (fun x _ y _ h' => congrArg (fun z => z.1.2) h')]
                  have hU00 : ∑ q' : Qubit, U_hit 0 q' * star (U_hit 0 q') = 1 := by
                    have h' := congrFun (congrFun hUhit_2 0) 0
                    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h'
                  have hEnt (q' : Qubit) : W' ((1 - a0, 0), r0') ((p_hit, q'), col') = U_hit 0 q' := by
                    simpa [case4Block] using hBlkC'_p r0' (1 - a0) 0 p_hit q'
                  simpa [hEnt] using hU00
                have hZall (q' : Qubit) : U_oth 0 q' = 0 := by
                  have hZq : W' ((1 - a0, 0), r0') ((p2, q'), col') = 0 :=
                    unitary_row_zero_outside W' hW'U.2 ((1 - a0, 0), r0') Srow hSat ((p2, q'), col') (by
                      intro hMem; rcases Finset.mem_image.mp hMem with ⟨q'', _, hEq⟩
                      exact hp2 (congrArg (fun z => z.1.1) hEq).symm)
                  have h' : case4Block W' r0' col' (1 - a0, 0) (p2, q') = 0 := hZq
                  rw [hBlkC'_p r0' (1 - a0) 0 p2 q', if_neg hp2, if_pos ⟨hs, hb⟩] at h'
                  exact h'
                have h1 := congrFun (congrFun hUoth_2 0) 0
                simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZall] at h1
              rw [if_neg hNotBoth, star_zero, mul_zero]
          · intro h'; exact (h' (Finset.mem_univ p_hit)).elim
        -- Notice every `r ∉ {r0', r1'}` has `case4Block W' r col = 0`, so `hAnnW'` reduces to `r0' + r1'`!
        have hSumPair (q1 q2 : Qubit) :
            (case4Block W' r0' col * ctx.ω.matrix * (case4Block W' r0' col')ᴴ) (a0, q1) (1 - a0, q2) +
            (case4Block W' r1' col * ctx.ω.matrix * (case4Block W' r1' col')ᴴ) (a0, q1) (1 - a0, q2) = 0 := by
          have h0 := congrFun (congrFun hAnnW' (a0, q1)) (1 - a0, q2)
          simp only [Matrix.sum_apply, Matrix.zero_apply] at h0
          rw [← Finset.sum_subset (s₁ := {r0', r1'}) (Finset.subset_univ _), Finset.sum_pair hrEq] at h0
          · exact h0
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hZ : (∑ x : Path, case4Block W' r col (a0, q1) x * ctx.ω.matrix x y) = 0 :=
              Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                rw [hBlk' r a0 q1 p q]; rcases qubit_cases_s3 p with rfl | rfl <;> simp [hr.1, hr.2]
            rw [hZ, zero_mul]
        -- Since `V0' * L_0p * U_hitᴴ ≠ 0`, the `r1'` term MUST be nonzero, forcing `a1 = a0`, `s_oth = r1'`, `b_oth = 1 - a0`!
        have hVLU_ne : V0' * L_0p * U_hitᴴ ≠ 0 := by
          intro hZ
          apply hL0p_ne
          calc L_0p = (V0'ᴴ * V0') * L_0p * (U_hitᴴ * U_hit) := by rw [hV0'_1, hUhit_1, Matrix.one_mul, Matrix.mul_one]
            _ = V0'ᴴ * (V0' * L_0p * U_hitᴴ) * U_hit := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
        have hR1_cond : a1 = a0 ∧ s_oth = r1' ∧ b_oth = 1 - a0 := by
          by_contra hN
          apply hVLU_ne
          ext q1 q2
          have h0 := hSumPair q1 q2
          rw [hTermR0 q1 q2] at h0
          have hR1z : (case4Block W' r1' col * ctx.ω.matrix * (case4Block W' r1' col')ᴴ) (a0, q1) (1 - a0, q2) = 0 := by
            by_cases ha1 : a1 = a0
            · have hNotC : ¬ (r1' = s_oth ∧ 1 - a0 = b_oth) := fun h' => hN ⟨ha1, h'.1.symm, h'.2.symm⟩
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun y _ => ?_
              rw [hBlkC'_p r1' (1 - a0) q2 p2 y]
              by_cases hp : p2 = p_hit
              · rw [if_pos hp, if_neg (fun h' => hrNe.symm h'.1), star_zero, mul_zero]
              · rw [if_neg hp, if_neg hNotC, star_zero, mul_zero]
            · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hZ : (∑ x : Path, case4Block W' r1' col (a0, q1) x * ctx.ω.matrix x y) = 0 :=
                Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                  rw [hBlkW' r1' a0 q1 p q]
                  rcases qubit_cases_s3 p with rfl | rfl
                  · simp [hrNe.symm]
                  · simp [Ne.symm ha1]
              rw [hZ, zero_mul]
          rw [hR1z, add_zero] at h0
          exact h0
        rcases hR1_cond with ⟨ha1_eq, hs_oth_eq, hb_oth_eq⟩
        -- Now compute the `r1'` term explicitly: `(V1' * L_1q * U_othᴴ) q1 q2`!
        have hTermR1 (q1 q2 : Qubit) :
            (case4Block W' r1' col * ctx.ω.matrix * (case4Block W' r1' col')ᴴ) (a0, q1) (1 - a0, q2) =
              (V1' * L_1q * U_othᴴ) q1 q2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          have h1p_ne : (1 - p_hit : Qubit) ≠ p_hit := sub_one_ne_self_s3 p_hit
          rw [Finset.sum_eq_single (1 - p_hit)]
          · have hIn (y : Qubit) :
                (∑ p1 : Qubit, ∑ x : Qubit, case4Block W' r1' col (a0, q1) (p1, x) * ctx.ω.matrix (p1, x) (1 - p_hit, y)) =
                ∑ x : Qubit, V1' q1 x * ctx.ω.matrix (1, x) (1 - p_hit, y) := by
              rw [Finset.sum_eq_single 1]
              · refine Finset.sum_congr rfl fun x _ => by simp [hBlkW' r1' a0 q1 1 x, ha1_eq]
              · intro p1 _ hp1; exact Finset.sum_eq_zero fun x _ => by
                  have hp0 : p1 = 0 := by rcases qubit_cases_s3 p1 with rfl | rfl; exact rfl; exact (hp1 rfl).elim
                  rw [hBlkW' r1' a0 q1 p1 x, if_pos hp0, if_neg (fun h' => hrNe.symm h'.1), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ 1)).elim
            simp only [hIn, hBlkC'_p r1' (1 - a0) q2 (1 - p_hit), if_neg h1p_ne,
              hs_oth_eq, hb_oth_eq, and_self, ↓reduceIte, L_1q]
          · intro p2 _ hp2; exact Finset.sum_eq_zero fun y _ => by
              have hpEq : p2 = p_hit := by
                rcases qubit_cases_s3 p_hit with rfl | rfl <;> rcases qubit_cases_s3 p2 with rfl | rfl <;>
                  first | rfl | exact (hp2 (by decide)).elim
              rw [hBlkC'_p r1' (1 - a0) q2 p2 y, if_pos hpEq, if_neg (fun h' => hrNe.symm h'.1), star_zero, mul_zero]
          · intro h'; exact (h' (Finset.mem_univ (1 - p_hit))).elim
        -- Now split on `p_hit = 0` vs `p_hit = 1`!
        rcases qubit_cases_s3 p_hit with hp0 | hp1
        · -- `p_hit = 0`: `V0' L0 U_hitᴴ + V1' L0 U_othᴴ = 0` ⇒ `(V0' L0 V0'ᴴ)² = (V1' L0 V1'ᴴ)²` ⇒ Cayley-Hamilton!
          have hSumMat : V0' * aliceBlock00 ctx.ω.matrix * U_hitᴴ = -(V1' * aliceBlock00 ctx.ω.matrix * U_othᴴ) := by
            ext q1 q2
            have h0 := hSumPair q1 q2
            rw [hTermR0 q1 q2, hTermR1 q1 q2] at h0
            have hL0 : L_0p = aliceBlock00 ctx.ω.matrix := by ext x y; simp [L_0p, hp0, aliceBlock00]
            have hL1 : L_1q = aliceBlock00 ctx.ω.matrix := by
              ext x y; simp only [L_1q, hp0, sub_zero, aliceBlock00]; exact (hEqA x y).symm
            rw [hL0, hL1] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hL0_herm : (aliceBlock00 ctx.ω.matrix)ᴴ = aliceBlock00 ctx.ω.matrix := by
            ext x y
            have hH := congrFun (congrFun ctx.ω.positive.isHermitian (0, x)) (0, y)
            simpa [aliceBlock00, Matrix.conjTranspose_apply] using hH
          have hSq : (V0' * aliceBlock00 ctx.ω.matrix * V0'ᴴ) * (V0' * aliceBlock00 ctx.ω.matrix * V0'ᴴ) =
              (V1' * aliceBlock00 ctx.ω.matrix * V1'ᴴ) * (V1' * aliceBlock00 ctx.ω.matrix * V1'ᴴ) := by
            have hMul := congrArg (fun M => M * Mᴴ) hSumMat
            dsimp only at hMul
            have hLHS : (V0' * aliceBlock00 ctx.ω.matrix * U_hitᴴ) * (V0' * aliceBlock00 ctx.ω.matrix * U_hitᴴ)ᴴ =
                (V0' * aliceBlock00 ctx.ω.matrix * V0'ᴴ) * (V0' * aliceBlock00 ctx.ω.matrix * V0'ᴴ) := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL0_herm, Matrix.mul_assoc]
              rw [show U_hitᴴ * (U_hit * (aliceBlock00 ctx.ω.matrix * V0'ᴴ)) =
                  (U_hitᴴ * U_hit) * (aliceBlock00 ctx.ω.matrix * V0'ᴴ) by simp only [Matrix.mul_assoc],
                hUhit_1, Matrix.one_mul]
              rw [show V0'ᴴ * (V0' * (aliceBlock00 ctx.ω.matrix * V0'ᴴ)) =
                  (V0'ᴴ * V0') * (aliceBlock00 ctx.ω.matrix * V0'ᴴ) by simp only [Matrix.mul_assoc],
                hV0'_1, Matrix.one_mul]
            have hRHS : (-(V1' * aliceBlock00 ctx.ω.matrix * U_othᴴ)) * (-(V1' * aliceBlock00 ctx.ω.matrix * U_othᴴ))ᴴ =
                (V1' * aliceBlock00 ctx.ω.matrix * V1'ᴴ) * (V1' * aliceBlock00 ctx.ω.matrix * V1'ᴴ) := by
              simp only [Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg,
                Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL0_herm, Matrix.mul_assoc]
              rw [show U_othᴴ * (U_oth * (aliceBlock00 ctx.ω.matrix * V1'ᴴ)) =
                  (U_othᴴ * U_oth) * (aliceBlock00 ctx.ω.matrix * V1'ᴴ) by simp only [Matrix.mul_assoc],
                hUoth_1, Matrix.one_mul]
              rw [show V1'ᴴ * (V1' * (aliceBlock00 ctx.ω.matrix * V1'ᴴ)) =
                  (V1'ᴴ * V1') * (aliceBlock00 ctx.ω.matrix * V1'ᴴ) by simp only [Matrix.mul_assoc],
                hV1'_1, Matrix.one_mul]
            rw [← hLHS, ← hRHS]
            exact hMul
          exact cayley_hamilton_sq_eq_imp_eq (aliceBlock00 ctx.ω.matrix) V0' V1'
            hV0'_1 hV0'_2 hV1'_1 hV1'_2 (L0_trace_ne_zero ctx.ω hKer hEqA) hSq
        · -- `p_hit = 1`: `hAnn(W'ᴴ)` on `E_{r0', r1'}` at `(0, b1; 1, b2)` forces `V0'ᴴ L0 V1' = 0`, contradicting `L0 ≠ 0`!
          exfalso
          have hAnnAdj := (ctx.hAnn W'ᴴ (ctx.hG_adj W' hW'_mem) (matUnit r0' r1') (hB1 r0' r1' hrNe)).1
          rw [partialTraceRight_offdiag_s3] at hAnnAdj
          -- Show `case4Block W' r0' k = 0` for all `k ∉ {col, col'}`!
          have hRowR0_zero (k : Bus B) (hk1 : k ≠ col) (hk2 : k ≠ col') : case4Block W' r0' k = 0 := by
            ext ⟨a, b⟩ ⟨p, q⟩
            by_cases ha : a = a0
            · subst ha
              let Srow : Finset (Whole (Bus B)) := Finset.univ.image fun q' : Qubit => ((0, q'), col)
              have hSat : ∑ j ∈ Srow, W' ((a, b), r0') j * star (W' ((a, b), r0') j) = 1 := by
                rw [Finset.sum_image (fun x _ y _ h' => congrArg (fun z => z.1.2) h')]
                have hVbb : ∑ q' : Qubit, V0' b q' * star (V0' b q') = 1 := by
                  have h' := congrFun (congrFun hV0'_2 b) b
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h'
                have hEnt (q' : Qubit) : W' ((a, b), r0') ((0, q'), col) = V0' b q' := by
                  simpa [case4Block] using hBlkW' r0' a b 0 q'
                simpa [hEnt] using hVbb
              exact unitary_row_zero_outside W' hW'U.2 ((a, b), r0') Srow hSat ((p, q), k) (by
                intro hMem; rcases Finset.mem_image.mp hMem with ⟨q', _, hEq⟩
                exact hk1 (congrArg Prod.snd hEq).symm)
            · have ha' : a = 1 - a0 := (eq_sub_one_iff_ne_s3 a0 a).mp ha
              subst ha'
              let Srow : Finset (Whole (Bus B)) := Finset.univ.image fun q' : Qubit => ((p_hit, q'), col')
              have hSat : ∑ j ∈ Srow, W' ((1 - a0, b), r0') j * star (W' ((1 - a0, b), r0') j) = 1 := by
                rw [Finset.sum_image (fun x _ y _ h' => congrArg (fun z => z.1.2) h')]
                have hUbb : ∑ q' : Qubit, U_hit b q' * star (U_hit b q') = 1 := by
                  have h' := congrFun (congrFun hUhit_2 b) b
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h'
                have hEnt (q' : Qubit) : W' ((1 - a0, b), r0') ((p_hit, q'), col') = U_hit b q' := by
                  simpa [case4Block] using hBlkC'_p r0' (1 - a0) b p_hit q'
                simpa [hEnt] using hUbb
              exact unitary_row_zero_outside W' hW'U.2 ((1 - a0, b), r0') Srow hSat ((p, q), k) (by
                intro hMem; rcases Finset.mem_image.mp hMem with ⟨q', _, hEq⟩
                exact hk2 (congrArg Prod.snd hEq).symm)
          have hV0L0V1 : V0'ᴴ * aliceBlock00 ctx.ω.matrix * V1' = 0 := by
            ext b1 b2
            have h0 := congrFun (congrFun hAnnAdj (0, b1)) (1, b2)
            simp only [Matrix.sum_apply, Matrix.zero_apply] at h0
            rw [← Finset.sum_subset (s₁ := {col, col'}) (Finset.subset_univ _), Finset.sum_pair hColNe.symm] at h0
            · -- `k = col'` term is 0 because `case4Block W'ᴴ col' r0' (0, b1) _ = 0` (since `p_hit = 1 ≠ 0` and `s_oth = r1' ≠ r0'`)!
              have hC'_zero : (case4Block W'ᴴ col' r0' * ctx.ω.matrix * (case4Block W'ᴴ col' r1')ᴴ) (0, b1) (1, b2) = 0 := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                refine Finset.sum_eq_zero fun y _ => ?_
                have hZ : (∑ x : Path, case4Block W'ᴴ col' r0' (0, b1) x * ctx.ω.matrix x y) = 0 :=
                  Finset.sum_eq_zero fun ⟨a, b⟩ _ => by
                    rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hBlkC'_p r0' a b 0 b1]
                    simp [hp1, hs_oth_eq, hrNe]
                rw [hZ, zero_mul]
              rw [hC'_zero, add_zero] at h0
              -- `k = col` term equals `(V0'ᴴ * L_{a0, a0} * V1') b1 b2 = (V0'ᴴ * L0 * V1') b1 b2`!
              have hC_val : (case4Block W'ᴴ col r0' * ctx.ω.matrix * (case4Block W'ᴴ col r1')ᴴ) (0, b1) (1, b2) =
                  (V0'ᴴ * aliceBlock00 ctx.ω.matrix * V1') b1 b2 := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                rw [Finset.sum_eq_single a0]
                · have hIn (y : Qubit) :
                      (∑ x1 : Qubit, ∑ x2 : Qubit,
                        case4Block W'ᴴ col r0' (0, b1) (x1, x2) * ctx.ω.matrix (x1, x2) (a0, y)) =
                      ∑ x2 : Qubit, star (V0' x2 b1) * ctx.ω.matrix (a0, x2) (a0, y) := by
                    rw [Finset.sum_eq_single a0]
                    · refine Finset.sum_congr rfl fun x2 _ => by
                        rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hBlkW' r0' a0 x2 0 b1]; simp
                    · intro x1 _ hx1; exact Finset.sum_eq_zero fun x2 _ => by
                        rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hBlkW' r0' x1 x2 0 b1]; simp [hx1]
                    · intro h'; exact (h' (Finset.mem_univ a0)).elim
                  simp only [hIn]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [case4Block_adj_s3, Matrix.conjTranspose_apply, hBlkW' r1' a0 y 1 b2]
                  simp only [one_ne_zero, ↓reduceIte, ha1_eq, and_self, star_star]
                  congr 1
                  refine Finset.sum_congr rfl fun x2 _ => ?_
                  congr 1
                  rcases qubit_cases_s3 a0 with rfl | rfl
                  · rfl
                  · exact (hEqA x2 y).symm
                · intro y1 _ hy1; exact Finset.sum_eq_zero fun y2 _ => by
                    rw [case4Block_adj_s3 W' col r1', Matrix.conjTranspose_apply, hBlkW' r1' y1 y2 1 b2]
                    simp [ha1_eq, hy1]
                · intro h'; exact (h' (Finset.mem_univ a0)).elim
              rw [hC_val] at h0
              exact h0
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hZ : (∑ x : Path, case4Block W'ᴴ k r0' (0, b1) x * ctx.ω.matrix x y) = 0 :=
                Finset.sum_eq_zero fun x _ => by
                  rw [case4Block_adj_s3, hRowR0_zero k hk.1 hk.2, Matrix.conjTranspose_zero, Matrix.zero_apply, zero_mul]
              rw [hZ, zero_mul]
          apply L0_ne_zero ctx.ω hKer hEqA
          calc aliceBlock00 ctx.ω.matrix
              = (V0' * V0'ᴴ) * aliceBlock00 ctx.ω.matrix * (V1' * V1'ᴴ) := by
                  rw [hV0'_2, hV1'_2, Matrix.one_mul, Matrix.mul_one]
            _ = V0' * (V0'ᴴ * aliceBlock00 ctx.ω.matrix * V1') * V1'ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hV0L0V1, Matrix.mul_zero, Matrix.zero_mul]

/-- **COMPLETE CASE I (`¬ HasBReach ctx col`):**
For EVERY word `w` in `ctx.G` and EVERY bus `col` with `¬ HasBReach ctx col`,
`FullRotatedEquatorB (localCircuit w * (ctx.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ)` holds! -/
theorem b1_case4_noBReach_fullEq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hL0_nb : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (col : Bus B) (hNB : ¬ HasBReach ctx col) :
    FullRotatedEquatorB (localCircuit w * (ctx.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ) := by
  by_cases hAR : HasAReach ctx col
  · obtain ⟨r0, r1, a0, a1, V0, V1, _, _, _, _, _,
      hV0_1, hV0_2, hV1_1, hV1_2, hComm, hBlk⟩ :=
      b1_case4_hasAReach_not_hasBReach_twoBranch ctx hB1 hr3 hKer hEqA hGenA hGenB w hw col hAR hNB
    exact b1_case4_twoBranchB_fullEq ctx.ω.matrix ctx.ω.positive.isHermitian hEqA hEqB hL0_nb (localCircuit w) col
      (fun r a => if r = r0 ∧ a = a0 then 1 else 0)
      (fun r a => if r = r1 ∧ a = a1 then 1 else 0)
      V0 V1 hV0_1 hV0_2 hV1_1 hV1_2 hComm (fun r a b p q => by
        rw [hBlk r a b p q]
        rcases qubit_cases_s3 p with rfl | rfl <;> by_cases h : (r = r0 ∧ a = a0) <;>
          by_cases h' : (r = r1 ∧ a = a1) <;> simp [h, h'])
  · obtain ⟨m, UA, VB, _, _, _, _, hVB1, hVB2, hBlk⟩ :=
      b1_case4_neither_reach_singleBus ctx hGenA hGenB w hw col hAR hNB
    exact b1_case4_twoBranchB_fullEq ctx.ω.matrix ctx.ω.positive.isHermitian hEqA hEqB hL0_nb (localCircuit w) col
      (fun r a => if r = m then UA a 0 else 0)
      (fun r a => if r = m then UA a 1 else 0)
      VB VB hVB1 hVB2 hVB1 hVB2 rfl (fun r a b p q => by
        rw [hBlk r a b p q]
        rcases qubit_cases_s3 p with rfl | rfl <;> by_cases hr : r = m <;> simp [hr])

end Case4Step3CaseI

/-! ## Part 5A: Complete Class 3 (`¬ HasAReach ∧ HasBReach`) via `ctx.swap` + Case I -/

section Case4Step3Class3

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma finrank_ker_swap_le_s3 (ω : CMatrix Path Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (swapPathMatrix ω))) ≤ 1 := by
  let eSwap : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun x p => x p.swap
      invFun := fun x p => x p.swap
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hMapKer : ∀ x ∈ LinearMap.ker (Matrix.toLin' (swapPathMatrix ω)),
      eSwap x ∈ LinearMap.ker (Matrix.toLin' ω) := by
    intro x hx
    change ω.mulVec (eSwap x) = 0
    ext ⟨a, b⟩
    have h0 := congrFun hx (b, a)
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h0 ⊢
    rw [Finset.sum_comm]
    simpa [eSwap, swapPathMatrix] using h0
  let fKer : LinearMap.ker (Matrix.toLin' (swapPathMatrix ω)) →ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' ω) :=
    { toFun := fun x => ⟨eSwap x.1, hMapKer x.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hInj : Function.Injective fKer := fun x y hxy =>
    Subtype.ext (eSwap.injective (congrArg Subtype.val hxy))
  exact (LinearMap.finrank_le_finrank_of_injective hInj).trans hKer

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma sliceSubspaceA_swap_finrank_s3 (ω : CMatrix Path Path) :
    Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) =
      Module.finrank ℂ (sliceSubspaceA ω) := by
  let eMat : CMatrix Qubit Qubit ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun v i j => v (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eFlip : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun v p => v p.swap
      invFun := fun v p => v p.swap
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : CMatrix Path Path := fun p q => ω (p.1, q.1) (p.2, q.2)
  have hL : eMat.toLinearMap.comp ((sliceALinear ω).comp (eMat.symm.toLinearMap.comp eFlip.toLinearMap)) =
      Matrix.mulVecLin M := by
    ext v ⟨a1, a2⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eMat, eFlip, sliceALinear,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rfl
  have hLsw : eMat.toLinearMap.comp ((sliceALinear (swapPathMatrix ω)).comp
      (eMat.symm.toLinearMap.comp eFlip.toLinearMap)) = Matrix.mulVecLin Mᵀ := by
    ext v ⟨b1, b2⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eMat, eFlip, sliceALinear,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, swapPathMatrix,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rfl
  have hRank1 : Module.finrank ℂ (sliceSubspaceA ω) = M.rank := by
    have hEqRange : LinearMap.range (Matrix.mulVecLin M) =
        Submodule.map eMat.toLinearMap (sliceSubspaceA ω) := by
      rw [← hL, LinearMap.range_comp, LinearMap.range_comp]
      have hSurj : LinearMap.range (eMat.symm.toLinearMap.comp eFlip.toLinearMap) = ⊤ := by
        rw [LinearMap.range_eq_top]
        exact eMat.symm.surjective.comp eFlip.surjective
      rw [hSurj, Submodule.map_top]; rfl
    rw [Matrix.rank, hEqRange, LinearEquiv.finrank_map_eq]
  have hRank2 : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) = Mᵀ.rank := by
    have hEqRange : LinearMap.range (Matrix.mulVecLin Mᵀ) =
        Submodule.map eMat.toLinearMap (sliceSubspaceA (swapPathMatrix ω)) := by
      rw [← hLsw, LinearMap.range_comp, LinearMap.range_comp]
      have hSurj : LinearMap.range (eMat.symm.toLinearMap.comp eFlip.toLinearMap) = ⊤ := by
        rw [LinearMap.range_eq_top]
        exact eMat.symm.surjective.comp eFlip.surjective
      rw [hSurj, Submodule.map_top]; rfl
    rw [Matrix.rank, hEqRange, LinearEquiv.finrank_map_eq]
  rw [hRank1, hRank2, Matrix.rank_transpose]

private lemma swap_localLiftA_mem_s3 (ctx : QuantumContext B) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) : localLiftB g ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G
  rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
  exact hg

private lemma swap_localLiftB_mem_s3 (ctx : QuantumContext B) (h : SiteGate B)
    (hh : localLiftB h ∈ ctx.G) : localLiftA h ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftA h) ∈ ctx.G
  rwa [swapWholeMatrix_localLiftA]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def swapLetter_s3 : LocalLetter B → LocalLetter B
  | .siteA g => .siteB g
  | .siteB h => .siteA h

omit [Nonempty B] in
private lemma localCircuit_map_swapLetter_s3 (ws : List (LocalLetter B)) :
    localCircuit (ws.map swapLetter_s3) = swapWholeMatrix (localCircuit ws) := by
  induction ws with
  | nil =>
    ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
    simp only [List.map_nil, localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
      Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply,
      Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : (a1 = a2 ∧ b1 = b2) ∧ r1 = r2
    · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; simp
    · have h' : ¬ ((b1 = b2 ∧ a1 = a2) ∧ r1 = r2) := fun ⟨⟨h1, h2⟩, h3⟩ => h ⟨⟨h2, h1⟩, h3⟩
      simp [h, h']
  | cons l rest ih =>
    have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
      (Matrix.submatrix_mul_equiv U V _ _ _).symm
    cases l with
    | siteA g =>
      simp only [List.map_cons, swapLetter_s3, localCircuit, LocalLetter.toMatrix, ih, hSwMul]
      rw [swapWholeMatrix_localLiftA]
    | siteB h =>
      simp only [List.map_cons, swapLetter_s3, localCircuit, LocalLetter.toMatrix, ih, hSwMul]
      rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]

private lemma swap_localLiftA_iff_s3 (ctx : QuantumContext B) (g : SiteGate B) :
    localLiftA g ∈ ctx.swap.G ↔ localLiftB g ∈ ctx.G := by
  constructor
  · intro hx
    have : swapWholeMatrix (localLiftA g) ∈ ctx.G := hx
    rwa [swapWholeMatrix_localLiftA] at this
  · intro hx
    exact swap_localLiftB_mem_s3 ctx g hx

private lemma swap_localLiftB_iff_s3 (ctx : QuantumContext B) (h : SiteGate B) :
    localLiftB h ∈ ctx.swap.G ↔ localLiftA h ∈ ctx.G := by
  constructor
  · intro hx
    have : swapWholeMatrix (localLiftB h) ∈ ctx.G := hx
    rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive] at this
    exact this
  · intro hx
    exact swap_localLiftA_mem_s3 ctx h hx

private lemma hasAReach_swap_iff_hasBReach (ctx : QuantumContext B) (m : Bus B) :
    HasAReach ctx.swap m ↔ HasBReach ctx m := by
  constructor
  · intro h
    induction h with
    | base g hg hSp => exact HasBReach.base g ((swap_localLiftA_iff_s3 ctx g).mp hg) hSp
    | stepA g hg a c hNz _ ih => exact HasBReach.stepB g ((swap_localLiftA_iff_s3 ctx g).mp hg) a c hNz ih
    | stepB h hh b d hNz _ ih => exact HasBReach.stepA h ((swap_localLiftB_iff_s3 ctx h).mp hh) b d hNz ih
  · intro h
    induction h with
    | base h hh hSp => exact HasAReach.base h ((swap_localLiftA_iff_s3 ctx h).mpr hh) hSp
    | stepA g hg a c hNz _ ih => exact HasAReach.stepB g ((swap_localLiftB_iff_s3 ctx g).mpr hg) a c hNz ih
    | stepB h hh b d hNz _ ih => exact HasAReach.stepA h ((swap_localLiftA_iff_s3 ctx h).mpr hh) b d hNz ih

private lemma hasBReach_swap_iff_hasAReach (ctx : QuantumContext B) (m : Bus B) :
    HasBReach ctx.swap m ↔ HasAReach ctx m := by
  constructor
  · intro h
    induction h with
    | base h hh hSp => exact HasAReach.base h ((swap_localLiftB_iff_s3 ctx h).mp hh) hSp
    | stepA g hg a c hNz _ ih => exact HasAReach.stepB g ((swap_localLiftA_iff_s3 ctx g).mp hg) a c hNz ih
    | stepB h hh b d hNz _ ih => exact HasAReach.stepA h ((swap_localLiftB_iff_s3 ctx h).mp hh) b d hNz ih
  · intro h
    induction h with
    | base g hg hSp => exact HasBReach.base g ((swap_localLiftB_iff_s3 ctx g).mpr hg) hSp
    | stepA g hg a c hNz _ ih => exact HasBReach.stepB g ((swap_localLiftB_iff_s3 ctx g).mpr hg) a c hNz ih
    | stepB h hh b d hNz _ ih => exact HasBReach.stepA h ((swap_localLiftA_iff_s3 ctx h).mpr hh) b d hNz ih

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma R0_ne_zero_s3 (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqB : EquatorB ω.matrix) :
    bobBlock00 ω.matrix ≠ 0 := by
  intro hZ
  apply R0_trace_ne_zero ω hKer hEqB
  simp [hZ]

/-- **COMPLETE CLASS 3 (`¬ HasAReach ∧ HasBReach`):**
Applies Case I (`b1_case4_hasAReach_not_hasBReach_twoBranch`) to `ctx.swap` using
`sliceSubspaceA_swap_finrank` (`detA = detB` ⇒ `rkB = 3`), yielding Bob-monomial two-branch form:
- if `r0 = r1`, `OneBusB` → `b1_case4_oneBusB_fullEq` ⇒ `FullRotatedEquatorB`;
- if `r0 ≠ r1`, `hAnn(W)` on `E_{col, col'}` forces `b0 = b1` → `UniformRayB` → `b1_case4_uniformRayB_fullEq`! -/
theorem b1_case4_noAReach_fullEq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqB : EquatorB ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (col : Bus B) (hNA : ¬ HasAReach ctx col) (hBR : HasBReach ctx col) :
    FullRotatedEquatorB (localCircuit w * (ctx.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ) := by
  let wSw : List (LocalLetter B) := w.map swapLetter_s3
  have hwSw : ∀ l ∈ wSw, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
    cases l0 with
    | siteA g => exact swap_localLiftA_mem_s3 ctx g (hw (.siteA g) hl0)
    | siteB h => exact swap_localLiftB_mem_s3 ctx h (hw (.siteB h) hl0)
  have hGenA_sw : ∀ x : SiteGate B, localLiftA x ∈ ctx.swap.G → IsR3EquatorGate x := fun x hx =>
    hGenB x ((swap_localLiftA_iff_s3 ctx x).mp hx)
  have hGenB_sw : ∀ x : SiteGate B, localLiftB x ∈ ctx.swap.G → IsR3EquatorGate x := fun x hx =>
    hGenA x ((swap_localLiftB_iff_s3 ctx x).mp hx)
  have hr3_sw : Module.finrank ℂ (sliceSubspaceA ctx.swap.ω.matrix) = 3 := by
    simpa [QuantumContext.swap] using (sliceSubspaceA_swap_finrank_s3 ctx.ω.matrix).trans hr3
  have hAllB (c : Bus B) (hNAc : ¬ HasAReach ctx c) (hBRc : HasBReach ctx c) :
      ∃ (r0 r1 : Bus B) (b0 b1 : Qubit) (U0 U1 : CMatrix Qubit Qubit),
        (r0 ≠ r1 ∨ b0 ≠ b1) ∧
        U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1 ∧ U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1 ∧
        U0 * bobBlock00 ctx.ω.matrix * U0ᴴ = U1 * bobBlock00 ctx.ω.matrix * U1ᴴ ∧
        ∀ (r : Bus B) (a b p q : Qubit),
          case4Block (localCircuit w) r c (a, b) (p, q) =
            if q = 0 then (if r = r0 ∧ b = b0 then U0 a p else 0)
            else (if r = r1 ∧ b = b1 then U1 a p else 0) := by
    obtain ⟨r0, r1, b0, b1, U0, U1, _, _, _, _, hDist,
      hU0_1, hU0_2, hU1_1, hU1_2, hComm, hBlkSw⟩ :=
      b1_case4_hasAReach_not_hasBReach_twoBranch ctx.swap (isDiagonalB1_swap ctx hB1)
        hr3_sw (finrank_ker_swap_le_s3 ctx.ω.matrix hKer)
        (fun b1 b2 => hEqB b1 b2) hGenA_sw hGenB_sw wSw hwSw c
        ((hasAReach_swap_iff_hasBReach ctx c).mpr hBRc)
        (fun h => hNAc ((hasBReach_swap_iff_hasAReach ctx c).mp h))
    have hL0Sw : aliceBlock00 ctx.swap.ω.matrix = bobBlock00 ctx.ω.matrix := by
      ext x y
      simp [QuantumContext.swap, Density.reindex, aliceBlock00, bobBlock00]
    rw [hL0Sw] at hComm
    refine ⟨r0, r1, b0, b1, U0, U1, hDist, hU0_1, hU0_2, hU1_1, hU1_2, hComm, fun r a b p q => ?_⟩
    have hEq := hBlkSw r b a q p
    rw [localCircuit_map_swapLetter_s3] at hEq
    simpa [case4Block, swapWholeMatrix, swapWholeEquiv] using hEq
  obtain ⟨r0, r1, b0, b1, U0, U1, hDist, hU0_1, hU0_2, hU1_1, hU1_2, hComm, hBlk⟩ :=
    hAllB col hNA hBR
  by_cases hrEq : r0 = r1
  · -- `r0 = r1`: `OneBusB`!
    have hbNe : b0 ≠ b1 := hDist.resolve_left (not_not.mpr hrEq)
    have hb1 : b1 = 1 - b0 := (eq_sub_one_iff_ne_s3 b0 b1).mp hbNe.symm
    let VB : CMatrix Qubit Qubit := if b0 = 0 then 1 else ![![0, 1], ![1, 0]]
    have hVB1 : VBᴴ * VB = 1 := by
      rcases qubit_cases_s3 b0 with rfl | rfl
      · simp [VB]
      · ext i j; rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
          simp [VB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hVB2 : VB * VBᴴ = 1 := by
      rcases qubit_cases_s3 b0 with rfl | rfl
      · simp [VB]
      · ext i j; rcases qubit_cases_s3 i with rfl | rfl <;> rcases qubit_cases_s3 j with rfl | rfl <;>
          simp [VB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    exact b1_case4_oneBusB_fullEq ctx.ω.matrix hEqB (localCircuit w) col r0 VB U0 U1 hVB1 hVB2 hComm
      (fun r a b p q => by
        rw [hBlk r a b p q, ← hrEq, hb1]
        rcases qubit_cases_s3 b0 with rfl | rfl <;> rcases qubit_cases_s3 b with rfl | rfl <;>
          rcases qubit_cases_s3 q with rfl | rfl <;> by_cases hr : r = r0 <;> simp [VB, hr])
  · -- `r0 ≠ r1`: prove `b0 = b1` directly from `hAnn(W)` on `E_{col, col'}`!
    have hbEq : b0 = b1 := by
      by_contra hbNe
      have hbNe' : b0 ≠ b1 := hbNe
      have hb1 : b1 = 1 - b0 := (eq_sub_one_iff_ne_s3 b0 b1).mp hbNe'.symm
      let W : Circuit B := localCircuit w
      have hW_mem : W ∈ ctx.G := localCircuit_mem_of_letters_s3 ctx w hw
      have hWU := ctx.hG_unit W hW_mem
      have h1b0 : (1 - b0 : Qubit) ≠ b0 := sub_one_ne_self_s3 b0
      have hPreEx : ∃ col' : Bus B, ∃ p' q' : Qubit,
          case4Block W r0 col' (0, 1 - b0) (p', q') ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hWU.2 ((0, 1 - b0), r0)) ((0, 1 - b0), r0)
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
        have hZ : (∑ z : Whole (Bus B), W ((0, 1 - b0), r0) z * Wᴴ z ((0, 1 - b0), r0)) = 0 :=
          Finset.sum_eq_zero fun ⟨⟨p', q'⟩, col'⟩ _ => by
            have h0 : W ((0, 1 - b0), r0) ((p', q'), col') = 0 := hAll col' p' q'
            rw [h0, zero_mul]
        rw [hZ] at h1
        exact zero_ne_one h1
      rcases hPreEx with ⟨col', p_hit, q_hit, hHitNz⟩
      -- `r0` is reached from `col` via `U0`, so `¬ HasAReach ctx r0 ∧ HasBReach ctx r0`, hence same for `col'`!
      obtain ⟨a0_nz, hU0_nz⟩ := unitary_col_has_nonzero U0 hU0_1 0
      have hColToR0 : case4Block W r0 col (a0_nz, b0) (0, 0) ≠ 0 := by
        rw [hBlk r0 a0_nz b0 0 0]; simp [hU0_nz]
      have hReachR0 := reach_iff_of_localCircuit_nz ctx w hw hColToR0
      have hReachCol' := reach_iff_of_localCircuit_nz ctx w hw hHitNz
      have hNA' : ¬ HasAReach ctx col' := fun h => hNA (hReachR0.1.mpr (hReachCol'.1.mp h))
      have hBR' : HasBReach ctx col' := hReachCol'.2.mpr (hReachR0.2.mp hBR)
      have hColNe : col' ≠ col := by
        intro hEq; subst hEq
        rw [hBlk r0 0 (1 - b0) p_hit q_hit] at hHitNz
        rcases qubit_cases_s3 q_hit with rfl | rfl
        · simp [h1b0] at hHitNz
        · simp [hrEq] at hHitNz
      obtain ⟨s0, s1, c0, c1, V0, V1, _, hV0_1, hV0_2, hV1_1, hV1_2, _, hBlkC'⟩ :=
        hAllB col' hNA' hBR'
      let V_hit : CMatrix Qubit Qubit := if q_hit = 0 then V0 else V1
      have hVhit_1 : V_hitᴴ * V_hit = 1 := by rcases qubit_cases_s3 q_hit with rfl | rfl <;> simpa [V_hit]
      have hVhit_2 : V_hit * V_hitᴴ = 1 := by rcases qubit_cases_s3 q_hit with rfl | rfl <;> simpa [V_hit]
      have hHitEq : (if q_hit = 0 then s0 else s1) = r0 ∧ (if q_hit = 0 then c0 else c1) = 1 - b0 := by
        rw [hBlkC' r0 0 (1 - b0) p_hit q_hit] at hHitNz
        rcases qubit_cases_s3 q_hit with rfl | rfl
        · simp only [↓reduceIte] at hHitNz ⊢
          by_contra hN; rw [if_neg (fun h => hN ⟨h.1.symm, h.2.symm⟩)] at hHitNz; exact hHitNz rfl
        · simp only [one_ne_zero, ↓reduceIte] at hHitNz ⊢
          by_contra hN; rw [if_neg (fun h => hN ⟨h.1.symm, h.2.symm⟩)] at hHitNz; exact hHitNz rfl
      -- On `col'`, at `(1 - b0, r0)`, ONLY `q = q_hit` is nonzero (by unitarity saturation of `V_hit`)!
      have hBlkC'_r0 (a p q : Qubit) :
          case4Block W r0 col' (a, 1 - b0) (p, q) = if q = q_hit then V_hit a p else 0 := by
        by_cases hq : q = q_hit
        · subst hq
          rw [hBlkC' r0 a (1 - b0) p q]
          rcases qubit_cases_s3 q with rfl | rfl
          · simp only [↓reduceIte] at hHitEq; simp [V_hit, hHitEq.1, hHitEq.2]
          · simp only [one_ne_zero, ↓reduceIte] at hHitEq; simp [V_hit, hHitEq.1, hHitEq.2]
        · rw [if_neg hq]
          let Srow : Finset (Whole (Bus B)) := Finset.univ.image fun p'' : Qubit => ((p'', q_hit), col')
          have hSat : ∑ j ∈ Srow, W ((a, 1 - b0), r0) j * star (W ((a, 1 - b0), r0) j) = 1 := by
            rw [Finset.sum_image (fun x _ y _ h' => congrArg (fun z => z.1.1) h')]
            have hVaa : ∑ p'' : Qubit, V_hit a p'' * star (V_hit a p'') = 1 := by
              have h' := congrFun (congrFun hVhit_2 a) a
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h'
            have hEnt (p'' : Qubit) : W ((a, 1 - b0), r0) ((p'', q_hit), col') = V_hit a p'' := by
              change case4Block (localCircuit w) r0 col' (a, 1 - b0) (p'', q_hit) = V_hit a p''
              rw [hBlkC' r0 a (1 - b0) p'' q_hit]
              rcases qubit_cases_s3 q_hit with rfl | rfl
              · simp only [↓reduceIte] at hHitEq; simp [V_hit, hHitEq.1, hHitEq.2]
              · simp only [one_ne_zero, ↓reduceIte] at hHitEq; simp [V_hit, hHitEq.1, hHitEq.2]
            simpa [hEnt] using hVaa
          exact unitary_row_zero_outside W hWU.2 ((a, 1 - b0), r0) Srow hSat ((p, q), col') (by
            intro hMem; rcases Finset.mem_image.mp hMem with ⟨p'', _, hEq⟩
            exact hq (congrArg (fun z => z.1.2) hEq).symm)
      -- Now `hAnn(W)` on `E_{col, col'}` at `(a1, b0; a2, 1 - b0)` reduces to ONLY `r = r0`: `U0 * R_{0, q_hit} * V_hitᴴ = 0`!
      have hAnnW := (ctx.hAnn W hW_mem (matUnit col col') (hB1 col col' hColNe.symm)).1
      rw [partialTraceRight_offdiag_s3] at hAnnW
      let R_0q : CMatrix Qubit Qubit := fun p1 p2 => ctx.ω.matrix (p1, 0) (p2, q_hit)
      have hURV : U0 * R_0q * V_hitᴴ = 0 := by
        ext a1 a2
        have h0 := congrFun (congrFun hAnnW (a1, b0)) (a2, 1 - b0)
        simp only [Matrix.sum_apply, Matrix.zero_apply] at h0
        rw [Finset.sum_eq_single r0] at h0
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h0
          rw [Finset.sum_comm, Finset.sum_eq_single q_hit] at h0
          · have hIn (p2 : Qubit) :
                (∑ p1 : Qubit, ∑ q1 : Qubit, case4Block W r0 col (a1, b0) (p1, q1) * ctx.ω.matrix (p1, q1) (p2, q_hit)) =
                ∑ p1 : Qubit, U0 a1 p1 * ctx.ω.matrix (p1, 0) (p2, q_hit) := by
              rw [Finset.sum_comm, Finset.sum_eq_single 0]
              · refine Finset.sum_congr rfl fun p1 _ => by
                  change case4Block (localCircuit w) r0 col (a1, b0) (p1, 0) * _ = _
                  rw [hBlk r0 a1 b0 p1 0]; simp
              · intro q1 _ hq1; exact Finset.sum_eq_zero fun p1 _ => by
                  change case4Block (localCircuit w) r0 col (a1, b0) (p1, q1) * _ = 0
                  rw [hBlk r0 a1 b0 p1 q1, if_neg hq1, if_neg (fun h => hrEq h.1), zero_mul]
              · intro h; exact (h (Finset.mem_univ 0)).elim
            simp only [hIn, hBlkC'_r0 a2 _ q_hit, ↓reduceIte] at h0
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, R_0q] using h0
          · intro q2 _ hq2; exact Finset.sum_eq_zero fun p2 _ => by
              rw [hBlkC'_r0 a2 p2 q2, if_neg hq2, star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ q_hit)).elim
        · intro r _ hr
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hZ : (∑ x : Path, case4Block W r col (a1, b0) x * ctx.ω.matrix x y) = 0 :=
            Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
              change case4Block (localCircuit w) r col (a1, b0) (p, q) * _ = 0
              rw [hBlk r a1 b0 p q]
              rcases qubit_cases_s3 q with rfl | rfl
              · simp [hr]
              · simp [hb1, h1b0.symm]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ r0)).elim
      have hR0q_zero : R_0q = 0 := by
        calc R_0q = (U0ᴴ * U0) * R_0q * (V_hitᴴ * V_hit) := by rw [hU0_1, hVhit_1, Matrix.one_mul, Matrix.mul_one]
          _ = U0ᴴ * (U0 * R_0q * V_hitᴴ) * V_hit := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hURV, Matrix.mul_zero, Matrix.zero_mul]
      rcases qubit_cases_s3 q_hit with rfl | rfl
      · exact R0_ne_zero_s3 ctx.ω hKer hEqB hR0q_zero
      · exact b1_case4_R01_ne_zero ctx.ω.matrix hr3 hEqB hR0q_zero
    -- Now `b0 = b1`: `UniformRayB` directly!
    have hRay : UniformRayB (localCircuit w) col := by
      refine ⟨b0, fun r a p q => ?_⟩
      rw [hBlk r a (1 - b0) p q, ← hbEq]
      have h1b0 : (1 - b0 : Qubit) ≠ b0 := sub_one_ne_self_s3 b0
      rcases qubit_cases_s3 q with rfl | rfl <;> simp [h1b0]
    exact b1_case4_uniformRayB_fullEq ctx.ω.matrix (localCircuit w) col hRay

end Case4Step3Class3

/-! ## Part 6: Unified 3-of-4 Component Closure & Single-Class Reduction of Cell 1 -/

section Case4Step3TopLevel

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_swapPathMatrix_posSemidef_s3 {R : CMatrix Path Path}
    (hPSD : (Classification.partialTranspose (swapPathMatrix R)).PosSemidef) :
    (Classification.partialTranspose R).PosSemidef := by
  have hRel : Classification.partialTranspose (swapPathMatrix R) =
      swapPathMatrix (Classification.partialTranspose R)ᵀ := by
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply]
  rw [hRel] at hPSD
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPSD ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hH := congrFun (congrFun hPSD.1 (b2, a2)) (b1, a1)
    simpa [Matrix.conjTranspose_apply, swapPathMatrix, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Matrix.transpose_apply] using hH
  · let y : Path → ℂ := fun p => star (x p.swap)
    have hQuad := hPSD.2 y
    have hEq : star x ⬝ᵥ (Classification.partialTranspose R).mulVec x =
        star y ⬝ᵥ (swapPathMatrix (Classification.partialTranspose R)ᵀ).mulVec y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, y, star_star, swapPathMatrix,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.transpose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      ring
    rw [hEq]
    exact hQuad

/-- **COMPLETE 3-OF-4 COMPONENT CLOSURE (`¬ (HasAReach ∧ HasBReach)`):**
Unconditionally closes `FullRotatedEquatorB` for ALL words `w` of arbitrary depth and ALL
columns `col` whose `G_A ∪ G_B`-connected component does NOT simultaneously contain both a
`SplitA` bus and a `SplitB` bus (Classes 1, 2, and 3 combined, ZERO unpaid callbacks!). -/
theorem b1_case4_noBothSplit_fullEq
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hL0_nb : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (col : Bus B) (hNotBoth : ¬ (HasAReach ctx col ∧ HasBReach ctx col)) :
    FullRotatedEquatorB (localCircuit w * (ctx.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ) := by
  by_cases hBR : HasBReach ctx col
  · have hNA : ¬ HasAReach ctx col := fun hAR => hNotBoth ⟨hAR, hBR⟩
    exact b1_case4_noAReach_fullEq ctx hB1 hr3 hKer hEqB hGenA hGenB w hw col hNA hBR
  · exact b1_case4_noBReach_fullEq ctx hB1 hr3 hKer hEqA hEqB hL0_nb hGenA hGenB w hw col hBR

/-- **EXACT REDUCTION OF `B1_CASE4_C1_NONBALANCED_V2` (`hC1` OF `b1_case4_balanced_2cell_partition`)
TO CLASS 4 (`HasAReach ∧ HasBReach`) ONLY:**
Discharges Classes 1, 2, and 3 unconditionally (for BOTH `ω(0,0;0,1) ≠ 0` and `ω(0,0;1,0) ≠ 0`
via `ctx'.swap`), leaving ONLY the single mixed-split component callback `hClass4`. -/
theorem b1_case4_c1_of_class4
    (hClass4 : ∀ (ctx0 : QuantumContext B), IsDiagonalB1 ctx0 →
      Module.finrank ℂ (sliceSubspaceA ctx0.ω.matrix) = 3 →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx0.ω.matrix)) ≤ 1 →
      EquatorA ctx0.ω.matrix → EquatorB ctx0.ω.matrix →
      ctx0.ω.matrix (0, 0) (0, 1) ≠ 0 →
      (∀ g, localLiftA g ∈ ctx0.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx0.G → IsR3EquatorGate h) →
      ∀ (w : List (LocalLetter B)), (∀ l ∈ w, l.toMatrix ∈ ctx0.G) →
      ∀ col : Bus B, HasAReach ctx0 col → HasBReach ctx0 col →
      FullRotatedEquatorB (localCircuit w * (ctx0.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ))
    (ctx' : QuantumContext B) (hB1 : IsDiagonalB1 ctx')
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx'.ω.matrix) (hEqB : EquatorB ctx'.ω.matrix)
    (hGenA : ∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g)
    (hGenB : ∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h)
    (word' : List (LocalLetter B)) (hWord : ∀ l ∈ word', l.toMatrix ∈ ctx'.G)
    (hT : ctx'.T = localCircuit word')
    (hNB : Case4Cell_NonBalanced_V2 ctx')
    (col : Bus B) :
    (Classification.partialTranspose (partialTraceRight
      (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef := by
  have hAll (ctx0 : QuantumContext B) (hB10 : IsDiagonalB1 ctx0)
      (hr30 : Module.finrank ℂ (sliceSubspaceA ctx0.ω.matrix) = 3)
      (hKer0 : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx0.ω.matrix)) ≤ 1)
      (hEqA0 : EquatorA ctx0.ω.matrix) (hEqB0 : EquatorB ctx0.ω.matrix)
      (hL00 : ctx0.ω.matrix (0, 0) (0, 1) ≠ 0)
      (hGenA0 : ∀ g, localLiftA g ∈ ctx0.G → IsR3EquatorGate g)
      (hGenB0 : ∀ h, localLiftB h ∈ ctx0.G → IsR3EquatorGate h)
      (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx0.G) :
      FullRotatedEquatorB (localCircuit w * (ctx0.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ) := by
    by_cases hBoth : HasAReach ctx0 col ∧ HasBReach ctx0 col
    · exact hClass4 ctx0 hB10 hr30 hKer0 hEqA0 hEqB0 hL00 hGenA0 hGenB0 w hw col hBoth.1 hBoth.2
    · exact b1_case4_noBothSplit_fullEq ctx0 hB10 hr30 hKer0 hEqA0 hEqB0 hL00 hGenA0 hGenB0 w hw col hBoth
  rw [hT]
  have hOr : ctx'.ω.matrix (0, 0) (0, 1) ≠ 0 ∨ ctx'.ω.matrix (0, 0) (1, 0) ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    exact hNB ⟨hEqA, hEqB, hBoth.1, hBoth.2⟩
  rcases hOr with hL0_nb | hR0_nb
  · exact b1_case4_ppt_of_fullRotEq ctx'.ω (localCircuit word') col
      (Or.inr (hAll ctx' hB1 hr3 hKer hEqA hEqB hL0_nb hGenA hGenB word' hWord))
  · let wSw : List (LocalLetter B) := word'.map swapLetter_s3
    have hWordSw : ∀ l ∈ wSw, l.toMatrix ∈ ctx'.swap.G := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
      cases l0 with
      | siteA g => exact swap_localLiftA_mem_s3 ctx' g (hWord (.siteA g) hl0)
      | siteB h => exact swap_localLiftB_mem_s3 ctx' h (hWord (.siteB h) hl0)
    have hGenA_sw : ∀ x : SiteGate B, localLiftA x ∈ ctx'.swap.G → IsR3EquatorGate x := fun x hx =>
      hGenB x ((swap_localLiftA_iff_s3 ctx' x).mp hx)
    have hGenB_sw : ∀ x : SiteGate B, localLiftB x ∈ ctx'.swap.G → IsR3EquatorGate x := fun x hx =>
      hGenA x ((swap_localLiftB_iff_s3 ctx' x).mp hx)
    have hr3_sw : Module.finrank ℂ (sliceSubspaceA ctx'.swap.ω.matrix) = 3 := by
      simpa [QuantumContext.swap] using (sliceSubspaceA_swap_finrank_s3 ctx'.ω.matrix).trans hr3
    have hFE_sw := hAll ctx'.swap (isDiagonalB1_swap ctx' hB1) hr3_sw
      (finrank_ker_swap_le_s3 ctx'.ω.matrix hKer) (fun b1 b2 => hEqB b1 b2) (fun a1 a2 => hEqA a1 a2)
      hR0_nb hGenA_sw hGenB_sw wSw hWordSw
    have hPSD_sw := b1_case4_ppt_of_fullRotEq ctx'.swap.ω (localCircuit wSw) col (Or.inr hFE_sw)
    have hPT_eq : partialTraceRight (localCircuit wSw * (ctx'.swap.ω.matrix ⊗ₖ matUnit col col) *
        (localCircuit wSw)ᴴ) =
        swapPathMatrix (partialTraceRight (localCircuit word' * (ctx'.ω.matrix ⊗ₖ matUnit col col) *
          (localCircuit word')ᴴ)) := by
      have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
        (Matrix.submatrix_mul_equiv U V _ _ _).symm
      have hSwAdj (U : Circuit B) : swapWholeMatrix Uᴴ = (swapWholeMatrix U)ᴴ :=
        (Matrix.conjTranspose_submatrix U _ _).symm
      have hKron : ctx'.swap.ω.matrix ⊗ₖ matUnit col col =
          swapWholeMatrix (ctx'.ω.matrix ⊗ₖ matUnit col col) := by
        ext ⟨⟨b1, a1⟩, r1⟩ ⟨⟨b2, a2⟩, r2⟩
        simp [QuantumContext.swap, Density.reindex, swapWholeMatrix, swapWholeEquiv,
          Matrix.kroneckerMap_apply]
      rw [localCircuit_map_swapLetter_s3 word', hKron, ← hSwAdj, ← hSwMul, ← hSwMul]
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
    rw [hPT_eq] at hPSD_sw
    exact pt_swapPathMatrix_posSemidef_s3 hPSD_sw

end Case4Step3TopLevel

end SixBirdsQGGR.Verdict
