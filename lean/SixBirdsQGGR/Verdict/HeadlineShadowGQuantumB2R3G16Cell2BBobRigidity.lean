import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell2BStruct

/-!
# Active-Local Bob Rigidity & Matching-Step Structural Laws on `G16_C2B_EQ_I2`

Strictly additive child module importing frozen `HeadlineShadowGQuantumB2R3G16Cell2BStruct`
(Module #244) with ZERO edits to any frozen upstream Lean file and ZERO extra axioms.

Establishes six unconditional structural theorems across 100% of cell `G16_C2B_EQ_I2`
(`G16Cell3_EqB_I2 ctx := G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix = (1/2) • 1`):

1. **`SixBirdsQGGR.Verdict.g16_eqI2_matching_not_in_L`**:
   For any swapped-true unitary transport `K` mapping `compSet c` onto a weight-`w` matching
   `S = E₁ ∪ E₂`, the matching-difference operator `(2 : ℂ) • R₀ - mediatorSupportProj (compSet c)`
   NEVER lies in `InStrictB2L H` (`Matrix.diagonal d + lam • H`).
2. **`SixBirdsQGGR.Verdict.g16_eqI2_bob_rel_unitary_2x2_law`**:
   Pure `2×2` unitary rigidity law: if `U₁, U₂ : QMat` are unitary, `R := U₁ᴴ * U₂`, and BOTH
   `X * R - Rᴴ * X` and `X * (U₁ * R * U₁ᴴ) - (U₁ * R * U₁ᴴ)ᴴ * X` are diagonal for all `X : QMat`,
   then EITHER `U₂ = U₁ ∨ U₂ = -U₁` (Branch 1: globally uniform on `E₁ ∪ E₂` up to sign) OR
   `∃ α, α * star α = 1 ∧ α ≠ star α ∧ R = α • |0⟩⟨0| + star α • |1⟩⟨1|` AND `U₁` permutes
   `{|0⟩⟨0|, |1⟩⟨1|}` (Branch 2: diagonal/anti-diagonal in the literal `pauliZ` eigenbasis!).
3. **`SixBirdsQGGR.Verdict.g16_eqI2_bob_matching_rigidity`**:
   Wires Theorems 1 and 2 into `ctx.hAnn` on `W₃ ∈ ctx.G` (forward and adjoint) across 100% of
   `G16Cell3_EqB_I2`: every active-local Bob action on a reached matching `E₁ ∪ E₂` satisfies the
   exact Branch 1 / Branch 2 dichotomy of Theorem 2.
4. **`SixBirdsQGGR.Verdict.g16_eqI2_same_matching_to_large`**:
   For any G16 Alice gate `a` acting on `S = g(compSet c)`, `a * Qproj S * aᴴ = Qproj (compSet e)`
   for a large component `e` (`3 ≤ (compSet e).card`), via `r3_g16_mul_g16_classD` and
   `r3_g16_classD_maps_large_to_large`.
5. **`SixBirdsQGGR.Verdict.g16_eqI2_swappedFalse_not_matching`**:
   On 100% of `G16Cell3_EqB_I2`, NO single-branch (`K₁ = K₂`) `swapped = false` transport
   `W ∈ ctx.G` can map `compSet c` onto a weight-`w` matching `E₁ ∪ E₂`.
6. **`SixBirdsQGGR.Verdict.g16_eqI2_swappedTrue_DK_zero`**:
   Unconditional `swapped = true` Theorem B (`∀ u ∈ U, F'.DK e3Vec u = 0`) across 100% of
   `G16Cell3_EqB_I2` for BOTH Branch 1 (`K₁ = K₂`) and Branch 2 (`K₁ ≠ K₂` in `{|0⟩⟨0|, |1⟩⟨1|}`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell2BRigidityDev

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision hiding embedB
open HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16Master HeadlineShadowGQuantumB2R3G16Complete
open HeadlineShadowGQuantumB2R3G16ShadowSum HeadlineShadowGQuantumB2R3G16AllLargeClose
open HeadlineShadowGQuantumB2R3G16CompleteClose HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MixedEqB HeadlineShadowGQuantumB2R3G16LeafClose
open HeadlineShadowGQuantumB2R3G16OrbitClose HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open HeadlineShadowGQuantumB2R3G16MatchingResidual HeadlineShadowGQuantumB2R3G16MatchingClose
open HeadlineShadowGQuantumB2R3G16FourSupportClose HeadlineShadowGQuantumB2R3G16W3OrbitClose
open HeadlineShadowGQuantumB2R3G16UncondClose HeadlineShadowGQuantumB2R3G16FinitePartition
open HeadlineShadowGQuantumB2R3G16TiltedStruct HeadlineShadowGQuantumB2R3G16ThreeCellPartition
open HeadlineShadowGQuantumB2R3G16Cell1Close G16Cell1Dev G16Cell2ADev G16Cell2BDev

open private weightedBusEffect from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private e3Vec herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private EdgePair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
open private diag_comm_H_const_on_compSet inL_comm_H_eq_linear Hnorm_diag_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ### Part 1: Matching-Difference Non-Membership (`2 • R₀ - P_c ∉ InStrictB2L H`) -/

omit [Nonempty B] in
private lemma supportProj_mul_supportProj_disj (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂) :
    mediatorSupportProj E₁ * mediatorSupportProj E₂ = 0 := by
  ext i j
  simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i ∈ E₁
    · have h2 : i ∉ E₂ := Finset.disjoint_left.mp hDisj h1
      simp [h1, h2]
    · simp [h1]
  · simp [hij]

omit [Fintype B] [Nonempty B] in
private lemma supportProj_union_disj (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂) :
    mediatorSupportProj (E₁ ∪ E₂) = mediatorSupportProj E₁ + mediatorSupportProj E₂ := by
  ext i j
  simp only [mediatorSupportProj, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i ∈ E₁
    · have h2 : i ∉ E₂ := Finset.disjoint_left.mp hDisj h1
      simp [h1, h2]
    · by_cases h2 : i ∈ E₂ <;> simp [h1, h2]
  · simp [hij]

omit [Nonempty B] in
private lemma supportProj_sub_mul_Hnorm_comm (H : CMatrix M M) (hH : H.IsHermitian) (κ₀ : ℝ)
    (E₁ E₂ : Finset M)
    (hE1_closed : ∀ u ∈ E₁, ∀ v ∈ E₁ ∪ E₂, H u v ≠ 0 → v ∈ E₁) :
    mediatorSupportProj E₁ * Hnorm H κ₀ (E₁ ∪ E₂) = Hnorm H κ₀ (E₁ ∪ E₂) * mediatorSupportProj E₁ := by
  ext i j
  simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Hnorm]
  by_cases hi : i ∈ E₁ <;> by_cases hj : j ∈ E₁
  · simp [hi, hj]
  · simp only [hi, hj, if_true, if_false, one_mul, mul_zero]
    by_cases hjU : j ∈ E₁ ∪ E₂
    · simp only [Finset.mem_union_left E₂ hi, hjU, and_self, if_true]
      by_contra hnz
      have hHnz : H i j ≠ 0 := fun h => hnz (by rw [h, mul_zero])
      exact hj (hE1_closed i hi j hjU hHnz)
    · simp [hjU]
  · simp only [hi, hj, if_true, if_false, zero_mul, mul_one]
    by_cases hiU : i ∈ E₁ ∪ E₂
    · simp only [hiU, Finset.mem_union_left E₂ hj, and_self, if_true]
      symm
      by_contra hnz
      have hHnz : H i j ≠ 0 := fun h => hnz (by rw [h, mul_zero])
      exact hi (hE1_closed j hj i hiU (herm_entry_ne_zero H hH i j hHnz))
    · simp [hiU]
  · simp [hi, hj]

omit [Nonempty B] in
private lemma q1_block_diag_of_comm_Z (H : CMatrix M M) (hH : H.IsHermitian)
    (c : GraphComp H hH) (κ₀ : ℝ)
    (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂)
    (hE1_closed : ∀ u ∈ E₁, ∀ v ∈ E₁ ∪ E₂, H u v ≠ 0 → v ∈ E₁)
    (K : Gate) (hKL : Kᴴ * K = 1) (hKR : K * Kᴴ = 1)
    (s₁ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hMove : K * Qproj (compSet H hH c) * Kᴴ = Qproj (E₁ ∪ E₂))
    (hZ_to_H : K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * Kᴴ =
      s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂)))
    (hR01_sum :
      (fun i j => (Kᴴ * Qproj E₁ * K) (0, i) (0, j)) +
      (fun i j => (Kᴴ * Qproj E₁ * K) (1, i) (1, j)) = mediatorSupportProj (compSet H hH c)) :
    let Pc := mediatorSupportProj (compSet H hH c)
    let Q₁ := Kᴴ * Qproj E₁ * K
    let R₀ : CMatrix M M := fun i j => Q₁ (0, i) (0, j)
    let R₁ : CMatrix M M := fun i j => Q₁ (1, i) (1, j)
    (∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → R₀ i j = 0 ∧ R₁ i j = 0) ∧
    (∀ i j, Q₁ (0, i) (1, j) = 0 ∧ Q₁ (1, i) (0, j) = 0) ∧
    Kᴴ * ((1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂)) * K =
      pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc) ∧
    K * (pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc)) * Kᴴ =
      (1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂) := by
  intro Pc Q₁ R₀ R₁
  set S := E₁ ∪ E₂
  have hMove_inv : Kᴴ * Qproj S * K = Qproj (compSet H hH c) := by
    calc Kᴴ * Qproj S * K = Kᴴ * (K * Qproj (compSet H hH c) * Kᴴ) * K := by rw [hMove]
      _ = (Kᴴ * K) * Qproj (compSet H hH c) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
      _ = Qproj (compSet H hH c) := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
  have hPE1_PS : mediatorSupportProj E₁ * mediatorSupportProj S = mediatorSupportProj E₁ := by
    rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.mul_add, mediatorSupportProj_mul_self,
      supportProj_mul_supportProj_disj E₁ E₂ hDisj, add_zero]
  have hPS_PE1 : mediatorSupportProj S * mediatorSupportProj E₁ = mediatorSupportProj E₁ := by
    rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.add_mul, mediatorSupportProj_mul_self,
      supportProj_mul_supportProj_disj E₂ E₁ hDisj.symm, add_zero]
  have hQ1_sand : Qproj (compSet H hH c) * Q₁ * Qproj (compSet H hH c) = Q₁ := by
    calc Qproj (compSet H hH c) * Q₁ * Qproj (compSet H hH c)
        = (Kᴴ * Qproj S * K) * (Kᴴ * Qproj E₁ * K) * (Kᴴ * Qproj S * K) := by rw [← hMove_inv]
      _ = Kᴴ * (Qproj S * (K * Kᴴ) * Qproj E₁ * (K * Kᴴ) * Qproj S) * K := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * (Qproj S * Qproj E₁ * Qproj S) * K := by rw [hKR, Matrix.mul_one, Matrix.mul_one]
      _ = Q₁ := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
              hPS_PE1, hPE1_PS]
  have hSupp : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → R₀ i j = 0 ∧ R₁ i j = 0 := by
    intro i j hij
    have hAt (r : Qubit) : Q₁ (r, i) (r, j) = 0 := by
      rw [← hQ1_sand]
      rcases hij with hi | hj
      · rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
        · simp
    exact ⟨hAt 0, hAt 1⟩
  have hQ1_comm_Z : Q₁ * (pauliZ ⊗ₖ Pc) = (pauliZ ⊗ₖ Pc) * Q₁ := by
    have hZ_pull : Kᴴ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * K = s₁ • (pauliZ ⊗ₖ Pc) := by
      have hs1_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have h1 := congrArg (fun X => s₁ • (Kᴴ * X * K)) hZ_to_H
      dsimp only at h1
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs1_sq, one_smul] at h1
      have hL : Kᴴ * (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * K = pauliZ ⊗ₖ Pc := by
        calc Kᴴ * (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * K
            = (Kᴴ * K) * (pauliZ ⊗ₖ Pc) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
          _ = pauliZ ⊗ₖ Pc := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
      rw [hL] at h1
      exact h1.symm
    have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hCommS : Qproj E₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) = ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * Qproj E₁ := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        supportProj_sub_mul_Hnorm_comm H hH κ₀ E₁ E₂ hE1_closed]
    have hSm : s₁ • (Q₁ * (pauliZ ⊗ₖ Pc)) = s₁ • ((pauliZ ⊗ₖ Pc) * Q₁) := by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hZ_pull]
      calc Q₁ * (Kᴴ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * K)
          = Kᴴ * (Qproj E₁ * (K * Kᴴ) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S)) * K := by simp only [Q₁, Matrix.mul_assoc]
        _ = Kᴴ * (Qproj E₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S)) * K := by rw [hKR, Matrix.mul_one]
        _ = Kᴴ * (((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * Qproj E₁) * K := by rw [hCommS]
        _ = Kᴴ * (((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * (K * Kᴴ) * Qproj E₁) * K := by rw [hKR, Matrix.mul_one]
        _ = (Kᴴ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * K) * Q₁ := by simp only [Q₁, Matrix.mul_assoc]
    exact smul_right_injective _ hs1_ne hSm
  have hOff : ∀ i j, Q₁ (0, i) (1, j) = 0 ∧ Q₁ (1, i) (0, j) = 0 := by
    intro i j
    have hAt (r s : Qubit) (hrs : r ≠ s) : Q₁ (r, i) (s, j) = 0 := by
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · have hC := congrFun (congrFun hQ1_comm_Z (r, i)) (s, j)
          have hL : (Q₁ * (pauliZ ⊗ₖ Pc)) (r, i) (s, j) = pauliZ s s * Q₁ (r, i) (s, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
            · rw [Finset.sum_eq_single j]
              · simp [Pc, mediatorSupportProj, hj, Matrix.kroneckerMap_apply]; ring
              · intro k _ hkj; simp [Pc, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
              · simp
            · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
                rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                  simp [Matrix.kroneckerMap_apply, pauliZ] at hqs ⊢)
            · simp
          have hR : ((pauliZ ⊗ₖ Pc) * Q₁) (r, i) (s, j) = pauliZ r r * Q₁ (r, i) (s, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp [Pc, mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
              · intro k _ hki; simp [Pc, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
                rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
                  simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
            · simp
          rw [hL, hR] at hC
          rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
          · exact absurd rfl hrs
          · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              neg_one_mul, one_mul] at hC
            have : (2 : ℂ) * Q₁ (0, i) (1, j) = 0 := by linear_combination -hC
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              neg_one_mul, one_mul] at hC
            have : (2 : ℂ) * Q₁ (1, i) (0, j) = 0 := by linear_combination hC
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          · exact absurd rfl hrs
        · rw [← hQ1_sand, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single j]
            · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
            · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
            · simp
          · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
          · simp
      · rw [← hQ1_sand, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
    exact ⟨hAt 0 1 (by decide), hAt 1 0 (by decide)⟩
  have hDiffPull : Kᴴ * ((1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂)) * K =
      pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc) := by
    have hE12 : mediatorSupportProj E₁ - mediatorSupportProj E₂ =
        (2 : ℂ) • mediatorSupportProj E₁ - mediatorSupportProj S := by
      rw [supportProj_union_disj E₁ E₂ hDisj]; ext i j; simp; ring
    rw [hE12]
    have hKron : (1 : QMat) ⊗ₖ ((2 : ℂ) • mediatorSupportProj E₁ - mediatorSupportProj S) =
        (2 : ℂ) • Qproj E₁ - Qproj S := by
      ext ⟨r, i⟩ ⟨s, j⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hKron, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hMove_inv]
    ext ⟨r, i⟩ ⟨s, j⟩
    have hSum := congrFun (congrFun hR01_sum i) j
    change R₀ i j + R₁ i j = Pc i j at hSum
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_zero]; rfl
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (show (0 : Qubit) ≠ 1 by decide), zero_mul, sub_zero,
        pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (2 : ℂ) * Q₁ (0, i) (1, j) = 0
      rw [(hOff i j).1, mul_zero]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (show (1 : Qubit) ≠ 0 by decide), zero_mul, sub_zero,
        pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (2 : ℂ) * Q₁ (1, i) (0, j) = 0
      rw [(hOff i j).2, mul_zero]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_one]
      change (2 : ℂ) * R₁ i j - Pc i j = (-1 : ℂ) * ((2 : ℂ) * R₀ i j - Pc i j)
      linear_combination 2 * hSum
  have hDiffPush : K * (pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc)) * Kᴴ =
      (1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂) := by
    rw [← hDiffPull]
    calc K * (Kᴴ * ((1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂)) * K) * Kᴴ
        = (K * Kᴴ) * ((1 : QMat) ⊗ₖ (mediatorSupportProj E₁ - mediatorSupportProj E₂)) * (K * Kᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hKR, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hSupp, hOff, hDiffPull, hDiffPush⟩

omit [Nonempty B] in
/-- **Theorem 1 (`g16_eqI2_matching_not_in_L`):**
For any swapped-true unitary transport `K` mapping `compSet c` onto a weight-`w` matching
`E₁ ∪ E₂`, the matching-difference operator `(2 : ℂ) • R₀ - mediatorSupportProj (compSet c)`
NEVER lies in `InStrictB2L H` (`Matrix.diagonal d + lam • H`). -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_matching_not_in_L
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (hc4 : (compSet H hH c).card = 4)
    (κ₀ : ℝ) (hκ₀_ne : κ₀ ≠ 0)
    (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂) (hE1_2 : E₁.card = 2) (hE2_2 : E₂.card = 2)
    (hE1_closed : ∀ u ∈ E₁, ∀ v ∈ E₁ ∪ E₂, H u v ≠ 0 → v ∈ E₁)
    (hHnorm_c_sq : Hnorm H κ₀ (compSet H hH c) * Hnorm H κ₀ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (K : Gate) (hKL : Kᴴ * K = 1) (hKR : K * Kᴴ = 1)
    (s₁ s₂ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hMove : K * Qproj (compSet H hH c) * Kᴴ = Qproj (E₁ ∪ E₂))
    (hZ_to_H : K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * Kᴴ =
      s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂)))
    (hH_to_Z : K * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * Kᴴ =
      s₂ • (pauliZ ⊗ₖ mediatorSupportProj (E₁ ∪ E₂)))
    (hPopFwd : ∀ m ∈ E₁, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (0, i) (0, j) +
        (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hPopAdj : ∀ m ∈ compSet H hH c, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, j) +
        (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hE1_edge : ∃ u₁ v₁, u₁ ∈ E₁ ∧ v₁ ∈ E₁ ∧ H u₁ v₁ ≠ 0)
    (hE2_edge : ∃ u₂ v₂, u₂ ∈ E₂ ∧ v₂ ∈ E₂ ∧ H u₂ v₂ ≠ 0)
    (hSameWt : ∀ u₁ v₁ u₂ v₂, u₁ ∈ E₁ → v₁ ∈ E₁ → u₂ ∈ E₂ → v₂ ∈ E₂ →
      H u₁ v₁ ≠ 0 → H u₂ v₂ ≠ 0 → H u₁ v₁ * H v₁ u₁ = H u₂ v₂ * H v₂ u₂) :
    let Pc := mediatorSupportProj (compSet H hH c)
    let R₀ : CMatrix M M := fun i j => (Kᴴ * Qproj E₁ * K) (0, i) (0, j)
    ¬ ∃ (d : M → ℂ) (lam : ℂ),
      ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
        ((2 : ℂ) • R₀ - Pc) i j = (Matrix.diagonal d + lam • H) i j := by
  intro Pc R₀ ⟨d, lam, hInL⟩
  obtain ⟨hR01_sum, _, _, hDiagZero⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_matching_proj_structure H hH hDiag c hc4 κ₀ hκ₀_ne
      E₁ E₂ hDisj hE1_2 hE2_2 hE1_closed hHnorm_c_sq K hKL hKR s₁ s₂ hs₁
      hMove hZ_to_H hH_to_Z hPopFwd hPopAdj hE1_edge hE2_edge hSameWt
  obtain ⟨hSupp, _, _, hDiffPush⟩ :=
    q1_block_diag_of_comm_Z H hH c κ₀ E₁ E₂ hDisj hE1_closed K hKL hKR s₁ hs₁ hMove hZ_to_H hR01_sum
  have hκ₀C : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₀_ne
  -- Show `(2 : ℂ) • R₀ - Pc = (lam / κ₀) • Hnorm H κ₀ (compSet c)` identically!
  have hEqH : (2 : ℂ) • R₀ - Pc = (lam / (κ₀ : ℂ)) • Hnorm H κ₀ (compSet H hH c) := by
    ext i j
    by_cases hi : i ∈ compSet H hH c
    · by_cases hj : j ∈ compSet H hH c
      · by_cases hij : i = j
        · subst hij
          rw [hDiagZero i hi, Matrix.smul_apply, smul_eq_mul, Hnorm_diag_zero H hDiag κ₀ (compSet H hH c) i, mul_zero]
        · rw [hInL i hi j hj]
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
            smul_eq_mul, Hnorm, hi, hj, and_self, if_true]
          field_simp [hκ₀C]
      · have h0 : R₀ i j = 0 := (hSupp i j (Or.inr hj)).1
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [h0, Pc, mediatorSupportProj, Hnorm, hj, hne]
    · have h0 : R₀ i j = 0 := (hSupp i j (Or.inl hi)).1
      by_cases hij : i = j
      · subst hij; simp [h0, Pc, mediatorSupportProj, Hnorm, hi]
      · simp [h0, Pc, mediatorSupportProj, Hnorm, hi, hij]
  -- Push `pauliZ ⊗ₖ ((2 • R₀ - Pc))` forward by `K · Kᴴ` in TWO ways:
  -- Way 1: `(1 : QMat) ⊗ₖ (PE₁ - PE₂)` (`hDiffPush`).
  -- Way 2: `(lam / κ₀ * s₁ * s₂) • (pauliZ ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂))`!
  have hProd : pauliZ ⊗ₖ Hnorm H κ₀ (compSet H hH c) =
      (pauliZ ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hi : i ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, Hnorm, hi]
    · intro k _ hki; simp [Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
    · simp
  have hWay2 : K * (pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc)) * Kᴴ =
      ((lam / (κ₀ : ℂ)) * s₁ * s₂) • (pauliZ ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂)) := by
    have hSmK : pauliZ ⊗ₖ ((lam / (κ₀ : ℂ)) • Hnorm H κ₀ (compSet H hH c)) =
        (lam / (κ₀ : ℂ)) • (pauliZ ⊗ₖ Hnorm H κ₀ (compSet H hH c)) := by
      ext ⟨r, i⟩ ⟨s, j⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hEqH, hSmK, Matrix.mul_smul, Matrix.smul_mul, hProd]
    have hSplitK : K * ((pauliZ ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c))) * Kᴴ =
        (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * (K * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * Kᴴ) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K, hKL, Matrix.one_mul]
    rw [hSplitK, hZ_to_H, hH_to_Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hHS_PS : Hnorm H κ₀ (E₁ ∪ E₂) * mediatorSupportProj (E₁ ∪ E₂) = Hnorm H κ₀ (E₁ ∪ E₂) := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · by_cases hj : j ∈ E₁ ∪ E₂
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, hj, if_true, mul_one]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, hj, if_false, mul_zero, Hnorm, and_false]
      · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
      · simp
    rw [hHS_PS, mul_assoc]
  rw [hWay2] at hDiffPush
  obtain ⟨u₁, _, hu₁, _, _⟩ := hE1_edge
  have hu₁_not2 : u₁ ∉ E₂ := Finset.disjoint_left.mp hDisj hu₁
  have hAt := congrFun (congrFun hDiffPush (0, u₁)) (0, u₁)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    one_mul, Matrix.sub_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, hu₁, hu₁_not2,
    if_true, if_false, sub_zero, Hnorm_diag_zero H hDiag κ₀ (E₁ ∪ E₂) u₁, mul_zero] at hAt
  exact zero_ne_one hAt

/-! ### Part 2: Pure `2×2` Relative Unitary Rigidity Law -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qmat_diag_of_twisted_comm (A : QMat) (hAL : Aᴴ * A = 1)
    (hTw : ∀ X : QMat, (X * A - Aᴴ * X) 0 1 = 0 ∧ (X * A - Aᴴ * X) 1 0 = 0) :
    A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = star (A 0 0) ∧ A 0 0 * star (A 0 0) = 1 := by
  have h1 := hTw 1
  have hZ := hTw pauliZ
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.conjTranspose_apply] at h1
  have hZ01 : A 0 1 + star (A 1 0) = 0 := by
    have h := hZ.1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_apply, one_mul,
      zero_mul, mul_zero, add_zero, zero_add] at h
    linear_combination h
  have hM01 : A 0 1 = 0 := by
    have : (2 : ℂ) * A 0 1 = 0 := by linear_combination h1.1 + hZ01
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hM10 : A 1 0 = 0 := by
    have : star (A 1 0) = 0 := by linear_combination -h1.1 + hM01
    exact star_eq_zero.mp this
  have hE := (hTw (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ))).1
  have hM11 : A 1 1 = star (A 0 0) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.conjTranspose_apply, true_and, and_true,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
      if_true, if_false, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at hE
    linear_combination hE
  have hU00 := congrFun (congrFun hAL 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    hM10, star_zero, mul_zero, add_zero] at hU00
  exact ⟨hM01, hM10, hM11, by rw [mul_comm]; exact hU00⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Theorem 2 (`g16_eqI2_bob_rel_unitary_2x2_law`):**
Pure `2×2` unitary rigidity law driving active-local Bob gates on matchings in `G16_C2B_EQ_I2`. -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_bob_rel_unitary_2x2_law
    (U₁ U₂ : QMat) (hU1L : U₁ᴴ * U₁ = 1) (hU1R : U₁ * U₁ᴴ = 1)
    (hU2L : U₂ᴴ * U₂ = 1) (hU2R : U₂ * U₂ᴴ = 1)
    (hFwd : ∀ X : QMat,
      (X * (U₁ᴴ * U₂) - (U₁ᴴ * U₂)ᴴ * X) 0 1 = 0 ∧
      (X * (U₁ᴴ * U₂) - (U₁ᴴ * U₂)ᴴ * X) 1 0 = 0)
    (hAdj : ∀ X : QMat,
      (X * (U₁ * U₂ᴴ) - (U₁ * U₂ᴴ)ᴴ * X) 0 1 = 0 ∧
      (X * (U₁ * U₂ᴴ) - (U₁ * U₂ᴴ)ᴴ * X) 1 0 = 0) :
    (U₂ = U₁ ∨ U₂ = -U₁) ∨
    (∃ α : ℂ, α * star α = 1 ∧ α ≠ star α ∧
      U₁ᴴ * U₂ = α • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) +
        star α • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ∧
      ((U₁ 0 1 = 0 ∧ U₁ 1 0 = 0) ∨ (U₁ 0 0 = 0 ∧ U₁ 1 1 = 0))) := by
  let R : QMat := U₁ᴴ * U₂
  have hRL : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₁ U₁ᴴ, hU1R, Matrix.one_mul, hU2L]
  obtain ⟨hR01, hR10, hR11, hR00⟩ := qmat_diag_of_twisted_comm R hRL hFwd
  set α : ℂ := R 0 0
  have hR_eq : R = α • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) +
      star α • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [α, hR01, hR10, hR11]
  by_cases hReal : α = star α
  · left
    have hαSq : α * α = 1 := by rw [← hReal] at hR00; exact hR00
    have hαSign : α = 1 ∨ α = -1 := by
      have : (α - 1) * (α + 1) = 0 := by linear_combination hαSq
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hU2_eq : U₂ = U₁ * R := by
      simp only [R, ← Matrix.mul_assoc, hU1R, Matrix.one_mul]
    rcases hαSign with h1 | hm1
    · left
      have hR1 : R = 1 := by
        rw [hR_eq, ← hReal, h1]
        ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp
      rw [hU2_eq, hR1, Matrix.mul_one]
    · right
      have hRm1 : R = -1 := by
        rw [hR_eq, ← hReal, hm1]
        ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp
      rw [hU2_eq, hRm1, Matrix.mul_neg, Matrix.mul_one]
  · right
    refine ⟨α, hR00, hReal, hR_eq, ?_⟩
    -- Apply `qmat_diag_of_twisted_comm` to `S := U₁ * U₂ᴴ = U₁ * Rᴴ * U₁ᴴ`!
    let S : QMat := U₁ * U₂ᴴ
    have hSL : Sᴴ * S = 1 := by
      simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U₁ᴴ U₁, hU1L, Matrix.one_mul, hU2R]
    obtain ⟨hS01, _, _, _⟩ := qmat_diag_of_twisted_comm S hSL hAdj
    have hS_conj : S = U₁ * Rᴴ * U₁ᴴ := by
      calc S = U₁ * U₂ᴴ := rfl
        _ = U₁ * (U₂ᴴ * (U₁ * U₁ᴴ)) := by rw [hU1R, Matrix.mul_one]
        _ = U₁ * (U₁ᴴ * U₂)ᴴ * U₁ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hS01_exp : star α * U₁ 0 0 * star (U₁ 1 0) + α * U₁ 0 1 * star (U₁ 1 1) = 0 := by
      rw [hS_conj] at hS01
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        hR01, hR10, hR11, star_zero, star_star, mul_zero, add_zero, zero_add] at hS01
      linear_combination hS01
    have hOrth01 : U₁ 0 0 * star (U₁ 1 0) + U₁ 0 1 * star (U₁ 1 1) = 0 := by
      have h := congrFun (congrFun hU1R 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply_ne (show (0 : Qubit) ≠ 1 by decide)] at h
      exact h
    have hProd0 : (star α - α) * (U₁ 0 0 * star (U₁ 1 0)) = 0 := by
      linear_combination hS01_exp - α * hOrth01
    have hDiffNe : star α - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hReal)
    have hZero00_10 : U₁ 0 0 * star (U₁ 1 0) = 0 := (mul_eq_zero.mp hProd0).resolve_left hDiffNe
    have hRow0 : U₁ 0 0 * star (U₁ 0 0) + U₁ 0 1 * star (U₁ 0 1) = 1 := by
      have h := congrFun (congrFun hU1R 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
    have hRow1 : U₁ 1 0 * star (U₁ 1 0) + U₁ 1 1 * star (U₁ 1 1) = 1 := by
      have h := congrFun (congrFun hU1R 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
    rcases mul_eq_zero.mp hZero00_10 with h00 | h10s
    · right
      have h01_ne : U₁ 0 1 ≠ 0 := by
        intro h01; rw [h00, h01] at hRow0; norm_num at hRow0
      have h11s : star (U₁ 1 1) = 0 := by
        rw [h00, zero_mul, zero_add] at hOrth01
        exact (mul_eq_zero.mp hOrth01).resolve_left h01_ne
      exact ⟨h00, star_eq_zero.mp h11s⟩
    · left
      have h10 : U₁ 1 0 = 0 := star_eq_zero.mp h10s
      have h11_ne : U₁ 1 1 ≠ 0 := by
        intro h11; rw [h10, h11] at hRow1; norm_num at hRow1
      have h01 : U₁ 0 1 = 0 := by
        rw [h10s, mul_zero, zero_add] at hOrth01
        exact (mul_eq_zero.mp hOrth01).resolve_right (star_ne_zero.mpr h11_ne)
      exact ⟨h01, h10⟩

/-! ### Part 3: Wiring `g16_eqI2_bob_rel_unitary_2x2_law` into `ctx.hAnn` on `G16Cell3_EqB_I2` -/

private lemma sliceA_eq_zero_offdiag_forces_Z_diag
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (Z : QMat)
    (h01 : sliceA_r3 ctx.ω.matrix Z 0 1 = 0)
    (h10 : sliceA_r3 ctx.ω.matrix Z 1 0 = 0) :
    Z 0 1 = 0 ∧ Z 1 0 = 0 := by
  obtain ⟨_, hS1, hSZ, hTr0, _⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG hEqI2
  -- Subtract `(Z.trace / 2) • 1` so `Z0 := Z - (Z.trace / 2) • 1` has `Z0.trace = 0` and `sliceA_r3 ω Z0 = 0`!
  let Z0 : QMat := Z - (Z.trace / 2 : ℂ) • (1 : QMat)
  have hZ0_tr : Z0.trace = 0 := by
    simp only [Z0, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    ring
  have hZ0_slice : sliceA_r3 ctx.ω.matrix Z0 = 0 := by
    have hLin : sliceA_r3 ctx.ω.matrix Z0 =
        sliceA_r3 ctx.ω.matrix Z - (Z.trace / 2 : ℂ) • sliceA_r3 ctx.ω.matrix (1 : QMat) := by
      ext a b
      simp only [Z0, sliceA_r3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    ext a b
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
    · exact (hTr0 Z0 hZ0_tr).1
    · rw [hLin]; simp [h01, hS1]
    · rw [hLin]; simp [h10, hS1]
    · exact (hTr0 Z0 hZ0_tr).2
  -- Now `Z0 ∈ LinearMap.ker sliceLin`, which has `finrank = 4 - 3 = 1` and contains `pauliZ ≠ 0`!
  let sliceLin : QMat →ₗ[ℂ] QMat :=
    { toFun := sliceA_r3 ctx.ω.matrix
      map_add' := fun A B => by
        ext a b; simp only [sliceA_r3, Matrix.add_apply, Fin.sum_univ_two]; ring
      map_smul' := fun r A => by
        ext a b; simp only [sliceA_r3, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two]; ring }
  have hRange : LinearMap.range sliceLin = sliceSubspaceA_r3 ctx.ω.matrix := by
    ext Y
    simp only [LinearMap.mem_range, sliceSubspaceA_r3]
    rfl
  have hRankNull := LinearMap.finrank_range_add_finrank_ker sliceLin
  rw [hRange, hr3, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hRankNull
  have hKerDim : Module.finrank ℂ (LinearMap.ker sliceLin) = 1 := by omega
  have hZ_in_ker : (pauliZ : QMat) ∈ LinearMap.ker sliceLin := hSZ
  have hZ0_in_ker : Z0 ∈ LinearMap.ker sliceLin := hZ0_slice
  have hSpan : Submodule.span ℂ ({(⟨pauliZ, hZ_in_ker⟩ : LinearMap.ker sliceLin)} : Set (LinearMap.ker sliceLin)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hNeZ : (⟨pauliZ, hZ_in_ker⟩ : LinearMap.ker sliceLin) ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      norm_num [pauliZ] at h00
    rw [finrank_span_singleton hNeZ, hKerDim]
  have hMem : (⟨Z0, hZ0_in_ker⟩ : LinearMap.ker sliceLin) ∈
      Submodule.span ℂ ({(⟨pauliZ, hZ_in_ker⟩ : LinearMap.ker sliceLin)} : Set (LinearMap.ker sliceLin)) := by
    rw [hSpan]; trivial
  rw [Submodule.mem_span_singleton] at hMem
  obtain ⟨t, ht⟩ := hMem
  have hZ0_eq : Z0 = t • (pauliZ : QMat) := (congrArg Subtype.val ht).symm
  have h01' := congrFun (congrFun hZ0_eq 0) 1
  have h10' := congrFun (congrFun hZ0_eq 1) 0
  simp only [Z0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Qubit) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Qubit) ≠ 0 by decide),
    mul_zero, sub_zero, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01' h10'
  exact ⟨h01', h10'⟩

/-- **Theorem 3 (`g16_eqI2_bob_matching_rigidity`):**
Across 100% of `G16Cell3_EqB_I2`, if `W₃ ∈ ctx.G` acts on `compSet c` as
`(embedB Q₁ U₁ + embedB Q₂ U₂) * Wproj (compSet c)` (and its adjoint as `U₁ᴴ, U₂ᴴ`)
for the matching projectors `Q₁ = Kᴴ * Qproj E₁ * K`, `Q₂ = Qproj (compSet c) - Q₁` of any
swapped-true matching transport `K : compSet c → E₁ ∪ E₂`, then `(U₁, U₂)` satisfies the exact
Branch 1 / Branch 2 rigidity dichotomy! -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_bob_matching_rigidity
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (κ₀ : ℝ) (hκ₀_ne : κ₀ ≠ 0)
    (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂) (hE1_2 : E₁.card = 2) (hE2_2 : E₂.card = 2)
    (hE1_closed : ∀ u ∈ E₁, ∀ v ∈ E₁ ∪ E₂, H u v ≠ 0 → v ∈ E₁)
    (hHnorm_c_sq : Hnorm H κ₀ (compSet H hH c) * Hnorm H κ₀ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (K : Gate) (hKL : Kᴴ * K = 1) (hKR : K * Kᴴ = 1)
    (s₁ s₂ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hMove : K * Qproj (compSet H hH c) * Kᴴ = Qproj (E₁ ∪ E₂))
    (hZ_to_H : K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * Kᴴ =
      s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂)))
    (hH_to_Z : K * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * Kᴴ =
      s₂ • (pauliZ ⊗ₖ mediatorSupportProj (E₁ ∪ E₂)))
    (hPopFwd : ∀ m ∈ E₁, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (0, i) (0, j) +
        (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hPopAdj : ∀ m ∈ compSet H hH c, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, j) +
        (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hE1_edge : ∃ u₁ v₁, u₁ ∈ E₁ ∧ v₁ ∈ E₁ ∧ H u₁ v₁ ≠ 0)
    (hE2_edge : ∃ u₂ v₂, u₂ ∈ E₂ ∧ v₂ ∈ E₂ ∧ H u₂ v₂ ≠ 0)
    (hSameWt : ∀ u₁ v₁ u₂ v₂, u₁ ∈ E₁ → v₁ ∈ E₁ → u₂ ∈ E₂ → v₂ ∈ E₂ →
      H u₁ v₁ ≠ 0 → H u₂ v₂ ≠ 0 → H u₁ v₁ * H v₁ u₁ = H u₂ v₂ * H v₂ u₂)
    (W₃ : WMat) (hW₃ : W₃ ∈ ctx.G)
    (U₁ U₂ : QMat) (hU1L : U₁ᴴ * U₁ = 1) (hU1R : U₁ * U₁ᴴ = 1)
    (hU2L : U₂ᴴ * U₂ = 1) (hU2R : U₂ * U₂ᴴ = 1)
    (hW₃_fwd : W₃ * Wproj (compSet H hH c) =
      (embedB (Kᴴ * Qproj E₁ * K) U₁ + embedB (Kᴴ * Qproj E₂ * K) U₂) * Wproj (compSet H hH c))
    (hW₃_adj : W₃ᴴ * Wproj (compSet H hH c) =
      (embedB (Kᴴ * Qproj E₁ * K) U₁ᴴ + embedB (Kᴴ * Qproj E₂ * K) U₂ᴴ) * Wproj (compSet H hH c)) :
    (U₂ = U₁ ∨ U₂ = -U₁) ∨
    (∃ α : ℂ, α * star α = 1 ∧ α ≠ star α ∧
      U₁ᴴ * U₂ = α • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) +
        star α • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ∧
      ((U₁ 0 1 = 0 ∧ U₁ 1 0 = 0) ∨ (U₁ 0 0 = 0 ∧ U₁ 1 1 = 0))) := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  have hc4 : (compSet H hH c).card = 4 :=
    (r3_g16_comp_structure ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG).1
  set D := compSet H hH c
  set Pc := mediatorSupportProj D
  set Q₁ := Kᴴ * Qproj E₁ * K
  set Q₂ := Kᴴ * Qproj E₂ * K
  set R₀ : CMatrix M M := fun i j => Q₁ (0, i) (0, j)
  set R₁ : CMatrix M M := fun i j => Q₁ (1, i) (1, j)
  obtain ⟨hR01_sum, hR0_sq, hR0_R1, _⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_matching_proj_structure H hH hDiag c hc4 κ₀ hκ₀_ne
      E₁ E₂ hDisj hE1_2 hE2_2 hE1_closed hHnorm_c_sq K hKL hKR s₁ s₂ hs₁
      hMove hZ_to_H hH_to_Z hPopFwd hPopAdj hE1_edge hE2_edge hSameWt
  change R₀ + R₁ = Pc at hR01_sum
  change R₀ * R₀ = R₀ at hR0_sq
  change R₀ * R₁ = 0 at hR0_R1
  obtain ⟨_, hQ1_off, _, _⟩ :=
    q1_block_diag_of_comm_Z H hH c κ₀ E₁ E₂ hDisj hE1_closed K hKL hKR s₁ hs₁ hMove hZ_to_H hR01_sum
  change ∀ i j, Q₁ (0, i) (1, j) = 0 ∧ Q₁ (1, i) (0, j) = 0 at hQ1_off
  have hNotInL :=
    SixBirdsQGGR.Verdict.g16_eqI2_matching_not_in_L H hH hDiag c hc4 κ₀ hκ₀_ne
      E₁ E₂ hDisj hE1_2 hE2_2 hE1_closed hHnorm_c_sq K hKL hKR s₁ s₂ hs₁
      hMove hZ_to_H hH_to_Z hPopFwd hPopAdj hE1_edge hE2_edge hSameWt
  change ¬ ∃ (d : M → ℂ) (lam : ℂ),
      ∀ i ∈ D, ∀ j ∈ D, ((2 : ℂ) • R₀ - Pc) i j = (Matrix.diagonal d + lam • H) i j at hNotInL
  -- Express `Q₁` and `Q₂` in terms of `R₀, R₁`: `Q₂ = Qproj D - Q₁`!
  have hQ1_herm : Q₁ᴴ = Q₁ := by
    simp only [Q₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, qproj_herm, Matrix.mul_assoc]
  have hQ2_herm : Q₂ᴴ = Q₂ := by
    simp only [Q₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, qproj_herm, Matrix.mul_assoc]
  have hQ12_sum : Q₁ + Q₂ = Qproj D := by
    have hMove_inv : Kᴴ * Qproj (E₁ ∪ E₂) * K = Qproj D := by
      calc Kᴴ * Qproj (E₁ ∪ E₂) * K = Kᴴ * (K * Qproj D * Kᴴ) * K := by rw [hMove]
        _ = (Kᴴ * K) * Qproj D * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = Qproj D := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
    rw [← hMove_inv, supportProj_union_disj E₁ E₂ hDisj]
    have hK : (1 : QMat) ⊗ₖ (mediatorSupportProj E₁ + mediatorSupportProj E₂) = Qproj E₁ + Qproj E₂ := by
      ext ⟨r, i⟩ ⟨s, j⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hK, Matrix.mul_add, Matrix.add_mul]
  have hQ2_00 (i j : M) : Q₂ (0, i) (0, j) = R₁ i j := by
    have h1 := congrFun (congrFun hQ12_sum (0, i)) (0, j)
    have h2 := congrFun (congrFun hR01_sum i) j
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at h1 h2
    change Q₁ (0, i) (0, j) + Q₂ (0, i) (0, j) = Pc i j at h1
    change R₀ i j + R₁ i j = Pc i j at h2
    linear_combination h1 - h2
  have hQ2_11 (i j : M) : Q₂ (1, i) (1, j) = R₀ i j := by
    have h1 := congrFun (congrFun hQ12_sum (1, i)) (1, j)
    have h2 := congrFun (congrFun hR01_sum i) j
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at h1 h2
    change Q₁ (1, i) (1, j) + Q₂ (1, i) (1, j) = Pc i j at h1
    change R₀ i j + R₁ i j = Pc i j at h2
    linear_combination h1 - h2
  have hQ2_off (i j : M) : Q₂ (0, i) (1, j) = 0 ∧ Q₂ (1, i) (0, j) = 0 := by
    constructor
    · have h1 := congrFun (congrFun hQ12_sum (0, i)) (1, j)
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (show (0 : Qubit) ≠ 1 by decide), zero_mul] at h1
      rw [(hQ1_off i j).1, zero_add] at h1; exact h1
    · have h1 := congrFun (congrFun hQ12_sum (1, i)) (0, j)
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply_ne (show (1 : Qubit) ≠ 0 by decide), zero_mul] at h1
      rw [(hQ1_off i j).2, zero_add] at h1; exact h1
  have hR1_R0 : R₁ * R₀ = 0 := by
    have hR0_herm : R₀ᴴ = R₀ := by
      ext i j; have h := congrFun (congrFun hQ1_herm (0, i)) (0, j)
      simpa [R₀, Matrix.conjTranspose_apply] using h
    have hR1_herm : R₁ᴴ = R₁ := by
      ext i j; have h := congrFun (congrFun hQ1_herm (1, i)) (1, j)
      simpa [R₁, Matrix.conjTranspose_apply] using h
    have h := congrArg Matrix.conjTranspose hR0_R1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hR0_herm, hR1_herm] at h
    exact h
  have hR1_sq : R₁ * R₁ = R₁ := by
    have hPcR0 : Pc * R₀ = R₀ := by
      calc Pc * R₀ = (R₀ + R₁) * R₀ := by rw [← hR01_sum]
        _ = R₀ * R₀ + R₁ * R₀ := Matrix.add_mul _ _ _
        _ = R₀ := by rw [hR0_sq, hR1_R0, add_zero]
    have hPc2 : Pc * Pc = Pc := mediatorSupportProj_mul_self D
    have hR1_def : R₁ = Pc - R₀ := eq_sub_of_add_eq' hR01_sum
    rw [hR1_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPc2, hPcR0, hR0_sq]
    have hR0Pc : R₀ * Pc = R₀ := by
      calc R₀ * Pc = R₀ * (R₀ + R₁) := by rw [← hR01_sum]
        _ = R₀ * R₀ + R₀ * R₁ := Matrix.mul_add _ _ _
        _ = R₀ := by rw [hR0_sq, hR0_R1, add_zero]
    rw [hR0Pc]; ext i j; simp
  -- Express `Q₁` and `Q₂` as explicit Kronecker sums!
  have hQ1_kron : Q₁ = Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ R₀ +
      Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ R₁ := by
    ext ⟨r, i⟩ ⟨s, j⟩
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp [Matrix.kroneckerMap_apply, R₀]
    · simp [Matrix.kroneckerMap_apply, (hQ1_off i j).1]
    · simp [Matrix.kroneckerMap_apply, (hQ1_off i j).2]
    · simp [Matrix.kroneckerMap_apply, R₁]
  have hQ2_kron : Q₂ = Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ R₁ +
      Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ R₀ := by
    ext ⟨r, i⟩ ⟨s, j⟩
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp [Matrix.kroneckerMap_apply, hQ2_00 i j]
    · simp [Matrix.kroneckerMap_apply, (hQ2_off i j).1]
    · simp [Matrix.kroneckerMap_apply, (hQ2_off i j).2]
    · simp [Matrix.kroneckerMap_apply, hQ2_11 i j]
  -- Core extraction lemma: for ANY `W ∈ ctx.G` and unitaries `V₁, V₂` with
  -- `W * Wproj D = (embedB Q₁ V₁ + embedB Q₂ V₂) * Wproj D`,
  -- `∀ X : QMat, (X * (V₁ᴴ * V₂) - (V₁ᴴ * V₂)ᴴ * X)` is diagonal!
  have hExtract (W : WMat) (hW : W ∈ ctx.G) (V₁ V₂ : QMat)
      (hV1L : V₁ᴴ * V₁ = 1)
      (hW_eq : W * Wproj D = (embedB Q₁ V₁ + embedB Q₂ V₂) * Wproj D) :
      ∀ X : QMat,
        (X * (V₁ᴴ * V₂) - (V₁ᴴ * V₂)ᴴ * X) 0 1 = 0 ∧
        (X * (V₁ᴴ * V₂) - (V₁ᴴ * V₂)ᴴ * X) 1 0 = 0 := by
    intro X
    let O_B : QMat := V₁ * X * V₁ᴴ
    have hZ_eq : V₁ᴴ * O_B * V₂ - V₂ᴴ * O_B * V₁ = X * (V₁ᴴ * V₂) - (V₁ᴴ * V₂)ᴴ * X := by
      have h1 : V₁ᴴ * O_B * V₂ = X * (V₁ᴴ * V₂) := by
        simp only [O_B, Matrix.mul_assoc, ← Matrix.mul_assoc V₁ᴴ V₁, hV1L, Matrix.one_mul]
      have h2 : V₂ᴴ * O_B * V₁ = (V₁ᴴ * V₂)ᴴ * X := by
        calc V₂ᴴ * O_B * V₁ = V₂ᴴ * (V₁ * X * V₁ᴴ) * V₁ := rfl
          _ = (V₂ᴴ * V₁) * X * (V₁ᴴ * V₁) := by simp only [Matrix.mul_assoc]
          _ = (V₁ᴴ * V₂)ᴴ * X := by
                rw [hV1L, Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1, h2]
    rw [← hZ_eq]
    -- Prove `sliceA_r3 ω (V₁ᴴ * O_B * V₂ - V₂ᴴ * O_B * V₁) a b = 0` for `(a, b) = (0, 1)` and `(1, 0)`!
    have hOffSlice (a b : Qubit) (hab : a ≠ b) :
        sliceA_r3 ctx.ω.matrix (V₁ᴴ * O_B * V₂ - V₂ᴴ * O_B * V₁) a b = 0 := by
      let O : PMat := Matrix.single b a (1 : ℂ) ⊗ₖ O_B
      obtain ⟨d, lam, hObs⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
      have hW_adj : Wproj D * Wᴴ = Wproj D * (embedB Q₁ V₁ᴴ + embedB Q₂ V₂ᴴ) := by
        have h := congrArg Matrix.conjTranspose hW_eq
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, wproj_herm_local,
          embedB_conjTranspose, hQ1_herm, hQ2_herm] at h
        exact h
      have hO_embed : O ⊗ₖ (1 : CMatrix M M) = embedB (Matrix.single b a (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) O_B := by
        ext ⟨⟨a1, b1⟩, i⟩ ⟨⟨a2, b2⟩, j⟩
        simp [O, embedB, Matrix.kroneckerMap_apply]
        ring
      let Eba : Gate := Matrix.single b a (1 : ℂ) ⊗ₖ (1 : CMatrix M M)
      -- 4 exact Kronecker products using `hQ1_kron, hQ2_kron, hR0_R1, hR1_R0, hR0_sq, hR1_sq`!
      have hMulE (A0 A1 B0 B1 : CMatrix M M) :
          (Matrix.single (0 : Qubit) 0 (1 : ℂ) ⊗ₖ A0 + Matrix.single (1 : Qubit) 1 (1 : ℂ) ⊗ₖ A1) *
            Eba *
          (Matrix.single (0 : Qubit) 0 (1 : ℂ) ⊗ₖ B0 + Matrix.single (1 : Qubit) 1 (1 : ℂ) ⊗ₖ B1) =
          Matrix.single b a (1 : ℂ) ⊗ₖ ((if b = 0 then A0 else A1) * (if a = 0 then B0 else B1)) := by
        have hS (p q : Qubit) :
            (Matrix.single p p (1 : ℂ) : QMat) * Matrix.single b a (1 : ℂ) * Matrix.single q q (1 : ℂ) =
              if p = b ∧ q = a then Matrix.single b a (1 : ℂ) else 0 := by
          ext x y
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
            rcases qubit_cases b with rfl | rfl <;> rcases qubit_cases a with rfl | rfl <;>
            rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Eba, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, hS 0 0, hS 0 1, hS 1 0, hS 1 1]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          simp
      have hQ1E1 : Q₁ * Eba * Q₁ = 0 := by
        rw [hQ1_kron, hMulE]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact absurd rfl hab
        · simp [hR1_R0]
        · simp [hR0_R1]
        · exact absurd rfl hab
      have hQ2E2 : Q₂ * Eba * Q₂ = 0 := by
        rw [hQ2_kron, hMulE]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact absurd rfl hab
        · simp [hR0_R1]
        · simp [hR1_R0]
        · exact absurd rfl hab
      have hQ1E2 : Q₁ * Eba * Q₂ = Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₀ else R₁) := by
        rw [hQ1_kron, hQ2_kron, hMulE]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact absurd rfl hab
        · simp [hR1_sq]
        · simp [hR0_sq]
        · exact absurd rfl hab
      have hQ2E1 : Q₂ * Eba * Q₁ = Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₁ else R₀) := by
        rw [hQ2_kron, hQ1_kron, hMulE]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact absurd rfl hab
        · simp [hR0_sq]
        · simp [hR1_sq]
        · exact absurd rfl hab
      have hSand : Wproj D * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D =
          Wproj D * (embedB (Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₀ else R₁)) (V₁ᴴ * O_B * V₂) +
            embedB (Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₁ else R₀)) (V₂ᴴ * O_B * V₁)) * Wproj D := by
        calc Wproj D * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D
            = (Wproj D * Wᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
          _ = Wproj D * ((embedB Q₁ V₁ᴴ + embedB Q₂ V₂ᴴ) * embedB Eba O_B * (embedB Q₁ V₁ + embedB Q₂ V₂)) * Wproj D := by
                rw [hW_adj, hW_eq, hO_embed]; simp only [Matrix.mul_assoc]; rfl
          _ = Wproj D * (embedB (Q₁ * Eba * Q₁) (V₁ᴴ * O_B * V₁) + embedB (Q₁ * Eba * Q₂) (V₁ᴴ * O_B * V₂) +
                embedB (Q₂ * Eba * Q₁) (V₂ᴴ * O_B * V₁) + embedB (Q₂ * Eba * Q₂) (V₂ᴴ * O_B * V₂)) * Wproj D := by
                simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul]; abel_nf
          _ = _ := by
                rw [hQ1E1, hQ2E2, hQ1E2, hQ2E1]
                have hZ0 (Y : QMat) : embedB (0 : Gate) Y = 0 := by ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [embedB]
                rw [hZ0, hZ0, zero_add, add_zero]
      set c₁ : ℂ := sliceA_r3 ctx.ω.matrix (V₁ᴴ * O_B * V₂) a b
      set c₂ : ℂ := sliceA_r3 ctx.ω.matrix (V₂ᴴ * O_B * V₁) a b
      have hEval (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
          weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) i j =
            c₁ * (if b = 0 then R₀ else R₁) i j + c₂ * (if b = 0 then R₁ else R₀) i j := by
        have hAt (p q : Path) : (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j) =
            (embedB (Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₀ else R₁)) (V₁ᴴ * O_B * V₂) +
              embedB (Matrix.single b a (1 : ℂ) ⊗ₖ (if b = 0 then R₁ else R₀)) (V₂ᴴ * O_B * V₁)) (q, i) (p, j) := by
          have hS := congrFun (congrFun hSand (q, i)) (p, j)
          have hStrip (X : WMat) : (Wproj D * X * Wproj D) (q, i) (p, j) = X (q, i) (p, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single j]
              · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hi, hj, Matrix.kroneckerMap_apply]
                  · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
                  · simp
                · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
                · simp
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
              · simp
            · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
            · simp
          rw [hStrip, hStrip] at hS
          exact hS
        simp only [weightedBusEffect, hAt, Fintype.sum_prod_type, Matrix.add_apply, embedB,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Fin.sum_univ_two]
        simp only [c₁, c₂, sliceA_r3, Fin.sum_univ_two]
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · exact absurd rfl hab
        · simp only [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            and_self, and_false, false_and, if_true, if_false, zero_mul, one_mul, mul_zero, add_zero, zero_add]; ring
        · simp only [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            and_self, and_false, false_and, if_true, if_false, zero_mul, one_mul, mul_zero, add_zero, zero_add]; ring
        · exact absurd rfl hab
      have hEqc : c₁ = c₂ := by
        by_contra hNe_c
        let δ : ℂ := if b = 0 then (c₁ - c₂) / 2 else (c₂ - c₁) / 2
        have hδ_ne : δ ≠ 0 := by
          rcases qubit_cases b with rfl | rfl
          · exact div_ne_zero (sub_ne_zero.mpr hNe_c) (by norm_num)
          · exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hNe_c)) (by norm_num)
        apply hNotInL
        refine ⟨fun i => (d i - (c₁ + c₂) / 2) / δ, lam / δ, fun i hi j hj => ?_⟩
        have h1 := congrFun (congrFun hObs i) j
        change weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) i j = _ at h1
        rw [hEval i j hi hj] at h1
        have hSum := congrFun (congrFun hR01_sum i) j
        simp only [Matrix.add_apply] at hSum
        have hLin : c₁ * (if b = 0 then R₀ else R₁) i j + c₂ * (if b = 0 then R₁ else R₀) i j =
            ((c₁ + c₂) / 2) * Pc i j + δ * ((2 : ℂ) • R₀ - Pc) i j := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]
          rcases qubit_cases b with rfl | rfl
          · simp only [if_true]; linear_combination c₂ * hSum
          · simp only [show (1 : Qubit) ≠ 0 by decide, if_false]; linear_combination c₁ * hSum
        rw [hLin] at h1
        have hPc_at : Pc i j = if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst hij; simp [Pc, mediatorSupportProj, hi]
          · simp [Pc, mediatorSupportProj, hij]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply] at h1 ⊢
        by_cases hij : i = j
        · subst hij
          simp only [if_true, hDiag i, mul_zero, add_zero] at h1 hPc_at ⊢
          rw [hPc_at, mul_one] at h1
          apply mul_left_cancel₀ hδ_ne
          rw [mul_div_cancel₀ _ hδ_ne]
          linear_combination h1
        · simp only [hij, if_false, zero_add] at h1 hPc_at ⊢
          rw [hPc_at, mul_zero, zero_add] at h1
          apply mul_left_cancel₀ hδ_ne
          rw [← mul_assoc, mul_div_cancel₀ _ hδ_ne]
          exact h1
      have hSub : sliceA_r3 ctx.ω.matrix (V₁ᴴ * O_B * V₂ - V₂ᴴ * O_B * V₁) a b = c₁ - c₂ := by
        simp only [c₁, c₂, sliceA_r3, Matrix.sub_apply, Fin.sum_univ_two]; ring
      rw [hSub, hEqc, sub_self]
    exact sliceA_eq_zero_offdiag_forces_Z_diag ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG hEqI2 _
      (hOffSlice 0 1 (by decide)) (hOffSlice 1 0 (by decide))
  exact SixBirdsQGGR.Verdict.g16_eqI2_bob_rel_unitary_2x2_law U₁ U₂ hU1L hU1R hU2L hU2R
    (hExtract W₃ hW₃ U₁ U₂ hU1L hW₃_fwd)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using
      hExtract W₃ᴴ (ctx.hG_adj _ hW₃) U₁ᴴ U₂ᴴ (by simpa using hU1R) hW₃_adj)

/-! ### Part 4: Same-Matching Alice Return to Large Component -/

/-- **Theorem 4 (`g16_eqI2_same_matching_to_large`):**
For ANY G16 Alice gate `a` acting on `S = g(compSet c)`, the product `a * g` is Class-D and hence
`a * Qproj S * aᴴ = Qproj (compSet e)` for a large component `e` (`3 ≤ (compSet e).card`). -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_same_matching_to_large
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (S : Finset M) (hMove : g * Qproj (compSet H hH c) * gᴴ = Qproj S) :
    ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧
      a * Qproj S * aᴴ = Qproj (compSet H hH e) := by
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  have hag : localLiftA (a * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ ha _ hg
  have hag' : localLiftA ((aᴴ)ᴴ * g) ∈ ctx.G := by simpa using hag
  have hD := r3_g16_mul_g16_classD ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ g ha' hg hA' hG hag'
  have hEqMat : (aᴴ)ᴴ * g = a * g := by simp
  have hD' : ∀ v, (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * g) hag).1.cK v = 0 ∧
      (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * g) hag).1.b v = 0 := by
    intro v
    revert hag' hD
    rw [hEqMat]
    intro _ hD
    exact hD v
  have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (a * g) hag
    (fun v => (hD' v).1) (fun v => (hD' v).2)).1
  obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
    c hc g (a * g) hg hag hG _ hU
  refine ⟨e, he, ?_⟩
  rw [← hMove]
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hE

/-! ### Part 5: Single-Branch `swapped = false` Cannot Reach a Matching on `G16_C2B_EQ_I2` -/

/-- **Theorem 5 (`g16_eqI2_swappedFalse_not_matching`):**
On 100% of `G16Cell3_EqB_I2`, NO single-branch (`K₁ = K₂`) `swapped = false` transport `W ∈ ctx.G`
can map `compSet c` onto a weight-`w` matching `E₁ ∪ E₂`. -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_swappedFalse_not_matching
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂)
    (W : WMat) (hW : W ∈ ctx.G)
    (K : Gate) (U_B : QMat) (hKL : Kᴴ * K = 1) (hUB_L : U_Bᴴ * U_B = 1)
    (hDecomp : W * Wproj (compSet H hH c) = embedB K U_B * Wproj (compSet H hH c))
    (hKMove : K * Qproj (compSet H hH c) * Kᴴ = Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}))
    (ε₁ ε₂ : ℂ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hZ_conj : K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * Kᴴ =
      ε₁ • (pauliZ ⊗ₖ mediatorSupportProj (({x₁, y₁} : Finset M) ∪ {x₂, y₂})))
    (hH_conj : K * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * Kᴴ =
      ε₂ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (({x₁, y₁} : Finset M) ∪ {x₂, y₂}))) :
    False := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  have hKR : K * Kᴴ = 1 := mul_eq_one_comm.mp hKL
  have hUB_R : U_B * U_Bᴴ = 1 := mul_eq_one_comm.mp hUB_L
  set D := compSet H hH c
  set E₁ : Finset M := {x₁, y₁}
  set E₂ : Finset M := {x₂, y₂}
  set S : Finset M := E₁ ∪ E₂
  set Pc := mediatorSupportProj D
  set PS := mediatorSupportProj S
  set PE₁ := mediatorSupportProj E₁
  set Hc := Hnorm H κ₀ D
  set HS := Hnorm H κ₀ S
  have hκ₀_ne : κ₀ ≠ 0 := by intro h0; rw [h0] at hκ₀_sq; norm_num at hκ₀_sq
  have hκ₀C : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₀_ne
  have hHc_sq : Hc * Hc = Pc :=
    r3_g16_Hnorm_sq_good4 ctx H hH hDiag hNe hKern hSlice hr2 c hc r0 hr0 g hg hG κ₀ hκ₀_sq D (Or.inl ⟨c, hc, rfl⟩)
  have hDisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab; subst hab
    have hca : compOf H hH a = compOf H hH x₁ := by
      have ha' : a ∈ compSet H hH (compOf H hH x₁) := hE1.2.1.symm ▸ ha
      exact (Finset.mem_filter.mp ha').2
    have hcb : compOf H hH a = compOf H hH x₂ := by
      have hb' : a ∈ compSet H hH (compOf H hH x₂) := hE2.2.1.symm ▸ hb
      exact (Finset.mem_filter.mp hb').2
    exact hNeComp (hca.symm.trans hcb)
  have hE1_closed : ∀ u ∈ E₁, ∀ v ∈ S, H u v ≠ 0 → v ∈ E₁ := by
    intro u hu v _ huv
    have hu' : u ∈ compSet H hH (compOf H hH x₁) := by rwa [hE1.2.1]
    have hcu : compOf H hH u = compOf H hH x₁ := (Finset.mem_filter.mp hu').2
    have hcv : compOf H hH v = compOf H hH x₁ := by
      rw [← hcu]; symm
      exact (compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨fun h => huv (h ▸ hDiag u), huv⟩)
    have hv_mem : v ∈ compSet H hH (compOf H hH x₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
    rwa [hE1.2.1] at hv_mem
  obtain ⟨_, hS1, hSZ, _, _⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG hEqI2
  let r₀ : Qubit := if ε₁ = 1 then 0 else 1
  let r₁ : Qubit := if ε₁ = 1 then 1 else 0
  have hr01 : r₀ ≠ r₁ := by
    rcases hε₁ with rfl | rfl
    · simp [r₀, r₁]
    · simp [r₀, r₁, show (-1 : ℂ) ≠ 1 by norm_num]
  have hK_sand : Qproj S * K * Qproj D = K * Qproj D := by
    calc Qproj S * K * Qproj D = (K * Qproj D * Kᴴ) * K * Qproj D := by rw [← hKMove]
      _ = K * (Qproj D * (Kᴴ * K) * Qproj D) := by simp only [Matrix.mul_assoc]
      _ = K * Qproj D := by rw [hKL, Matrix.mul_one, qproj_mul_self]
  have hK_off (a b : Qubit) (i j : M) (hj : j ∈ D)
      (hOffCase : (a = 0 ∧ b = r₁) ∨ (a = 1 ∧ b = r₀)) : K (a, i) (b, j) = 0 := by
    have hZ_eq : K * (pauliZ ⊗ₖ Pc) = (ε₁ • (pauliZ ⊗ₖ PS)) * K := by
      calc K * (pauliZ ⊗ₖ Pc) = (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * K := by simp only [Matrix.mul_assoc, hKL, Matrix.mul_one]
        _ = _ := by rw [hZ_conj]
    by_cases hi : i ∈ S
    · have hAt := congrFun (congrFun hZ_eq (a, i)) (b, j)
      have hL : (K * (pauliZ ⊗ₖ Pc)) (a, i) (b, j) = pauliZ b b * K (a, i) (b, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single j]
          · simp [Pc, mediatorSupportProj, hj, Matrix.kroneckerMap_apply]; ring
          · intro k _ hkj; simp [Pc, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqb; exact Finset.sum_eq_zero (fun k _ => by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
              simp [Matrix.kroneckerMap_apply, pauliZ] at hqb ⊢)
        · simp
      have hR : ((ε₁ • (pauliZ ⊗ₖ PS)) * K) (a, i) (b, j) = (ε₁ * pauliZ a a) * K (a, i) (b, j) := by
        rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · simp [PS, mediatorSupportProj, hi, Matrix.kroneckerMap_apply]; ring
          · intro k _ hki; simp [PS, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqa; exact Finset.sum_eq_zero (fun k _ => by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases a with rfl | rfl <;>
              simp [Matrix.kroneckerMap_apply, pauliZ] at hqa ⊢)
        · simp
      rw [hL, hR] at hAt
      have hNeCoeff : pauliZ b b - ε₁ * pauliZ a a ≠ 0 := by
        rcases hε₁ with hε | hε <;> rcases hOffCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num [r₀, r₁, hε, pauliZ]
      have h0 : (pauliZ b b - ε₁ * pauliZ a a) * K (a, i) (b, j) = 0 := by linear_combination hAt
      exact (mul_eq_zero.mp h0).resolve_left hNeCoeff
    · have hAt := congrFun (congrFun hK_sand (a, i)) (b, j)
      have hL : (Qproj S * K * Qproj D) (a, i) (b, j) = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqa; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqa)])
        · simp
      have hR : (K * Qproj D) (a, i) (b, j) = K (a, i) (b, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqb; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqb])
        · simp
      rw [hL, hR] at hAt; exact hAt.symm
  let K₀ : CMatrix M M := fun i j => if i ∈ S ∧ j ∈ D then K (0, i) (r₀, j) else 0
  let K₁ : CMatrix M M := fun i j => if i ∈ S ∧ j ∈ D then K (1, i) (r₁, j) else 0
  have hK_eq_kron : K * Qproj D =
      Matrix.single (0 : Qubit) r₀ (1 : ℂ) ⊗ₖ K₀ + Matrix.single (1 : Qubit) r₁ (1 : ℂ) ⊗ₖ K₁ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hLHS : (K * Qproj D) (a, i) (b, j) = if j ∈ D then K (a, i) (b, j) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single j]
        · by_cases hj : j ∈ D <;> simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro q _ hqb; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqb])
      · simp
    rw [hLHS]
    by_cases hj : j ∈ D
    · simp only [hj, if_true, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, K₀, K₁]
      by_cases hi : i ∈ S
      · rcases hε₁ with hε | hε <;> rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · simp [r₀, r₁, hε, hi]
        · simp [r₀, r₁, hε, hK_off 0 1 i j hj (Or.inl ⟨rfl, by simp [r₁, hε]⟩)]
        · simp [r₀, r₁, hε, hK_off 1 0 i j hj (Or.inr ⟨rfl, by simp [r₀, hε]⟩)]
        · simp [r₀, r₁, hε, hi]
        · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
          simp [r₀, r₁, hε, hne1, hK_off 0 0 i j hj (Or.inl ⟨rfl, by simp [r₁, hε, hne1]⟩)]
        · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
          simp [r₀, r₁, hε, hne1, hi]
        · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
          simp [r₀, r₁, hε, hne1, hi]
        · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
          simp [r₀, r₁, hε, hne1, hK_off 1 1 i j hj (Or.inr ⟨rfl, by simp [r₀, hε, hne1]⟩)]
      · have h0 : K (a, i) (b, j) = 0 := by
          have hAt := congrFun (congrFun hK_sand (a, i)) (b, j)
          have hL : (Qproj S * K * Qproj D) (a, i) (b, j) = 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single i]
              · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqa; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqa)])
            · simp
          rw [hL, hLHS, if_pos hj] at hAt; exact hAt.symm
        simp [hi, h0]
    · simp [hj, K₀, K₁]
  -- Step 2: Basic isometry & `H`-intertwining laws for `K₀` and `K₁` (`D ↔ S`)!
  have hK0_iso : K₀ᴴ * K₀ = Pc ∧ K₀ * K₀ᴴ = PS ∧ K₁ᴴ * K₁ = Pc ∧ K₁ * K₁ᴴ = PS := by
    have hL : (K * Qproj D)ᴴ * (K * Qproj D) = Qproj D := by
      simp only [Matrix.conjTranspose_mul, qproj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K, hKL,
        Matrix.one_mul, qproj_mul_self]
    have hR : (K * Qproj D) * (K * Qproj D)ᴴ = Qproj S := by
      calc (K * Qproj D) * (K * Qproj D)ᴴ = K * (Qproj D * Qproj D) * Kᴴ := by
            simp only [Matrix.conjTranspose_mul, qproj_herm, Matrix.mul_assoc]
        _ = Qproj S := by rw [qproj_mul_self, hKMove]
    rw [hK_eq_kron] at hL hR
    have hM (p q : Qubit) : (Matrix.single p q (1 : ℂ) : QMat)ᴴ = Matrix.single q p (1 : ℂ) := by
      ext x y; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    have hS (p1 q1 p2 q2 : Qubit) :
        (Matrix.single p1 q1 (1 : ℂ) : QMat) * Matrix.single p2 q2 (1 : ℂ) =
          if q1 = p2 then Matrix.single p1 q2 (1 : ℂ) else 0 := by
      ext x y
      rcases qubit_cases p1 with rfl | rfl <;> rcases qubit_cases q1 with rfl | rfl <;>
        rcases qubit_cases p2 with rfl | rfl <;> rcases qubit_cases q2 with rfl | rfl <;>
        rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, hM, hS, if_true, show (0 : Qubit) ≠ 1 by decide,
      show (1 : Qubit) ≠ 0 by decide, hr01, hr01.symm, if_false, Matrix.zero_kronecker,
      add_zero, zero_add] at hL hR
    have h1 : K₀ᴴ * K₀ = Pc := by
      ext i j; have h := congrFun (congrFun hL (r₀, i)) (r₀, j)
      simpa [Matrix.kroneckerMap_apply, hr01, hr01.symm] using h
    have h2 : K₁ᴴ * K₁ = Pc := by
      ext i j; have h := congrFun (congrFun hL (r₁, i)) (r₁, j)
      simpa [Matrix.kroneckerMap_apply, hr01, hr01.symm] using h
    have h3 : K₀ * K₀ᴴ = PS := by
      ext i j; have h := congrFun (congrFun hR (0, i)) (0, j)
      simpa [Matrix.kroneckerMap_apply] using h
    have h4 : K₁ * K₁ᴴ = PS := by
      ext i j; have h := congrFun (congrFun hR (1, i)) (1, j)
      simpa [Matrix.kroneckerMap_apply] using h
    exact ⟨h1, h3, h2, h4⟩
  have hK_intertwine : K₀ * Hc = (ε₂ • HS) * K₀ ∧ K₁ * Hc = (ε₂ • HS) * K₁ := by
    have hH_eq : (K * Qproj D) * ((1 : QMat) ⊗ₖ Hc) = (ε₂ • ((1 : QMat) ⊗ₖ HS)) * (K * Qproj D) := by
      have hPH : Qproj D * ((1 : QMat) ⊗ₖ Hc) = (1 : QMat) ⊗ₖ Hc := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases hi : i ∈ D <;> simp [mediatorSupportProj, Hc, Hnorm, hi]
        · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
        · simp
      have hH_K : K * ((1 : QMat) ⊗ₖ Hc) = (ε₂ • ((1 : QMat) ⊗ₖ HS)) * K := by
        calc K * ((1 : QMat) ⊗ₖ Hc) = (K * ((1 : QMat) ⊗ₖ Hc) * Kᴴ) * K := by simp only [Matrix.mul_assoc, hKL, Matrix.mul_one]
          _ = _ := by rw [hH_conj]
      have hHP : ((1 : QMat) ⊗ₖ Hc) * Qproj D = (1 : QMat) ⊗ₖ Hc := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; congr 1; ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hj : j ∈ D <;> simp [mediatorSupportProj, Hc, Hnorm, hj]
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      calc (K * Qproj D) * ((1 : QMat) ⊗ₖ Hc) = K * ((1 : QMat) ⊗ₖ Hc) := by rw [Matrix.mul_assoc, hPH]
        _ = K * ((1 : QMat) ⊗ₖ Hc) * Qproj D := by rw [Matrix.mul_assoc, hHP]
        _ = (ε₂ • ((1 : QMat) ⊗ₖ HS)) * (K * Qproj D) := by rw [hH_K, Matrix.mul_assoc]
    rw [hK_eq_kron] at hH_eq
    constructor
    · ext i j; have h := congrFun (congrFun hH_eq (0, i)) (r₀, j)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one] at h
      rcases hε₁ with hε | hε <;>
        simp [r₀, r₁, hε, Matrix.kroneckerMap_apply, Matrix.smul_apply] at h ⊢ <;>
        exact h
    · ext i j; have h := congrFun (congrFun hH_eq (1, i)) (r₁, j)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one] at h
      rcases hε₁ with hε | hε <;>
        simp [r₀, r₁, hε, Matrix.kroneckerMap_apply, Matrix.smul_apply] at h ⊢ <;>
        exact h
  -- Step 3: Show `K₀ᴴ * K₁ ∈ InStrictB2L H` on `D` (using `O_B` with `sliceA_r3 ω (U_Bᴴ * O_B * U_B) r₁ r₀ ≠ 0`)!
  have hK01_inL : ∃ (d : M → ℂ) (lam : ℂ), ∀ i ∈ D, ∀ j ∈ D, (K₀ᴴ * K₁) i j = (Matrix.diagonal d + lam • H) i j := by
    have hMemSingle : Matrix.single r₁ r₀ (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
      rw [hSlice]
      rcases qubit_cases r₀ with h0 | h0 <;> rcases qubit_cases r₁ with h1 | h1
      · exact absurd (h0.trans h1.symm) hr01
      · simp [h0, h1]
      · simp [h0, h1]
      · exact absurd (h0.trans h1.symm) hr01
    obtain ⟨X_B, hXB⟩ := hMemSingle
    let O_B : QMat := U_B * X_B * U_Bᴴ
    have hSliceVal : sliceA_r3 ctx.ω.matrix (U_Bᴴ * O_B * U_B) r₁ r₀ = 1 := by
      have hEq : U_Bᴴ * O_B * U_B = X_B := by
        calc U_Bᴴ * O_B * U_B = (U_Bᴴ * U_B) * X_B * (U_Bᴴ * U_B) := by simp only [O_B, Matrix.mul_assoc]
          _ = X_B := by rw [hUB_L, Matrix.one_mul, Matrix.mul_one]
      rw [hEq]
      change (sliceALinear_r3 ctx.ω.matrix X_B) r₁ r₀ = 1
      rw [hXB]; simp
    let O : PMat := Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ O_B
    obtain ⟨d, lam, hObs⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
    refine ⟨d, lam, fun i hi j hj => ?_⟩
    have hW_adj : Wproj D * Wᴴ = Wproj D * embedB Kᴴ U_Bᴴ := by
      have h := congrArg Matrix.conjTranspose hDecomp
      simp only [Pc, Matrix.conjTranspose_mul, wproj_herm_local, embedB_conjTranspose] at h
      exact h
    have hO_em : O ⊗ₖ (1 : CMatrix M M) = embedB (Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) O_B := by
      ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
      simp only [O, embedB, Matrix.kroneckerMap_apply]; ring
    have hProdK : (K * Qproj D)ᴴ * (Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * (K * Qproj D) =
        Matrix.single r₀ r₁ (1 : ℂ) ⊗ₖ (K₀ᴴ * K₁) := by
      rw [hK_eq_kron]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.add_mul, Matrix.mul_add,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hM (p q : Qubit) : (Matrix.single p q (1 : ℂ) : QMat)ᴴ = Matrix.single q p (1 : ℂ) := by
        ext x y; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
      rw [hM 0 r₀, hM 1 r₁]
      have hS (p1 q1 p2 q2 : Qubit) :
          (Matrix.single p1 q1 (1 : ℂ) : QMat) * Matrix.single (0 : Qubit) 1 (1 : ℂ) * Matrix.single p2 q2 (1 : ℂ) =
            if q1 = 0 ∧ p2 = 1 then Matrix.single p1 q2 (1 : ℂ) else 0 := by
        ext x y
        rcases qubit_cases p1 with rfl | rfl <;> rcases qubit_cases q1 with rfl | rfl <;>
          rcases qubit_cases p2 with rfl | rfl <;> rcases qubit_cases q2 with rfl | rfl <;>
          rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS, hS, hS, hS]; simp
    have hSand : Wproj D * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D =
        embedB (Matrix.single r₀ r₁ (1 : ℂ) ⊗ₖ (K₀ᴴ * K₁)) (U_Bᴴ * O_B * U_B) := by
      calc Wproj D * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D
          = (Wproj D * Wᴴ) * (O ⊗ₖ (1 : CMatrix M M)) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
        _ = (Wproj D * embedB Kᴴ U_Bᴴ) * embedB (Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) O_B *
              (embedB K U_B * Wproj D) := by rw [hW_adj, hDecomp, hO_em]
        _ = embedB ((K * Qproj D)ᴴ * (Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * (K * Qproj D))
              (U_Bᴴ * O_B * U_B) := by
              have hW1 : Wproj D = embedB (Qproj D) 1 := by
                ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
                simp only [embedB, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
                by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
              rw [hW1, embedB_mul, embedB_mul, embedB_mul, embedB_mul]
              simp only [Matrix.conjTranspose_mul, qproj_herm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by rw [hProdK]
    have hObs_ij := congrFun (congrFun hObs i) j
    have hAt (p q : Path) : (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j) =
        embedB (Matrix.single r₀ r₁ (1 : ℂ) ⊗ₖ (K₀ᴴ * K₁)) (U_Bᴴ * O_B * U_B) (q, i) (p, j) := by
      have hS := congrFun (congrFun hSand (q, i)) (p, j)
      have hStrip : (Wproj D * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D) (q, i) (p, j) =
          (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single j]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single i]
              · simp [mediatorSupportProj, hi, hj, Matrix.kroneckerMap_apply]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
            · simp
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
        · simp
      rw [← hStrip]; exact hS
    have hEval : weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) i j = (K₀ᴴ * K₁) i j := by
      simp only [weightedBusEffect, hAt, Fintype.sum_prod_type, embedB, Matrix.kroneckerMap_apply,
        Matrix.single_apply]
      have hSimp : (∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ w : Qubit,
          ctx.ω.matrix (x, y) (z, w) *
            ((if r₀ = z ∧ r₁ = x then (1 : ℂ) else 0) * (K₀ᴴ * K₁) i j * (U_Bᴴ * O_B * U_B) w y)) =
          sliceA_r3 ctx.ω.matrix (U_Bᴴ * O_B * U_B) r₁ r₀ * (K₀ᴴ * K₁) i j := by
        rw [Finset.sum_eq_single r₁]
        · simp only [sliceA_r3, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.sum_eq_single r₀]
          · simp only [and_self, if_true, one_mul]
            apply Finset.sum_congr rfl; intro w _; ring
          · intro z _ hz; exact Finset.sum_eq_zero (fun w _ => by simp [Ne.symm hz])
          · simp
        · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun w _ => by simp [Ne.symm hx])))
        · simp
      rw [hSimp, hSliceVal, one_mul]
    change weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) i j = _ at hObs_ij
    rw [← hEval]; exact hObs_ij
  -- Step 4: `K₀ᴴ * K₁` commutes with `Hc` → `K₀ᴴ * K₁ = a • Pc + b • Hc` → `K₁ᴴ * PE₁ * K₁ = K₀ᴴ * PE₁ * K₀`!
  have hK01_comm : (K₀ᴴ * K₁) * Hc = Hc * (K₀ᴴ * K₁) := by
    have hK0H_pull : K₀ᴴ * (ε₂ • HS) = Hc * K₀ᴴ := by
      have h1 := congrArg Matrix.conjTranspose hK_intertwine.1
      have hε2_s : star ε₂ = ε₂ := by rcases hε₂ with rfl | rfl <;> simp
      have hHc_h : Hcᴴ = Hc := by
        ext i j; simp only [Hc, Hnorm, Matrix.conjTranspose_apply]
        by_cases h : i ∈ D ∧ j ∈ D
        · simp [h.1, h.2, (congrFun (congrFun hH.eq j) i).symm]
        · have h' : ¬ (j ∈ D ∧ i ∈ D) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
          simp [h, h']
      have hHS_h : HSᴴ = HS := by
        ext i j; simp only [HS, Hnorm, Matrix.conjTranspose_apply]
        by_cases h : i ∈ S ∧ j ∈ S
        · simp [h.1, h.2, (congrFun (congrFun hH.eq j) i).symm]
        · have h' : ¬ (j ∈ S ∧ i ∈ S) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
          simp [h, h']
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hε2_s, hHc_h, hHS_h] using h1.symm
    calc (K₀ᴴ * K₁) * Hc = K₀ᴴ * (K₁ * Hc) := Matrix.mul_assoc _ _ _
      _ = K₀ᴴ * ((ε₂ • HS) * K₁) := by rw [hK_intertwine.2]
      _ = (K₀ᴴ * (ε₂ • HS)) * K₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (Hc * K₀ᴴ) * K₁ := by rw [hK0H_pull]
      _ = Hc * (K₀ᴴ * K₁) := Matrix.mul_assoc _ _ _
  have hK01_supp : ∀ i j, i ∉ D ∨ j ∉ D → (K₀ᴴ * K₁) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases hij with hi | hj
    · simp [K₀, Matrix.conjTranspose_apply, hi]
    · simp [K₁, hj]
  obtain ⟨d01, lam01, hK01_L⟩ := hK01_inL
  have hK01_lin : ∃ a b : ℂ, K₀ᴴ * K₁ = a • Pc + b • Hc := by
    have hCommH : ∀ i ∈ D, ∀ j ∈ D, ((K₀ᴴ * K₁) * H) i j = (H * (K₀ᴴ * K₁)) i j := by
      intro i hi j hj
      have hAt := congrFun (congrFun hK01_comm i) j
      have hL : ((K₀ᴴ * K₁) * Hc) i j = (κ₀ : ℂ) * ((K₀ᴴ * K₁) * H) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : k ∈ D
        · simp [Hc, Hnorm, hk, hj]; ring
        · simp [Hc, Hnorm, hk, hK01_supp i k (Or.inr hk)]
      have hR : (Hc * (K₀ᴴ * K₁)) i j = (κ₀ : ℂ) * (H * (K₀ᴴ * K₁)) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : k ∈ D
        · simp [Hc, Hnorm, hk, hi]; ring
        · simp [Hc, Hnorm, hk, hK01_supp k j (Or.inl hk)]
      rw [hL, hR] at hAt
      exact mul_left_cancel₀ hκ₀C hAt
    have hd_const : ∃ a : ℂ, ∀ i ∈ D, d01 i = a := by
      refine ⟨d01 r0, fun i hi => diag_comm_H_const_on_compSet H hH c d01 (fun x hx y hy => by
        have hC := hCommH x hx y hy
        have hL : ((K₀ᴴ * K₁) * H) x y = d01 x * H x y + lam01 * (H * H) x y := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ D, (Matrix.diagonal d01 + lam01 • H) x k * H k y)
          · symm; rw [← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro k hk; rw [hK01_L x hx k hk]
            · intro k _ hk; rw [hK01_supp x k (Or.inr hk), zero_mul]
          · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hkx; simp [Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
              · intro hnx; exact absurd hx hnx
            · rw [← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro k _; ring
              · intro k _ hk
                have hH0 : H x k = 0 := by
                  by_contra hnz
                  have hck : compOf H hH k = c := by
                    have hcx : compOf H hH x = c := (Finset.mem_filter.mp hx).2
                    rw [← hcx]
                    exact (compOf_eq_iff H hH k x).mpr (Relation.ReflTransGen.single
                      ⟨fun h => hnz (h ▸ hDiag x), herm_entry_ne_zero H hH x k hnz⟩)
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
                simp [hH0]
        have hR : (H * (K₀ᴴ * K₁)) x y = H x y * d01 y + lam01 * (H * H) x y := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ D, H x k * (Matrix.diagonal d01 + lam01 • H) k y)
          · symm; rw [← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro k hk; rw [hK01_L k hk y hy]
            · intro k _ hk; rw [hK01_supp k y (Or.inl hk), mul_zero]
          · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single y]
              · simp
              · intro k _ hky; simp [Matrix.diagonal_apply_ne _ hky]
              · intro hny; exact absurd hy hny
            · rw [← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro k _; ring
              · intro k _ hk
                have hH0 : H x k = 0 := by
                  by_contra hnz
                  have hck : compOf H hH k = c := by
                    have hcx : compOf H hH x = c := (Finset.mem_filter.mp hx).2
                    rw [← hcx]
                    exact (compOf_eq_iff H hH k x).mpr (Relation.ReflTransGen.single
                      ⟨fun h => hnz (h ▸ hDiag x), herm_entry_ne_zero H hH x k hnz⟩)
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
                simp [hH0]
        rw [hL, hR] at hC; linear_combination hC) hi hr0⟩
    obtain ⟨a, ha⟩ := hd_const
    refine ⟨a, lam01 / (κ₀ : ℂ), ?_⟩
    ext i j
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · rw [hK01_L i hi j hj]
        by_cases hij : i = j
        · subst hij; simp [Pc, mediatorSupportProj, Hc, Hnorm, hi, hDiag i, ha i hi]
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
            smul_eq_mul, Pc, mediatorSupportProj, Hc, Hnorm, hi, hj, and_self, if_true]
          field_simp [hκ₀C]
          ring
      · simp [hK01_supp i j (Or.inr hj), Pc, mediatorSupportProj, Hc, Hnorm, hj,
          show i ≠ j from fun h => hj (h ▸ hi)]
    · simp [hK01_supp i j (Or.inl hi), Pc, mediatorSupportProj, Hc, Hnorm, hi]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]
  obtain ⟨a, b, hK01_eq⟩ := hK01_lin
  -- Hence `K₁ = (a • PS + (b * ε₂) • HS) * K₀`, and `K₁ᴴ * PE₁ * K₁ = K₀ᴴ * PE₁ * K₀`!
  have hK1_eq : K₁ = (a • PS + (b * ε₂) • HS) * K₀ := by
    have hPS_K1 : PS * K₁ = K₁ := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hi : i ∈ S <;> simp [PS, mediatorSupportProj, K₁, hi]
      · intro k _ hki; simp [PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    calc K₁ = PS * K₁ := hPS_K1.symm
      _ = (K₀ * K₀ᴴ) * K₁ := by rw [hK0_iso.2.1]
      _ = K₀ * (K₀ᴴ * K₁) := Matrix.mul_assoc _ _ _
      _ = K₀ * (a • Pc + b • Hc) := by rw [hK01_eq]
      _ = a • (K₀ * Pc) + b • (K₀ * Hc) := by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      _ = a • (PS * K₀) + (b * ε₂) • (HS * K₀) := by
            have hK0Pc : K₀ * Pc = PS * K₀ := by
              ext i j
              rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single i]
              · by_cases hi : i ∈ S <;> by_cases hj : j ∈ D <;> simp [Pc, PS, mediatorSupportProj, K₀, hi, hj]
              · intro k _ hki; simp [PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
              · intro k _ hkj; simp [Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
              · simp
            rw [hK0Pc, hK_intertwine.1, Matrix.smul_mul, smul_smul]
      _ = (a • PS + (b * ε₂) • HS) * K₀ := by rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  have hK1_PE1_eq : K₁ᴴ * PE₁ * K₁ = K₀ᴴ * PE₁ * K₀ := by
    let U_S : CMatrix M M := a • PS + (b * ε₂) • HS
    have hUS_comm : U_S * PE₁ = PE₁ * U_S := by
      have hPE1_PS : PE₁ * PS = PE₁ := by
        simp only [PE₁, PS, S]
        rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.mul_add, mediatorSupportProj_mul_self,
          supportProj_mul_supportProj_disj E₁ E₂ hDisj, add_zero]
      have hPS_PE1 : PS * PE₁ = PE₁ := by
        simp only [PE₁, PS, S]
        rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.add_mul, mediatorSupportProj_mul_self,
          supportProj_mul_supportProj_disj E₂ E₁ hDisj.symm, add_zero]
      simp only [U_S, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hPE1_PS, hPS_PE1,
        HS, PE₁, S, supportProj_sub_mul_Hnorm_comm H hH κ₀ E₁ E₂ hE1_closed]
    have hUS_unit : U_Sᴴ * U_S = PS := by
      have h1 : K₀ᴴ * (U_Sᴴ * U_S) * K₀ = Pc := by
        calc K₀ᴴ * (U_Sᴴ * U_S) * K₀ = (U_S * K₀)ᴴ * (U_S * K₀) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = K₁ᴴ * K₁ := by rw [← hK1_eq]
          _ = Pc := hK0_iso.2.2.1
      have hU_sand : PS * (U_Sᴴ * U_S) * PS = U_Sᴴ * U_S := by
        have hUP : U_S * PS = U_S := by
          have hHS_PS : HS * PS = HS := by
            ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
            · by_cases hj : j ∈ S <;> simp [PS, mediatorSupportProj, HS, Hnorm, hj]
            · intro k _ hkj; simp [PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
            · simp
          simp only [U_S, Matrix.add_mul, Matrix.smul_mul, PS, mediatorSupportProj_mul_self, hHS_PS]
        have hPS_h : PSᴴ = PS := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ S <;> simp [PS, mediatorSupportProj, hi]
          · simp [PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hij), hij]
        have hPU : PS * U_Sᴴ = U_Sᴴ := by
          have h := congrArg Matrix.conjTranspose hUP
          simpa [Matrix.conjTranspose_mul, hPS_h] using h
        calc PS * (U_Sᴴ * U_S) * PS = (PS * U_Sᴴ) * (U_S * PS) := by simp only [Matrix.mul_assoc]
          _ = U_Sᴴ * U_S := by rw [hPU, hUP]
      calc U_Sᴴ * U_S = PS * (U_Sᴴ * U_S) * PS := hU_sand.symm
        _ = (K₀ * K₀ᴴ) * (U_Sᴴ * U_S) * (K₀ * K₀ᴴ) := by rw [hK0_iso.2.1]
        _ = K₀ * (K₀ᴴ * (U_Sᴴ * U_S) * K₀) * K₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = K₀ * Pc * K₀ᴴ := by rw [h1]
        _ = K₀ * (K₀ᴴ * K₀) * K₀ᴴ := by rw [hK0_iso.1]
        _ = (K₀ * K₀ᴴ) * (K₀ * K₀ᴴ) := by simp only [Matrix.mul_assoc]
        _ = PS := by rw [hK0_iso.2.1, mediatorSupportProj_mul_self]
    have hPS_PE1 : PS * PE₁ = PE₁ := by
      simp only [PE₁, PS, S]
      rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.add_mul, mediatorSupportProj_mul_self,
        supportProj_mul_supportProj_disj E₂ E₁ hDisj.symm, add_zero]
    calc K₁ᴴ * PE₁ * K₁ = K₀ᴴ * (U_Sᴴ * PE₁ * U_S) * K₀ := by
          rw [hK1_eq]; simp only [U_S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = K₀ᴴ * ((U_Sᴴ * U_S) * PE₁) * K₀ := by
          rw [Matrix.mul_assoc U_Sᴴ PE₁ U_S, ← hUS_comm]; simp only [Matrix.mul_assoc]
      _ = K₀ᴴ * PE₁ * K₀ := by rw [hUS_unit, hPS_PE1]
  -- Step 5: `Eff₁ := ∑ u ∈ E₁, compressedEffect ω W u` equals `K₀ᴴ * PE₁ * K₀` on `D`, lies in `L(H)`,
  -- and commutes with `Hc` → `K₀ᴴ * PE₁ * K₀ = d₀ • Pc + lam • Hc` → impossible projector!
  have hPE1_inL : ∃ (d : M → ℂ) (lam : ℂ), ∀ i ∈ D, ∀ j ∈ D, (K₀ᴴ * PE₁ * K₀) i j = (Matrix.diagonal d + lam • H) i j := by
    have hEach (u : M) : ∃ (du : M → ℂ) (lu : ℂ), compressedEffect ctx.ω.matrix W u = Matrix.diagonal du + lu • H := by
      obtain ⟨dr, cr, hEq⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W hW u
      exact ⟨fun i => (dr i : ℂ), (cr : ℂ), hEq⟩
    choose du lu hDu using hEach
    refine ⟨fun i => ∑ u ∈ E₁, du u i, ∑ u ∈ E₁, lu u, fun i hi j hj => ?_⟩
    have hSumEff : (∑ u ∈ E₁, compressedEffect ctx.ω.matrix W u i j) = (K₀ᴴ * PE₁ * K₀) i j := by
      have hOne (u : M) : compressedEffect ctx.ω.matrix W u i j =
          (1 / 2 : ℂ) * ((K₀ᴴ * Matrix.single u u (1 : ℂ) * K₀) i j + (K₁ᴴ * Matrix.single u u (1 : ℂ) * K₁) i j) := by
        let Eu : Gate := (1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)
        have hW_adj : Wproj D * Wᴴ = Wproj D * embedB Kᴴ U_Bᴴ := by
          have h := congrArg Matrix.conjTranspose hDecomp
          simp only [Pc, Matrix.conjTranspose_mul, wproj_herm_local, embedB_conjTranspose] at h; exact h
        have hSand : Wproj D * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) * Wproj D =
            embedB ((K * Qproj D)ᴴ * Eu * (K * Qproj D)) (1 : QMat) := by
          have hW1 : Wproj D = embedB (Qproj D) 1 := by
            ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
            simp only [embedB, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
          have hEu : (1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ) = embedB Eu 1 := by
            ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
            simp only [embedB, Eu, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
          calc Wproj D * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) * Wproj D
              = (Wproj D * Wᴴ) * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
            _ = (Wproj D * embedB Kᴴ U_Bᴴ) * embedB Eu 1 * (embedB K U_B * Wproj D) := by rw [hW_adj, hDecomp, hEu]
            _ = _ := by
                  rw [hW1, embedB_mul, embedB_mul, embedB_mul, embedB_mul]
                  simp only [Matrix.conjTranspose_mul, qproj_herm, Matrix.one_mul, Matrix.mul_one, hUB_L, Matrix.mul_assoc]
        have hAt (p q : Path) : (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) (q, i) (p, j) =
            embedB ((K * Qproj D)ᴴ * Eu * (K * Qproj D)) (1 : QMat) (q, i) (p, j) := by
          have hS := congrFun (congrFun hSand (q, i)) (p, j)
          have hStrip : (Wproj D * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) * Wproj D) (q, i) (p, j) =
              (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) (q, i) (p, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single j]
              · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hi, hj, Matrix.kroneckerMap_apply]
                  · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
                  · simp
                · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
                · simp
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
              · simp
            · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
            · simp
          rw [← hStrip]; exact hS
        have hProd : (K * Qproj D)ᴴ * Eu * (K * Qproj D) =
            Matrix.single r₀ r₀ (1 : ℂ) ⊗ₖ (K₀ᴴ * Matrix.single u u (1 : ℂ) * K₀) +
            Matrix.single r₁ r₁ (1 : ℂ) ⊗ₖ (K₁ᴴ * Matrix.single u u (1 : ℂ) * K₁) := by
          rw [hK_eq_kron]
          simp only [Eu, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.add_mul, Matrix.mul_add,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          have hM (p q : Qubit) : (Matrix.single p q (1 : ℂ) : QMat)ᴴ = Matrix.single q p (1 : ℂ) := by
            ext x y; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
          rw [hM 0 r₀, hM 1 r₁]
          have hS (p1 q1 p2 q2 : Qubit) :
              (Matrix.single p1 q1 (1 : ℂ) : QMat) * Matrix.single p2 q2 (1 : ℂ) =
                if q1 = p2 then Matrix.single p1 q2 (1 : ℂ) else 0 := by
            ext x y
            rcases qubit_cases p1 with rfl | rfl <;> rcases qubit_cases q1 with rfl | rfl <;>
              rcases qubit_cases p2 with rfl | rfl <;> rcases qubit_cases q2 with rfl | rfl <;>
              rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [hS, hS, hS, hS]; simp
        simp only [compressedEffect, hAt, hProd, Fintype.sum_prod_type, embedB, Matrix.add_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
        have hS1_00 : sliceA_r3 ctx.ω.matrix (1 : QMat) 0 0 = 1 / 2 := by
          have h := congrFun (congrFun hS1 0) 0; simpa using h
        have hS1_11 : sliceA_r3 ctx.ω.matrix (1 : QMat) 1 1 = 1 / 2 := by
          have h := congrFun (congrFun hS1 1) 1; simpa using h
        simp only [sliceA_r3, Fin.sum_univ_two, Matrix.one_apply,
          show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
          if_true, if_false, mul_one, mul_zero, add_zero, zero_add] at hS1_00 hS1_11
        rcases hε₁ with hε | hε
        · simp only [r₀, r₁, hε, Fin.sum_univ_two, if_true, if_false,
            show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            and_self, and_false, false_and, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add]
          linear_combination ((K₀ᴴ * Matrix.single u u (1 : ℂ) * K₀) i j) * hS1_00 +
            ((K₁ᴴ * Matrix.single u u (1 : ℂ) * K₁) i j) * hS1_11
        · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
          simp only [r₀, r₁, hε, hne1, Fin.sum_univ_two, if_true, if_false,
            show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
            and_self, and_false, false_and, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add]
          linear_combination ((K₀ᴴ * Matrix.single u u (1 : ℂ) * K₀) i j) * hS1_11 +
            ((K₁ᴴ * Matrix.single u u (1 : ℂ) * K₁) i j) * hS1_00
      have hSumMat (A : CMatrix M M) :
          (∑ u ∈ E₁, (Aᴴ * Matrix.single u u (1 : ℂ) * A) i j) = (Aᴴ * PE₁ * A) i j := by
        have hPE1_sum : PE₁ = ∑ u ∈ E₁, Matrix.single u u (1 : ℂ) := by
          ext x y; rw [Matrix.sum_apply]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ E₁
            · rw [Finset.sum_eq_single x]
              · simp [PE₁, mediatorSupportProj, hx]
              · intro u _ hux; simp [hux]
              · intro h; exact absurd hx h
            · rw [Finset.sum_eq_zero (fun u hu => by simp [show u ≠ x from fun h => hx (h ▸ hu)])]
              simp [PE₁, mediatorSupportProj, hx]
          · rw [Finset.sum_eq_zero (fun u _ => by
                simp only [Matrix.single_apply]; rw [if_neg (fun h => hxy (h.1.symm.trans h.2))])]
            simp [PE₁, mediatorSupportProj, hxy]
        rw [hPE1_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      calc (∑ u ∈ E₁, compressedEffect ctx.ω.matrix W u i j)
          = (1 / 2 : ℂ) * ((∑ u ∈ E₁, (K₀ᴴ * Matrix.single u u (1 : ℂ) * K₀) i j) +
              (∑ u ∈ E₁, (K₁ᴴ * Matrix.single u u (1 : ℂ) * K₁) i j)) := by
                simp_rw [hOne]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = (1 / 2 : ℂ) * ((K₀ᴴ * PE₁ * K₀) i j + (K₁ᴴ * PE₁ * K₁) i j) := by rw [hSumMat K₀, hSumMat K₁]
        _ = (K₀ᴴ * PE₁ * K₀) i j := by rw [hK1_PE1_eq]; ring
    rw [← hSumEff]
    have hR : (Matrix.diagonal (fun i => ∑ u ∈ E₁, du u i) + (∑ u ∈ E₁, lu u) • H) i j =
        ∑ u ∈ E₁, (Matrix.diagonal (du u) + lu u • H) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1; by_cases hij : i = j <;> simp [hij]
    rw [hR]; apply Finset.sum_congr rfl; intro u _; rw [hDu u]
  -- Step 6: `P := K₀ᴴ * PE₁ * K₀` commutes with `Hc`, lies in `L(H)`, and `P * P = P` → contradiction!
  let P : CMatrix M M := K₀ᴴ * PE₁ * K₀
  have hP_comm : P * Hc = Hc * P := by
    have hK0H_pull : K₀ᴴ * (ε₂ • HS) = Hc * K₀ᴴ := by
      have h1 := congrArg Matrix.conjTranspose hK_intertwine.1
      have hε2_s : star ε₂ = ε₂ := by rcases hε₂ with rfl | rfl <;> simp
      have hHc_h : Hcᴴ = Hc := by
        ext i j; simp only [Hc, Hnorm, Matrix.conjTranspose_apply]
        by_cases h : i ∈ D ∧ j ∈ D
        · simp [h.1, h.2, (congrFun (congrFun hH.eq j) i).symm]
        · have h' : ¬ (j ∈ D ∧ i ∈ D) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
          simp [h, h']
      have hHS_h : HSᴴ = HS := by
        ext i j; simp only [HS, Hnorm, Matrix.conjTranspose_apply]
        by_cases h : i ∈ S ∧ j ∈ S
        · simp [h.1, h.2, (congrFun (congrFun hH.eq j) i).symm]
        · have h' : ¬ (j ∈ S ∧ i ∈ S) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
          simp [h, h']
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hε2_s, hHc_h, hHS_h] using h1.symm
    calc P * Hc = K₀ᴴ * PE₁ * (K₀ * Hc) := by simp only [P, Matrix.mul_assoc]
      _ = K₀ᴴ * (PE₁ * (ε₂ • HS)) * K₀ := by rw [hK_intertwine.1]; simp only [Matrix.mul_assoc]
      _ = K₀ᴴ * ((ε₂ • HS) * PE₁) * K₀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul,
              show PE₁ * HS = HS * PE₁ from supportProj_sub_mul_Hnorm_comm H hH κ₀ E₁ E₂ hE1_closed]
      _ = (K₀ᴴ * (ε₂ • HS)) * PE₁ * K₀ := by simp only [Matrix.mul_assoc]
      _ = Hc * P := by rw [hK0H_pull]; simp only [P, Matrix.mul_assoc]
  have hP_supp : ∀ i j, i ∉ D ∨ j ∉ D → P i j = 0 := by
    intro i j hij
    simp only [P, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    rcases hij with hi | hj
    · rw [Finset.sum_eq_zero (fun l _ => by simp [K₀, Matrix.conjTranspose_apply, hi]), zero_mul]
    · simp [K₀, hj]
  obtain ⟨dP, lamP, hP_L⟩ := hPE1_inL
  have hP_lin : ∃ d₀ μ : ℂ, P = d₀ • Pc + μ • Hc := by
    have hCommH : ∀ i ∈ D, ∀ j ∈ D, (P * H) i j = (H * P) i j := by
      intro i hi j hj
      have hAt := congrFun (congrFun hP_comm i) j
      have hL : (P * Hc) i j = (κ₀ : ℂ) * (P * H) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : k ∈ D
        · simp [Hc, Hnorm, hk, hj]; ring
        · simp [Hc, Hnorm, hk, hP_supp i k (Or.inr hk)]
      have hR : (Hc * P) i j = (κ₀ : ℂ) * (H * P) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : k ∈ D
        · simp [Hc, Hnorm, hk, hi]; ring
        · simp [Hc, Hnorm, hk, hP_supp k j (Or.inl hk)]
      rw [hL, hR] at hAt; exact mul_left_cancel₀ hκ₀C hAt
    have hd_constP : ∃ d₀ : ℂ, ∀ i ∈ D, dP i = d₀ := by
      refine ⟨dP r0, fun i hi => diag_comm_H_const_on_compSet H hH c dP (fun x hx y hy => by
        have hC := hCommH x hx y hy
        have hL : (P * H) x y = dP x * H x y + lamP * (H * H) x y := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ D, (Matrix.diagonal dP + lamP • H) x k * H k y)
          · symm; rw [← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro k hk; dsimp only [P]; rw [hP_L x hx k hk]
            · intro k _ hk; rw [hP_supp x k (Or.inr hk), zero_mul]
          · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hkx; simp [Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
              · intro hnx; exact absurd hx hnx
            · rw [← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro k _; ring
              · intro k _ hk
                have hH0 : H x k = 0 := by
                  by_contra hnz
                  have hck : compOf H hH k = c := by
                    have hcx : compOf H hH x = c := (Finset.mem_filter.mp hx).2
                    rw [← hcx]
                    exact (compOf_eq_iff H hH k x).mpr (Relation.ReflTransGen.single
                      ⟨fun h => hnz (h ▸ hDiag x), herm_entry_ne_zero H hH x k hnz⟩)
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
                simp [hH0]
        have hR : (H * P) x y = H x y * dP y + lamP * (H * H) x y := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ D, H x k * (Matrix.diagonal dP + lamP • H) k y)
          · symm; rw [← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro k hk; dsimp only [P]; rw [hP_L k hk y hy]
            · intro k _ hk; rw [hP_supp k y (Or.inl hk), mul_zero]
          · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single y]
              · simp
              · intro k _ hky; simp [Matrix.diagonal_apply_ne _ hky]
              · intro hny; exact absurd hy hny
            · rw [← Finset.sum_subset (Finset.subset_univ D)]
              · apply Finset.sum_congr rfl; intro k _; ring
              · intro k _ hk
                have hH0 : H x k = 0 := by
                  by_contra hnz
                  have hck : compOf H hH k = c := by
                    have hcx : compOf H hH x = c := (Finset.mem_filter.mp hx).2
                    rw [← hcx]
                    exact (compOf_eq_iff H hH k x).mpr (Relation.ReflTransGen.single
                      ⟨fun h => hnz (h ▸ hDiag x), herm_entry_ne_zero H hH x k hnz⟩)
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
                simp [hH0]
        rw [hL, hR] at hC; linear_combination hC) hi hr0⟩
    obtain ⟨d₀, hd₀⟩ := hd_constP
    refine ⟨d₀, lamP / (κ₀ : ℂ), ?_⟩
    ext i j
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · dsimp only [P]; rw [hP_L i hi j hj]
        by_cases hij : i = j
        · subst hij; simp [Pc, mediatorSupportProj, Hc, Hnorm, hi, hDiag i, hd₀ i hi]
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
            smul_eq_mul, Pc, mediatorSupportProj, Hc, Hnorm, hi, hj, and_self, if_true]
          field_simp [hκ₀C]
          ring
      · simp [hP_supp i j (Or.inr hj), Pc, mediatorSupportProj, Hc, Hnorm, hj,
          show i ≠ j from fun h => hj (h ▸ hi)]
    · simp [hP_supp i j (Or.inl hi), Pc, mediatorSupportProj, Hc, Hnorm, hi]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]
  obtain ⟨d₀, μ, hP_eq⟩ := hP_lin
  -- Push `P = d₀ • Pc + μ • Hc` forward by `K₀ · K₀ᴴ`: `PE₁ = d₀ • PS + (μ * ε₂) • HS`!
  have hPush : PE₁ = d₀ • PS + (μ * ε₂) • HS := by
    have hPS_PE1 : PS * PE₁ * PS = PE₁ := by
      have h1 : PS * PE₁ = PE₁ := by
        simp only [PE₁, PS, S]
        rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.add_mul, mediatorSupportProj_mul_self,
          supportProj_mul_supportProj_disj E₂ E₁ hDisj.symm, add_zero]
      have h2 : PE₁ * PS = PE₁ := by
        simp only [PE₁, PS, S]
        rw [supportProj_union_disj E₁ E₂ hDisj, Matrix.mul_add, mediatorSupportProj_mul_self,
          supportProj_mul_supportProj_disj E₁ E₂ hDisj, add_zero]
      rw [h1, h2]
    have hLHS : K₀ * P * K₀ᴴ = PE₁ := by
      calc K₀ * P * K₀ᴴ = (K₀ * K₀ᴴ) * PE₁ * (K₀ * K₀ᴴ) := by simp only [P, Matrix.mul_assoc]
        _ = PE₁ := by rw [hK0_iso.2.1, hPS_PE1]
    have hRHS : K₀ * (d₀ • Pc + μ • Hc) * K₀ᴴ = d₀ • PS + (μ * ε₂) • HS := by
      have hK0Pc : K₀ * Pc * K₀ᴴ = PS := by
        calc K₀ * Pc * K₀ᴴ = K₀ * (K₀ᴴ * K₀) * K₀ᴴ := by rw [hK0_iso.1]
          _ = (K₀ * K₀ᴴ) * (K₀ * K₀ᴴ) := by simp only [Matrix.mul_assoc]
          _ = PS := by rw [hK0_iso.2.1, mediatorSupportProj_mul_self]
      have hHS_PS : HS * PS = HS := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hj : j ∈ S <;> simp [PS, mediatorSupportProj, HS, Hnorm, hj]
        · intro k _ hkj; simp [PS, mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        hK0Pc, hK_intertwine.1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hK0_iso.2.1, hHS_PS, smul_smul]
    rw [← hLHS, hP_eq, hRHS]
  have hx1_E1 : x₁ ∈ E₁ := Finset.mem_insert_self x₁ {y₁}
  have hx2_E2 : x₂ ∈ E₂ := Finset.mem_insert_self x₂ {y₂}
  have hx1_S : x₁ ∈ S := Finset.mem_union_left E₂ hx1_E1
  have hx2_S : x₂ ∈ S := Finset.mem_union_right E₁ hx2_E2
  have hx2_not1 : x₂ ∉ E₁ := Finset.disjoint_right.mp hDisj hx2_E2
  have hAt1 := congrFun (congrFun hPush x₁) x₁
  have hAt2 := congrFun (congrFun hPush x₂) x₂
  simp only [PE₁, PS, HS, mediatorSupportProj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply_eq, hx1_E1, hx2_not1, hx1_S, hx2_S, if_true, if_false, mul_one,
    Hnorm_diag_zero H hDiag κ₀ S x₁, Hnorm_diag_zero H hDiag κ₀ S x₂, mul_zero, add_zero] at hAt1 hAt2
  exact one_ne_zero (hAt1.trans hAt2.symm)

/-! ### Part 6: Unconditional `swapped = true` Theorem B (`∀ u ∈ U, F'.DK e3Vec u = 0`) on `G16_C2B_EQ_I2` -/

/-- **Theorem 6 (`g16_eqI2_swappedTrue_DK_zero`):**
Unconditional `swapped = true` Theorem B (`∀ u ∈ U, F'.DK e3Vec u = 0`) across 100% of
`G16Cell3_EqB_I2` for BOTH Branch 1 (`K₁ = K₂`) and Branch 2 (`K₁ ≠ K₂` in `{|0⟩⟨0|, |1⟩⟨1|}`),
using ONLY `σ_A = (1/2) • 1` and `sliceA_r3 ω pauliZ = 0` (ZERO `μ₁ > μ₂`). -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_swappedTrue_DK_zero
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (W : WMat) (hW : W ∈ ctx.G)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂)
    (K₁ K₂ : Gate) (U_B : QMat)
    (hK₁_L : K₁ᴴ * K₁ = 1) (hK₂_L : K₂ᴴ * K₂ = 1) (hUB_L : U_Bᴴ * U_B = 1)
    (hMove : W * Wproj (compSet H hH c) * Wᴴ = Wproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}))
    (hDecomp : W * Wproj (compSet H hH c) =
      (embedB K₁ (U_B * Matrix.single (0 : Qubit) 0 (1 : ℂ)) +
       embedB K₂ (U_B * Matrix.single (1 : Qubit) 1 (1 : ℂ))) * Wproj (compSet H hH c))
    (ε₁ ε₂ : ℂ) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hZ₁ : K₁ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₁ᴴ =
      ε₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (({x₁, y₁} : Finset M) ∪ {x₂, y₂})))
    (hZ₂ : K₂ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₂ᴴ =
      ε₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (({x₁, y₁} : Finset M) ∪ {x₂, y₂})))
    (hH₁ : K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₁ᴴ =
      ε₂ • (pauliZ ⊗ₖ mediatorSupportProj (({x₁, y₁} : Finset M) ∪ {x₂, y₂})))
    (hH₂ : K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₂ᴴ =
      ε₂ • (pauliZ ⊗ₖ mediatorSupportProj (({x₁, y₁} : Finset M) ∪ {x₂, y₂})))
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (U : Finset M) (hPushU : a * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * aᴴ = Qproj U) :
    let ha' : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
    ∀ u ∈ U, (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1.DK e3Vec u = 0 := by
  dsimp only
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  set D := compSet H hH c
  set E₁ : Finset M := {x₁, y₁}
  set E₂ : Finset M := {x₂, y₂}
  set S : Finset M := E₁ ∪ E₂
  set Kc := Hnorm H κ₀ D
  set Ks := Hnorm H κ₀ S
  have hc4 : D.card = 4 := (r3_g16_comp_structure ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG).1
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  let F' := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1
  let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) + (F'.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
  obtain ⟨_, _, _, _, _, hZ_B0, s', _, hH_Z⟩ :=
    r3_g16_matching_B0_push ctx H hH hDiag hNe hKern hSlice hr2 c hc r0 hr0 κ₀ hκ₀_sq a ha hA
      x₁ y₁ x₂ y₂ hE1 hE2 hNeComp U hPushU
  obtain ⟨_, hS1, hSZ, _, _⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG hEqI2
  have hSliceP0 : sliceA_r3 ctx.ω.matrix (Matrix.single (0 : Qubit) 0 (1 : ℂ)) = (1 / 4 : ℂ) • (1 : QMat) := by
    have hP0_eq : (Matrix.single (0 : Qubit) 0 (1 : ℂ) : QMat) = (1 / 2 : ℂ) • ((1 : QMat) + pauliZ) := by
      ext p q; rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
        norm_num [pauliZ]
    rw [hP0_eq]
    ext p q
    have hLin : sliceA_r3 ctx.ω.matrix ((1 / 2 : ℂ) • ((1 : QMat) + pauliZ)) p q =
        (1 / 2 : ℂ) * (sliceA_r3 ctx.ω.matrix (1 : QMat) p q + sliceA_r3 ctx.ω.matrix pauliZ p q) := by
      simp only [sliceA_r3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hLin, hS1, hSZ]; simp; ring
  have hSliceP1 : sliceA_r3 ctx.ω.matrix (Matrix.single (1 : Qubit) 1 (1 : ℂ)) = (1 / 4 : ℂ) • (1 : QMat) := by
    have hP1_eq : (Matrix.single (1 : Qubit) 1 (1 : ℂ) : QMat) = (1 / 2 : ℂ) • ((1 : QMat) - pauliZ) := by
      ext p q; rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
        norm_num [pauliZ]
    rw [hP1_eq]
    ext p q
    have hLin : sliceA_r3 ctx.ω.matrix ((1 / 2 : ℂ) • ((1 : QMat) - pauliZ)) p q =
        (1 / 2 : ℂ) * (sliceA_r3 ctx.ω.matrix (1 : QMat) p q - sliceA_r3 ctx.ω.matrix pauliZ p q) := by
      simp only [sliceA_r3, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hLin, hS1, hSZ]; simp; ring
  set W_next : WMat := localLiftA a * W
  have hWn_mem : W_next ∈ ctx.G := ctx.hG_mul _ ha _ hW
  have hWn_L : W_nextᴴ * W_next = 1 := (ctx.hG_unit _ hWn_mem).1
  have hWn_move : W_next * Wproj D * W_nextᴴ = Wproj U := by
    calc W_next * Wproj D * W_nextᴴ
        = localLiftA a * (W * Wproj D * Wᴴ) * (localLiftA a)ᴴ := by simp only [W_next, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftA a * localLiftA (Qproj S) * localLiftA aᴴ := by
            rw [hMove, wproj_eq_localLiftA, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      _ = Wproj U := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
              hPushU, ← wproj_eq_localLiftA]
  have hWn_decomp : W_next * Wproj D =
      (embedB (a * K₁) (U_B * Matrix.single (0 : Qubit) 0 (1 : ℂ)) +
       embedB (a * K₂) (U_B * Matrix.single (1 : Qubit) 1 (1 : ℂ))) * Wproj D := by
    calc W_next * Wproj D = localLiftA a * (W * Wproj D) := by simp only [W_next, Matrix.mul_assoc]
      _ = embedB a 1 * _ := by rw [localLiftA_eq_embedB, hDecomp]
      _ = _ := by simp only [← Matrix.mul_assoc, Matrix.mul_add, embedB_mul, Matrix.one_mul]
  have hDu_supp (u : M) (hu : u ∈ U) (i j : M) (hNot : i ∉ D ∨ j ∉ D) :
      compressedEffect ctx.ω.matrix W_next u i j = 0 := by
    have hSandU : Wproj U * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * Wproj U =
        ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      congr 1; ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
          by_cases hx : x = u
          · subst hx; by_cases hy : y = x
            · subst hy; simp [hu]
            · simp [Ne.symm hy]
          · simp [Ne.symm hx]
        · intro k _ hkx; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkx)]
        · simp
      · intro k _ hky; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hky]
      · simp
    have hSandD : W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next =
        Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D := by
      have hInter : W_nextᴴ * Wproj U = Wproj D * W_nextᴴ := by
        calc W_nextᴴ * Wproj U = W_nextᴴ * (W_next * Wproj D * W_nextᴴ) := by rw [← hWn_move]
          _ = Wproj D * W_nextᴴ := by simp only [← Matrix.mul_assoc, hWn_L, Matrix.one_mul]
      have hInter2 : Wproj U * W_next = W_next * Wproj D := by
        calc Wproj U * W_next = (W_next * Wproj D * W_nextᴴ) * W_next := by rw [← hWn_move]
          _ = W_next * Wproj D := by simp only [Matrix.mul_assoc, hWn_L, Matrix.mul_one]
      calc W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next
          = W_nextᴴ * (Wproj U * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * Wproj U) * W_next := by rw [hSandU]
        _ = (W_nextᴴ * Wproj U) * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (Wproj U * W_next) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hInter, hInter2]; simp only [Matrix.mul_assoc]
    simp only [compressedEffect]; rw [hSandD]
    apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro q _
    have hZero : (Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D) (q, i) (p, j) = 0 := by
      rcases hNot with hi | hj
      · rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
        · simp
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
        · simp
    rw [hZero, mul_zero]
  have hx1_notD : x₁ ∉ D := by
    intro hx1D
    have hEq : compOf H hH x₁ = c := (Finset.mem_filter.mp hx1D).2
    have hCard := congrArg Finset.card hE1.2.1
    rw [hEq, hc4, Finset.card_pair (fun h => hE1.1 (by rw [h]; exact hDiag y₁))] at hCard
    omega
  have hDu_diag (u : M) (hu : u ∈ U) (i j : M) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix W_next u i j = 0 := by
    obtain ⟨d_r, c_r, hEq⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W_next hWn_mem u
    have hxy1 : x₁ ≠ y₁ := fun h => hE1.1 (by rw [h]; exact hDiag y₁)
    have hAt := congrFun (congrFun hEq x₁) y₁
    rw [hDu_supp u hu x₁ y₁ (Or.inl hx1_notD)] at hAt
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy1, zero_add, Matrix.smul_apply, smul_eq_mul] at hAt
    have hcr0 : (c_r : ℂ) = 0 := (mul_eq_zero.mp hAt.symm).resolve_right hE1.1
    have hAtij := congrFun (congrFun hEq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul,
      hcr0, zero_mul] at hAtij
    exact hAtij
  intro u hu
  have hTrZero : (Kc * compressedEffect ctx.ω.matrix W_next u).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    apply Finset.sum_eq_zero; intro i _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [show Kc i i = 0 from Hnorm_diag_zero H hDiag κ₀ D i, zero_mul]
    · intro j _ hji; rw [hDu_diag u hu j i hji, mul_zero]
    · simp
  let Kof (k : Qubit) : Gate := if k = 0 then K₁ else K₂
  have hKL (k : Qubit) : (Kof k)ᴴ * Kof k = 1 := by rcases qubit_cases k with rfl | rfl; exact hK₁_L; exact hK₂_L
  have hKZ (k : Qubit) : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ = ε₁ • ((1 : QMat) ⊗ₖ Ks) := by
    rcases qubit_cases k with rfl | rfl; exact hZ₁; exact hZ₂
  have hKH (k : Qubit) : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
    rcases qubit_cases k with rfl | rfl; exact hH₁; exact hH₂
  have hTrK (k : Qubit) : (((1 : QMat) ⊗ₖ Kc) *
      ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace =
      ε₂ * (F'.DK e3Vec u : ℂ) := by
    calc (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace
        = ((((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)))) * (a * Kof k)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((a * Kof k) * (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ε₂ • ((1 : QMat) ⊗ₖ B₀)) * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))).trace := by
            have h1 : (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ = ε₂ • ((1 : QMat) ⊗ₖ B₀) := by
              calc (a * Kof k) * ((1 : QMat) ⊗ₖ Kc) * (a * Kof k)ᴴ
                  = a * (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) * aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = ε₂ • (a * (pauliZ ⊗ₖ mediatorSupportProj S) * aᴴ) := by rw [hKH k, Matrix.mul_smul, Matrix.smul_mul]
                _ = ε₂ • ((1 : QMat) ⊗ₖ B₀) := by rw [hZ_B0]
            rw [h1]
      _ = ε₂ * (2 * B₀ u u) := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
              Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
            have hTrB : (B₀ * Matrix.single u u (1 : ℂ)).trace = B₀ u u := by
              rw [Matrix.trace, Finset.sum_eq_single u]
              · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single u]
                · simp
                · intro m _ hmu; simp [Ne.symm hmu]
                · simp
              · intro m _ hmu; rw [Matrix.diag_apply, Matrix.mul_apply]
                exact Finset.sum_eq_zero (fun t _ => by simp [Ne.symm hmu])
              · simp
            rw [hTrB]; norm_num
      _ = ε₂ * (F'.DK e3Vec u : ℂ) := by
            have hB0_uu : B₀ u u = (1 / 2 : ℂ) * (F'.DK e3Vec u : ℂ) := by
              simp only [B₀, Matrix.smul_apply, smul_eq_mul]
              rw [Matrix.mul_apply, Finset.sum_eq_single u]
              · rw [Matrix.mul_apply, Finset.sum_eq_single u]
                · simp [mediatorSupportProj, hu, hDiag]
                · intro m _ hmu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hmu)]
                · simp
              · intro m _ hmu; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmu]
              · simp
            rw [hB0_uu]; ring
  have hDu_at (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
      compressedEffect ctx.ω.matrix W_next u i j =
        (1 / 4 : ℂ) *
          (((a * K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₁)) (0, i) (0, j) +
           ((a * K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₁)) (1, i) (1, j)) +
        (1 / 4 : ℂ) *
          (((a * K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₂)) (0, i) (0, j) +
           ((a * K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₂)) (1, i) (1, j)) := by
    let P0 : QMat := Matrix.single (0 : Qubit) 0 (1 : ℂ)
    let P1 : QMat := Matrix.single (1 : Qubit) 1 (1 : ℂ)
    let Eu : Gate := (1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)
    have hP0_h : P0ᴴ = P0 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P0]
    have hP1_h : P1ᴴ = P1 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P1]
    have hP00 : P0 * P0 = P0 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two]
    have hP11 : P1 * P1 = P1 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two]
    have hP01 : P0 * P1 = 0 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P0, P1, Matrix.mul_apply, Fin.sum_univ_two]
    have hP10 : P1 * P0 = 0 := by ext x y; rcases qubit_cases x with rfl | rfl <;> rcases qubit_cases y with rfl | rfl <;> simp [P0, P1, Matrix.mul_apply, Fin.sum_univ_two]
    have hW_adj : Wproj D * W_nextᴴ = Wproj D * (embedB (a * K₁)ᴴ (P0 * U_Bᴴ) + embedB (a * K₂)ᴴ (P1 * U_Bᴴ)) := by
      have h := congrArg Matrix.conjTranspose hWn_decomp
      change (W_next * Wproj D)ᴴ = ((embedB (a * K₁) (U_B * P0) + embedB (a * K₂) (U_B * P1)) * Wproj D)ᴴ at h
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, wproj_herm_local,
        embedB_conjTranspose, hP0_h, hP1_h] using h
    have hEu : (1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ) = embedB Eu 1 := by
      ext ⟨⟨a1, b1⟩, x⟩ ⟨⟨a2, b2⟩, y⟩
      simp only [embedB, Eu, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
    have hMid : Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D =
        Wproj D * (embedB ((a * K₁)ᴴ * Eu * (a * K₁)) P0 + embedB ((a * K₂)ᴴ * Eu * (a * K₂)) P1) * Wproj D := by
      have hWn_d2 : W_next * Wproj D = (embedB (a * K₁) (U_B * P0) + embedB (a * K₂) (U_B * P1)) * Wproj D := hWn_decomp
      calc Wproj D * (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) * Wproj D
          = (Wproj D * W_nextᴴ) * embedB Eu 1 * (W_next * Wproj D) := by rw [← hEu]; simp only [Matrix.mul_assoc]
        _ = Wproj D * ((embedB (a * K₁)ᴴ (P0 * U_Bᴴ) + embedB (a * K₂)ᴴ (P1 * U_Bᴴ)) * embedB Eu 1 *
              (embedB (a * K₁) (U_B * P0) + embedB (a * K₂) (U_B * P1))) * Wproj D := by
              rw [hW_adj, hWn_d2]; simp only [Matrix.mul_assoc]
        _ = _ := by
              have hZ0 (X : Gate) : embedB X (0 : QMat) = 0 := by ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [embedB]
              simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul, Matrix.mul_one, Matrix.mul_assoc,
                ← Matrix.mul_assoc U_Bᴴ U_B, hUB_L, Matrix.one_mul, hP00, hP11, hP01, hP10, hZ0, add_zero, zero_add]
    have hAt (p q : Path) : (W_nextᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W_next) (q, i) (p, j) =
        (embedB ((a * K₁)ᴴ * Eu * (a * K₁)) P0 + embedB ((a * K₂)ᴴ * Eu * (a * K₂)) P1) (q, i) (p, j) := by
      have hS := congrFun (congrFun hMid (q, i)) (p, j)
      have hStrip (X : WMat) : (Wproj D * X * Wproj D) (q, i) (p, j) = X (q, i) (p, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single j]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single i]
              · simp [mediatorSupportProj, hi, hj, Matrix.kroneckerMap_apply]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro r _ hrq; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)])
            · simp
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro r _ hrp; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp])
        · simp
      rw [hStrip, hStrip] at hS; exact hS
    simp only [compressedEffect, hAt, Fintype.sum_prod_type, Matrix.add_apply, embedB]
    have hSp (X : Gate) (Q : QMat) (hQ : sliceA_r3 ctx.ω.matrix Q = (1 / 4 : ℂ) • (1 : QMat)) :
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
          ctx.ω.matrix (a1, b1) (a2, b2) * (X (a2, i) (a1, j) * Q b2 b1)) =
        (1 / 4 : ℂ) * (X (0, i) (0, j) + X (1, i) (1, j)) := by
      have hRe : (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
          ctx.ω.matrix (a1, b1) (a2, b2) * (X (a2, i) (a1, j) * Q b2 b1)) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, sliceA_r3 ctx.ω.matrix Q a1 a2 * X (a2, i) (a1, j) := by
        simp only [sliceA_r3, Fin.sum_univ_two]; ring
      rw [hRe, hQ]; simp [Fin.sum_univ_two]; ring
    have hSplitSum : (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
        ctx.ω.matrix (a1, b1) (a2, b2) *
          (((a * K₁)ᴴ * Eu * (a * K₁)) (a2, i) (a1, j) * P0 b2 b1 +
           ((a * K₂)ᴴ * Eu * (a * K₂)) (a2, i) (a1, j) * P1 b2 b1)) =
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
          ctx.ω.matrix (a1, b1) (a2, b2) * (((a * K₁)ᴴ * Eu * (a * K₁)) (a2, i) (a1, j) * P0 b2 b1)) +
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
          ctx.ω.matrix (a1, b1) (a2, b2) * (((a * K₂)ᴴ * Eu * (a * K₂)) (a2, i) (a1, j) * P1 b2 b1)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hSplitSum, hSp _ P0 hSliceP0, hSp _ P1 hSliceP1]
  have hTr_split (k : Qubit) :
      ∑ i ∈ D, ∑ j ∈ D, Kc i j *
        (((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (0, j) (0, i) +
         ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (1, j) (1, i)) =
      (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))).trace := by
    symm; rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ D)]
    · apply Finset.sum_congr rfl; intro i _
      have h1 (r : Qubit) : (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))) (r, i) (r, i) =
          ∑ j ∈ D, Kc i j * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k)) (r, j) (r, i) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, ← Finset.sum_subset (Finset.subset_univ D)]
        · apply Finset.sum_congr rfl; intro j _; simp [Matrix.kroneckerMap_apply]
        · intro j _ hj; simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hj]
        · intro q _ hqr; exact Finset.sum_eq_zero (fun j _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
        · simp
      rw [Matrix.diag_apply, Matrix.diag_apply, h1 0, h1 1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    · intro i _ hi
      have h0 (r : Qubit) : (((1 : QMat) ⊗ₖ Kc) * ((a * Kof k)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * Kof k))) (r, i) (r, i) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        exact Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun j _ => by simp [Kc, Hnorm, Matrix.kroneckerMap_apply, hi]))
      simp only [Matrix.diag_apply, h0 0, h0 1, add_zero]
  have hTrVal : (Kc * compressedEffect ctx.ω.matrix W_next u).trace = (1 / 2 : ℂ) * ε₂ * (F'.DK e3Vec u : ℂ) := by
    calc (Kc * compressedEffect ctx.ω.matrix W_next u).trace
        = ∑ i ∈ D, ∑ j ∈ D, Kc i j * compressedEffect ctx.ω.matrix W_next u j i := by
            rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ D)]
            · apply Finset.sum_congr rfl; intro i _
              rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D)]
              intro j _ hj; simp [Kc, Hnorm, hj]
            · intro i _ hi; rw [Matrix.diag_apply, Matrix.mul_apply]
              exact Finset.sum_eq_zero (fun j _ => by simp [Kc, Hnorm, hi])
      _ = (1 / 4 : ℂ) * (((1 : QMat) ⊗ₖ Kc) * ((a * K₁)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₁))).trace +
          (1 / 4 : ℂ) * (((1 : QMat) ⊗ₖ Kc) * ((a * K₂)ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * (a * K₂))).trace := by
            have hS0 := hTr_split 0; have hS1' := hTr_split 1
            simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hS0 hS1'
            rw [← hS0, ← hS1', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i hi
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j hj
            rw [hDu_at j i hj hi]; ring
      _ = (1 / 4 : ℂ) * (ε₂ * (F'.DK e3Vec u : ℂ)) + (1 / 4 : ℂ) * (ε₂ * (F'.DK e3Vec u : ℂ)) := by
            have hT0 := hTrK 0; have hT1 := hTrK 1
            simp only [Kof, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at hT0 hT1
            rw [hT0, hT1]
      _ = (1 / 2 : ℂ) * ε₂ * (F'.DK e3Vec u : ℂ) := by ring
  rw [hTrVal] at hTrZero
  have hNe0 : (1 / 2 : ℂ) * ε₂ ≠ 0 := mul_ne_zero (by norm_num) (by rcases hε₂ with h | h <;> simp [h])
  exact_mod_cast (mul_eq_zero.mp hTrZero).resolve_left hNe0

end SixBirdsQGGR.Verdict.G16Cell2BRigidityDev

