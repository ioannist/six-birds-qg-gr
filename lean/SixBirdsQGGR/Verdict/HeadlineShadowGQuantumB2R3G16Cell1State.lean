import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Core

/-!
# Unified Tilted-B Prefix State & Theorem A (`P₀ = P₁`) for Whole-Cell `G16_C1_TILTED_B_V2`

Provides:
1. `TiltedWordState`: unified prefix induction invariant covering BOTH Branch 1 (`K₁ = K₂`, arbitrary
   `U_B`) and Branch 2 (`U_B` permuting `{P₁, P₂}`, arbitrary `K₁, K₂`).
2. Exact forward population (`tiltedWordState_pop_fwd`), adjoint population (`tiltedWordState_pop_adj`),
   and Site-B spectral matter (`tiltedWordState_mat_obs`) readout formulas on `compSet H hH c`.
3. `tiltedWordState_swappedFalse_rel_comm`: when `swapped = false` and `Y₁ 1 0 ≠ 0`, proves that
   the diagonal Site-A blocks `M_{k, r}` of `K_k` differ on each `Hnorm`-eigenspace `V_±` only by
   unit complex scalars!
4. **Theorem A (`r3_g16_tilted_matching_P0_eq_P1`):** For any `TiltedWordState` on a weight-`w`
   matching `S = E₁ ∪ E₂` and any G16 Alice gate `a`, proves `∃ U : Finset M, a * Qproj S * aᴴ = Qproj U`!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell1Dev

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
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
open HeadlineShadowGQuantumB2R3G16Cell1Close

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private diag_comm_H_const_on_compSet inL_comm_H_eq_linear Hnorm_isHermitian Hnorm_diag_zero
  Hnorm_mul_proj_right proj_mul_Hnorm_left r3_g16_comp_eigenvector_support_ge_three
  r3_g16_tiltedB_slice_decomp r3_g16_matching_P0_P1_scalar_compression
  phaseUniform_bob_wproj_factor g16_matching_pullback_B0_eq_B1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair Matching g16_image_shape g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private exists_two_neighbors_in_large_component compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private e1Vec e3Vec pauliVec_e3 herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
open private phasePermMat phasePermMat_unitary graphAdj_elim compressedEffect_of_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose
open private tiltedB_P2_mul_P1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ### Part 1: Unified Prefix State `TiltedWordState` & Readout Formulas -/

/-- Unified prefix induction invariant covering BOTH Branch 1 (`K₁ = K₂`) and Branch 2
(`U_B` permuting `{P₁, P₂}`) across arbitrary words in `G16_C1_TILTED_B_V2`. -/
structure TiltedWordState
    (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) (r0 : M) (κ₀ : ℝ)
    {σ : QMat} (sp : TiltedBSpectral σ) (W : WMat) (S : Finset M) where
  hGood : Good4 H hH (largeWeight H hH c r0) S
  hMove : W * Wproj (compSet H hH c) * Wᴴ = Wproj S
  K₁ : Gate
  K₂ : Gate
  U_B : QMat
  hK₁_L : K₁ᴴ * K₁ = 1
  hK₂_L : K₂ᴴ * K₂ = 1
  hUB_L : U_Bᴴ * U_B = 1
  hDecomp : W * Wproj (compSet H hH c) =
    (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) * Wproj (compSet H hH c)
  hK₁_move : K₁ * Qproj (compSet H hH c) * K₁ᴴ = Qproj S
  hK₂_move : K₂ * Qproj (compSet H hH c) * K₂ᴴ = Qproj S
  swapped : Bool
  ε₁ : ℂ
  ε₂ : ℂ
  hε₁ : ε₁ = 1 ∨ ε₁ = -1
  hε₂ : ε₂ = 1 ∨ ε₂ = -1
  hZ_conj :
    if swapped then
      K₁ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₁ᴴ =
        ε₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) ∧
      K₂ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₂ᴴ =
        ε₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S)
    else
      K₁ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₁ᴴ =
        ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S) ∧
      K₂ * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * K₂ᴴ =
        ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S)
  hH_conj :
    if swapped then
      K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₁ᴴ =
        ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S) ∧
      K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₂ᴴ =
        ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S)
    else
      K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₁ᴴ =
        ε₂ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) ∧
      K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * K₂ᴴ =
        ε₂ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S)
  hMode : (K₁ = K₂) ∨
    ((U_B * sp.P₁ * U_Bᴴ = sp.P₁ ∧ U_B * sp.P₂ * U_Bᴴ = sp.P₂) ∨
     (U_B * sp.P₁ * U_Bᴴ = sp.P₂ ∧ U_B * sp.P₂ * U_Bᴴ = sp.P₁))

omit [Nonempty B] in
lemma mediatorSupportProj_mul_self (S : Finset M) :
    mediatorSupportProj S * mediatorSupportProj S = mediatorSupportProj S := by
  ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

omit [Nonempty B] in
lemma qproj_mul_self (S : Finset M) : Qproj S * Qproj S = Qproj S := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj_mul_self]

omit [Nonempty B] in
lemma wproj_mul_self_local (S : Finset M) : Wproj S * Wproj S = Wproj S := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj_mul_self]

omit [Fintype B] [Nonempty B] in
lemma qproj_herm (S : Finset M) : (Qproj S)ᴴ = Qproj S := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mediatorSupportProj, Matrix.diagonal_apply]
  by_cases hrs : r = s <;> by_cases hij : i = j <;> simp [hrs, hij, Ne.symm]

omit [Fintype B] [Nonempty B] in
lemma wproj_herm_local (S : Finset M) : (Wproj S)ᴴ = Wproj S := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mediatorSupportProj, Matrix.diagonal_apply]
  by_cases hpq : p = q <;> by_cases hij : i = j <;> simp [hpq, hij, Ne.symm]

omit [Nonempty B] in
/-- For any `W` with `W * Wproj D = (embedB K₁ (U_B * P₁) + embedB K₂ (U_B * P₂)) * Wproj D`,
the forward population effect `compressedEffect ω W u i j` at `i, j ∈ D` splits cleanly along
`sp.P₁` and `sp.P₂` (`U_B` cancels identically!). -/
lemma tiltedWordState_pop_fwd_general
    (ω : PMat) (D : Finset M) {σ : QMat} (sp : TiltedBSpectral σ)
    (W : WMat) (K₁ K₂ : Gate) (U_B : QMat) (hUB_L : U_Bᴴ * U_B = 1)
    (hDecomp : W * Wproj D = (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) * Wproj D)
    (u i j : M) (hi : i ∈ D) (hj : j ∈ D) :
    compressedEffect ω W u i j =
      (∑ a₁ : Qubit, ∑ a₂ : Qubit,
        sliceA_r3 ω sp.P₁ a₁ a₂ * (K₁ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * K₁) (a₂, i) (a₁, j)) +
      (∑ a₁ : Qubit, ∑ a₂ : Qubit,
        sliceA_r3 ω sp.P₂ a₁ a₂ * (K₂ᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * K₂) (a₂, i) (a₁, j)) := by
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  let Eu : Gate := (1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)
  have hMid : Wproj D * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) * Wproj D =
      Wproj D * (embedB (K₁ᴴ * Eu * K₁) sp.P₁ + embedB (K₂ᴴ * Eu * K₂) sp.P₂) * Wproj D := by
    have hD_adj : Wproj D * Wᴴ = Wproj D * (embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) := by
      have h := congrArg Matrix.conjTranspose hDecomp
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, wproj_herm_local,
        embedB_conjTranspose, sp.hP₁_herm.eq, sp.hP₂_herm.eq] at h
      exact h
    calc Wproj D * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) * Wproj D
        = (Wproj D * Wᴴ) * embedB Eu 1 * (W * Wproj D) := by
            rw [single_eq_embedB u]; simp only [Eu, Matrix.mul_assoc]
      _ = Wproj D * ((embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) * embedB Eu 1 *
            (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂))) * Wproj D := by
            rw [hD_adj, hDecomp]; simp only [Matrix.mul_assoc]
      _ = Wproj D * (embedB (K₁ᴴ * Eu * K₁) sp.P₁ + embedB (K₂ᴴ * Eu * K₂) sp.P₂) * Wproj D := by
            congr 2
            simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul, Matrix.mul_one]
            have h11 : sp.P₁ * U_Bᴴ * (U_B * sp.P₁) = sp.P₁ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Bᴴ U_B, hUB_L, Matrix.one_mul, sp.hP₁_sq]
            have h12 : sp.P₁ * U_Bᴴ * (U_B * sp.P₂) = 0 := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Bᴴ U_B, hUB_L, Matrix.one_mul, sp.hP_orth]
            have h21 : sp.P₂ * U_Bᴴ * (U_B * sp.P₁) = 0 := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Bᴴ U_B, hUB_L, Matrix.one_mul, hP21]
            have h22 : sp.P₂ * U_Bᴴ * (U_B * sp.P₂) = sp.P₂ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Bᴴ U_B, hUB_L, Matrix.one_mul, sp.hP₂_sq]
            rw [h11, h12, h21, h22, embedB_zero_right, embedB_zero_right, add_zero, zero_add]
  have hEntry (q p : Path) :
      (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) (q, i) (p, j) =
        embedB (K₁ᴴ * Eu * K₁) sp.P₁ (q, i) (p, j) + embedB (K₂ᴴ * Eu * K₂) sp.P₂ (q, i) (p, j) := by
    have hSand (A : WMat) : (Wproj D * A * Wproj D) (q, i) (p, j) = A (q, i) (p, j) := by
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
    have h := congrFun (congrFun hMid (q, i)) (p, j)
    rw [hSand, hSand, Matrix.add_apply] at h
    exact h
  simp only [compressedEffect]
  calc ∑ p : Path, ∑ q : Path, ω p q * (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * W) (q, i) (p, j)
      = (∑ p : Path, ∑ q : Path, ω p q * embedB (K₁ᴴ * Eu * K₁) sp.P₁ (q, i) (p, j)) +
        (∑ p : Path, ∑ q : Path, ω p q * embedB (K₂ᴴ * Eu * K₂) sp.P₂ (q, i) (p, j)) := by
          simp_rw [hEntry, mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [contract_embedB, contract_embedB]

omit [Nonempty B] in
/-- Adjoint population effect `compressedEffect ω Wᴴ m i j` for `m ∈ D` splits along
`U_B * sp.P₁ * U_Bᴴ` and `U_B * sp.P₂ * U_Bᴴ`! -/
lemma tiltedWordState_pop_adj_general
    (ω : PMat) (D : Finset M) {σ : QMat} (sp : TiltedBSpectral σ)
    (W : WMat) (K₁ K₂ : Gate) (U_B : QMat)
    (hDecomp : W * Wproj D = (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) * Wproj D)
    (m : M) (hm : m ∈ D) (i j : M) :
    compressedEffect ω Wᴴ m i j =
      (∑ a₁ : Qubit, ∑ a₂ : Qubit,
        sliceA_r3 ω (U_B * sp.P₁ * U_Bᴴ) a₁ a₂ * (K₁ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K₁ᴴ) (a₂, i) (a₁, j)) +
      (∑ a₁ : Qubit, ∑ a₂ : Qubit,
        sliceA_r3 ω (U_B * sp.P₂ * U_Bᴴ) a₁ a₂ * (K₂ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K₂ᴴ) (a₂, i) (a₁, j)) := by
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  let Em : Gate := (1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)
  have hSandEm : Wproj D * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj D =
      ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1; ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.single_apply]
        by_cases ha : a = m
        · subst ha; by_cases hb : b = a
          · subst hb; simp [hm]
          · simp [Ne.symm hb]
        · simp [Ne.symm ha]
      · intro k _ hka; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hka)]
      · simp
    · intro k _ hkb; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkb]
    · simp
  have hMid : W * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wᴴ =
      embedB (K₁ * Em * K₁ᴴ) (U_B * sp.P₁ * U_Bᴴ) + embedB (K₂ * Em * K₂ᴴ) (U_B * sp.P₂ * U_Bᴴ) := by
    have hD_adj : Wproj D * Wᴴ = Wproj D * (embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) := by
      have h := congrArg Matrix.conjTranspose hDecomp
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, wproj_herm_local,
        embedB_conjTranspose, sp.hP₁_herm.eq, sp.hP₂_herm.eq] at h
      exact h
    calc W * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wᴴ
        = (W * Wproj D) * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (Wproj D * Wᴴ) := by
            conv_lhs => rw [← hSandEm]
            simp only [Matrix.mul_assoc]
      _ = (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) *
            (Wproj D * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj D) *
            (embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) := by
            rw [hDecomp, hD_adj]; simp only [Matrix.mul_assoc]
      _ = (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) * embedB Em 1 *
            (embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) := by
            rw [hSandEm, single_eq_embedB m]
      _ = _ := by
            simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul, Matrix.mul_one]
            have h11 : U_B * sp.P₁ * (sp.P₁ * U_Bᴴ) = U_B * sp.P₁ * U_Bᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₁ sp.P₁, sp.hP₁_sq]
            have h12 : U_B * sp.P₁ * (sp.P₂ * U_Bᴴ) = 0 := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₁ sp.P₂, sp.hP_orth, Matrix.zero_mul, Matrix.mul_zero]
            have h21 : U_B * sp.P₂ * (sp.P₁ * U_Bᴴ) = 0 := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₂ sp.P₁, hP21, Matrix.zero_mul, Matrix.mul_zero]
            have h22 : U_B * sp.P₂ * (sp.P₂ * U_Bᴴ) = U_B * sp.P₂ * U_Bᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₂ sp.P₂, sp.hP₂_sq]
            rw [h11, h12, h21, h22, embedB_zero_right, embedB_zero_right, add_zero, zero_add]
  simp only [compressedEffect, Matrix.conjTranspose_conjTranspose, hMid, Matrix.add_apply]
  calc ∑ p : Path, ∑ q : Path, ω p q * (embedB (K₁ * Em * K₁ᴴ) (U_B * sp.P₁ * U_Bᴴ) (q, i) (p, j) +
          embedB (K₂ * Em * K₂ᴴ) (U_B * sp.P₂ * U_Bᴴ) (q, i) (p, j))
      = (∑ p : Path, ∑ q : Path, ω p q * embedB (K₁ * Em * K₁ᴴ) (U_B * sp.P₁ * U_Bᴴ) (q, i) (p, j)) +
        (∑ p : Path, ∑ q : Path, ω p q * embedB (K₂ * Em * K₂ᴴ) (U_B * sp.P₂ * U_Bᴴ) (q, i) (p, j)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [contract_embedB, contract_embedB]

omit [Nonempty B] in
/-- Matter observable readout on `D`: for `O_B = U_B * R * U_Bᴴ` with `R ∈ {P₁, P₂, E₁₂}`,
only the matching `(k₁, k₂)` cross-block survives! -/
lemma tiltedWordState_mat_obs_general
    (ω : PMat) (D : Finset M) {σ : QMat} (sp : TiltedBSpectral σ)
    (W : WMat) (K₁ K₂ : Gate) (U_B : QMat) (hUB_L : U_Bᴴ * U_B = 1)
    (hDecomp : W * Wproj D = (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂)) * Wproj D)
    (O_A R : QMat) (k₁ k₂ : Qubit)
    (hSel : (k₁ = 0 ∧ k₂ = 0 ∧ R = sp.P₁) ∨ (k₁ = 1 ∧ k₂ = 1 ∧ R = sp.P₂) ∨ (k₁ = 0 ∧ k₂ = 1 ∧ R = sp.E₁₂))
    (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
    (∑ p : Path, ∑ q : Path, ω p q *
      (Wᴴ * ((O_A ⊗ₖ (U_B * R * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j)) =
      ∑ a₁ : Qubit, ∑ a₂ : Qubit,
        sliceA_r3 ω R a₁ a₂ *
          ((if k₁ = 0 then K₁ else K₂)ᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * (if k₂ = 0 then K₁ else K₂)) (a₂, i) (a₁, j) := by
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  let OA1 : Gate := O_A ⊗ₖ (1 : CMatrix M M)
  have hMid : Wproj D * (Wᴴ * ((O_A ⊗ₖ (U_B * R * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D =
      Wproj D * embedB ((if k₁ = 0 then K₁ else K₂)ᴴ * OA1 * (if k₂ = 0 then K₁ else K₂)) R * Wproj D := by
    have hD_adj : Wproj D * Wᴴ = Wproj D * (embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) := by
      have h := congrArg Matrix.conjTranspose hDecomp
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, wproj_herm_local,
        embedB_conjTranspose, sp.hP₁_herm.eq, sp.hP₂_herm.eq] at h
      exact h
    calc Wproj D * (Wᴴ * ((O_A ⊗ₖ (U_B * R * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W) * Wproj D
        = (Wproj D * Wᴴ) * embedB OA1 (U_B * R * U_Bᴴ) * (W * Wproj D) := by
            rw [observable_eq_embedB O_A (U_B * R * U_Bᴴ)]; simp only [OA1, Matrix.mul_assoc]
      _ = Wproj D * ((embedB K₁ᴴ (sp.P₁ * U_Bᴴ) + embedB K₂ᴴ (sp.P₂ * U_Bᴴ)) * embedB OA1 (U_B * R * U_Bᴴ) *
            (embedB K₁ (U_B * sp.P₁) + embedB K₂ (U_B * sp.P₂))) * Wproj D := by
            rw [hD_adj, hDecomp]; simp only [Matrix.mul_assoc]
      _ = Wproj D * embedB ((if k₁ = 0 then K₁ else K₂)ᴴ * OA1 * (if k₂ = 0 then K₁ else K₂)) R * Wproj D := by
            congr 2
            simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul]
            have hSimpl (P_l P_r : QMat) : P_l * U_Bᴴ * (U_B * R * U_Bᴴ) * (U_B * P_r) = P_l * R * P_r := by
              calc P_l * U_Bᴴ * (U_B * R * U_Bᴴ) * (U_B * P_r)
                  = P_l * ((U_Bᴴ * U_B) * R * (U_Bᴴ * U_B)) * P_r := by simp only [Matrix.mul_assoc]
                _ = P_l * R * P_r := by rw [hUB_L, Matrix.one_mul, Matrix.mul_one]
            rw [hSimpl sp.P₁ sp.P₁, hSimpl sp.P₁ sp.P₂, hSimpl sp.P₂ sp.P₁, hSimpl sp.P₂ sp.P₂]
            rcases hSel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · simp only [sp.hP₁_sq, sp.hP_orth, hP21, Matrix.zero_mul,
                embedB_zero_right, add_zero, if_true]
            · simp only [sp.hP₂_sq, sp.hP_orth, hP21, Matrix.zero_mul,
                embedB_zero_right, add_zero, zero_add, show (1 : Qubit) ≠ 0 by decide, if_false]
            · have h11 : sp.P₁ * sp.E₁₂ * sp.P₁ = 0 := by
                rw [sp.hE_left, ← sp.hE_right, Matrix.mul_assoc, hP21, Matrix.mul_zero]
              have h12 : sp.P₁ * sp.E₁₂ * sp.P₂ = sp.E₁₂ := by rw [sp.hE_left, sp.hE_right]
              have h21 : sp.P₂ * sp.E₁₂ * sp.P₁ = 0 := by
                rw [← sp.hE_left, ← Matrix.mul_assoc, hP21, Matrix.zero_mul, Matrix.zero_mul]
              have h22 : sp.P₂ * sp.E₁₂ * sp.P₂ = 0 := by
                rw [← sp.hE_left, ← Matrix.mul_assoc, hP21, Matrix.zero_mul, Matrix.zero_mul]
              rw [h11, h12, h21, h22]
              simp only [embedB_zero_right, add_zero, zero_add, if_true, show (1 : Qubit) ≠ 0 by decide, if_false]
  have hEntry (q p : Path) :
      (Wᴴ * ((O_A ⊗ₖ (U_B * R * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j) =
        embedB ((if k₁ = 0 then K₁ else K₂)ᴴ * OA1 * (if k₂ = 0 then K₁ else K₂)) R (q, i) (p, j) := by
    have hSand (A : WMat) : (Wproj D * A * Wproj D) (q, i) (p, j) = A (q, i) (p, j) := by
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
    have h := congrFun (congrFun hMid (q, i)) (p, j)
    rw [hSand, hSand] at h
    exact h
  simp_rw [hEntry]
  exact contract_embedB ω _ R i j

/-! ### Part 2: `swapped = false` Block Decomposition & `Y₁ 1 0 ≠ 0` Rigidity -/

/-- Input Site-A qubit index mapped to output qubit `r` under `K * (Z_A ⊗ P_c) * Kᴴ = ε₁ • (Z_A ⊗ P_S)`. -/
def inQubit (ε₁ : ℂ) (r : Qubit) : Qubit :=
  if ε₁ = 1 then r else if r = 0 then 1 else 0

lemma inQubit_invol (ε₁ : ℂ) (r : Qubit) : inQubit ε₁ (inQubit ε₁ r) = r := by
  dsimp only [inQubit]; split_ifs <;> rcases qubit_cases r with rfl | rfl <;> simp_all

lemma inQubit_ne_iff (ε₁ : ℂ) (r s : Qubit) : inQubit ε₁ r = inQubit ε₁ s ↔ r = s := by
  constructor
  · intro h; have := congrArg (inQubit ε₁) h; rwa [inQubit_invol, inQubit_invol] at this
  · intro h; rw [h]

lemma pauliZ_inQubit (ε₁ : ℂ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (r : Qubit) :
    pauliZ (inQubit ε₁ r) (inQubit ε₁ r) = ε₁ * pauliZ r r := by
  have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
  rcases hε₁ with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
    simp [inQubit, pauliZ, hNeg]

omit [Nonempty B] in
/-- When `swapped = false`, `K * (pauliZ ⊗ P_c) * Kᴴ = ε₁ • (pauliZ ⊗ P_S)` forces `K * Qproj c`
to have vanishing entries whenever the Site-A input qubit is not `inQubit ε₁ r`. -/
lemma swappedFalse_K_entry_zero
    {D S : Finset M} (K : Gate) (hKL : Kᴴ * K = 1) (hMove : K * Qproj D * Kᴴ = Qproj S)
    (ε₁ : ℂ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hZ : K * (pauliZ ⊗ₖ mediatorSupportProj D) * Kᴴ = ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S))
    (r s : Qubit) (hrs : s ≠ inQubit ε₁ r) (i j : M) (hj : j ∈ D) :
    K (r, i) (s, j) = 0 := by
  have hKR : K * Kᴴ = 1 := mul_eq_one_comm.mp hKL
  have hInter : (K * (pauliZ ⊗ₖ mediatorSupportProj D)) = (ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S)) * K := by
    calc K * (pauliZ ⊗ₖ mediatorSupportProj D)
        = (K * (pauliZ ⊗ₖ mediatorSupportProj D) * Kᴴ) * K := by simp only [Matrix.mul_assoc, hKL, Matrix.mul_one]
      _ = (ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S)) * K := by rw [hZ]
  have hInterP : K * Qproj D = Qproj S * K := by
    calc K * Qproj D = (K * Qproj D * Kᴴ) * K := by simp only [Matrix.mul_assoc, hKL, Matrix.mul_one]
      _ = Qproj S * K := by rw [hMove]
  have hiS : i ∉ S → K (r, i) (s, j) = 0 := by
    intro hi
    have h := congrFun (congrFun hInterP (r, i)) (s, j)
    have hL : (K * Qproj D) (r, i) (s, j) = K (r, i) (s, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
      · simp
    have hR : (Qproj S * K) (r, i) (s, j) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single i]
        · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
        · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
      · simp
    rw [hL, hR] at h; exact h
  by_cases hi : i ∈ S
  · have h := congrFun (congrFun hInter (r, i)) (s, j)
    have hL : (K * (pauliZ ⊗ₖ mediatorSupportProj D)) (r, i) (s, j) = pauliZ s s * K (r, i) (s, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]; ring
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
          rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
            simp [Matrix.kroneckerMap_apply, pauliZ] at hqs ⊢)
      · simp
    have hR : ((ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S)) * K) (r, i) (s, j) =
        (ε₁ * pauliZ r r) * K (r, i) (s, j) := by
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single i]
        · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]; ring
        · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
          rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            simp [Matrix.kroneckerMap_apply, pauliZ] at hqr ⊢)
      · simp
    rw [hL, hR, ← pauliZ_inQubit ε₁ hε₁ r] at h
    have hDiff : pauliZ s s - pauliZ (inQubit ε₁ r) (inQubit ε₁ r) ≠ 0 := by
      rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases (inQubit ε₁ r) with hq | hq <;>
        rw [hq] at hrs ⊢
      · exact absurd rfl hrs
      · norm_num [pauliZ]
      · norm_num [pauliZ]
      · exact absurd rfl hrs
    have hZero : (pauliZ s s - pauliZ (inQubit ε₁ r) (inQubit ε₁ r)) * K (r, i) (s, j) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hZero).resolve_left hDiff
  · exact hiS hi

/-- **Key `swapped = false`, `Y₁ 1 0 ≠ 0` Spectral Rigidity Lemma:**
When `st : TiltedWordState` has `st.swapped = false`, `Y₁ 1 0 ≠ 0`, and `S₁₂ ≠ 0` (`S₁₂ 0 0 = S₁₂ 1 1 = 0`),
for every `s_eig ∈ {1, -1}` (eigenspace `V_{s_eig}` of `Hnorm H κ₀ (compSet c)`):
1. The two Site-A diagonal blocks `M_{k, 0}` and `M_{k, 1}` of `K_k` differ on `V_{s_eig}` by a unit scalar `α_k`!
2. The `0`-blocks `M_{1, 0}` and `M_{2, 0}` differ on `V_{s_eig}` by a unit scalar `ζ` (`ζ * star ζ = 1`)! -/
lemma tiltedWordState_swappedFalse_rel_comm
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix))
    (hS12_ne : sliceA_r3 ctx.ω.matrix sp.E₁₂ ≠ 0)
    (hS12_00 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 0 0 = 0)
    (hS12_11 : sliceA_r3 ctx.ω.matrix sp.E₁₂ 1 1 = 0)
    (hY1_ne : sliceA_r3 ctx.ω.matrix sp.P₁ 1 0 ≠ 0)
    (W : WMat) (hW : W ∈ ctx.G) (S : Finset M)
    (st : TiltedWordState H hH c r0 κ₀ sp W S)
    (hSw : st.swapped = false) :
    let D := compSet H hH c
    let blk (k r : Qubit) : CMatrix M M := fun i j =>
      if i ∈ S ∧ j ∈ D then (if k = 0 then st.K₁ else st.K₂) (r, i) (inQubit st.ε₁ r, j) else 0
    (∀ k : Qubit, ∃ a₀ b₀ : ℂ, (blk k 0)ᴴ * blk k 1 = a₀ • mediatorSupportProj D + b₀ • Hnorm H κ₀ D) ∧
    (∃ a₀ b₀ : ℂ, (blk 0 0)ᴴ * blk 1 0 = a₀ • mediatorSupportProj D + b₀ • Hnorm H κ₀ D) := by
  dsimp only
  set D := compSet H hH c
  set Kc := Hnorm H κ₀ D
  set Ks := Hnorm H κ₀ S
  have hκ₀_ne : κ₀ ≠ 0 := by intro h0; rw [h0] at hκ₀_sq; norm_num at hκ₀_sq
  have hκ₀C : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₀_ne
  have hKc_sq : Kc * Kc = mediatorSupportProj D :=
    r3_g16_Hnorm_sq_good4 ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG κ₀ hκ₀_sq D
      (Or.inl ⟨c, hc, rfl⟩)
  have hDec := r3_g16_tiltedB_slice_decomp ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG sp
  dsimp only at hDec
  have hZ := st.hZ_conj; rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ
  have hHc := st.hH_conj; rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc
  let Kof (k : Qubit) : Gate := if k = 0 then st.K₁ else st.K₂
  have hKL (k : Qubit) : (Kof k)ᴴ * Kof k = 1 := by
    rcases qubit_cases k with rfl | rfl; exact st.hK₁_L; exact st.hK₂_L
  have hKR (k : Qubit) : Kof k * (Kof k)ᴴ = 1 := mul_eq_one_comm.mp (hKL k)
  have hKMove (k : Qubit) : Kof k * Qproj D * (Kof k)ᴴ = Qproj S := by
    rcases qubit_cases k with rfl | rfl; exact st.hK₁_move; exact st.hK₂_move
  have hKZ (k : Qubit) : Kof k * (pauliZ ⊗ₖ mediatorSupportProj D) * (Kof k)ᴴ =
      st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S) := by
    rcases qubit_cases k with rfl | rfl; exact hZ.1; exact hZ.2
  have hKH (k : Qubit) : Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ = st.ε₂ • ((1 : QMat) ⊗ₖ Ks) := by
    rcases qubit_cases k with rfl | rfl; exact hHc.1; exact hHc.2
  let blk (k r : Qubit) : CMatrix M M := fun i j =>
    if i ∈ S ∧ j ∈ D then Kof k (r, i) (inQubit st.ε₁ r, j) else 0
  have hK_off (k r s : Qubit) (hrs : s ≠ inQubit st.ε₁ r) (i j : M) (hj : j ∈ D) :
      Kof k (r, i) (s, j) = 0 :=
    swappedFalse_K_entry_zero (Kof k) (hKL k) (hKMove k) st.ε₁ st.hε₁ (hKZ k) r s hrs i j hj
  have hK_supp (k r s : Qubit) (i j : M) (hi : i ∉ S) (hj : j ∈ D) : Kof k (r, i) (s, j) = 0 := by
    have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
      calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
        _ = Qproj S * Kof k := by rw [hKMove k]
    have h := congrFun (congrFun hInterP (r, i)) (s, j)
    have hL : (Kof k * Qproj D) (r, i) (s, j) = Kof k (r, i) (s, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
        · intro m _ hmj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hmj]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
      · simp
    have hR : (Qproj S * Kof k) (r, i) (s, j) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single i]
        · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
        · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
      · simp
    rw [hL, hR] at h; exact h
  -- Unitarity & `Hnorm` intertwining of each block `blk k r`:
  have hBlk_unit (k r : Qubit) : (blk k r)ᴴ * blk k r = mediatorSupportProj D ∧
      blk k r * (blk k r)ᴴ = mediatorSupportProj S := by
    have hL : (blk k r)ᴴ * blk k r = mediatorSupportProj D := by
      ext i j
      by_cases hi : i ∈ D
      · by_cases hj : j ∈ D
        · have h := congrFun (congrFun (hKL k) (inQubit st.ε₁ r, i)) (inQubit st.ε₁ r, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r] at h
          · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
            rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
            have hEq : ∑ m : M, (blk k r)ᴴ i m * blk k r m j =
                ∑ m : M, (Kof k)ᴴ (inQubit st.ε₁ r, i) (r, m) * Kof k (r, m) (inQubit st.ε₁ r, j) := by
              apply Finset.sum_congr rfl; intro m _
              by_cases hm : m ∈ S
              · simp [blk, Matrix.conjTranspose_apply, hm, hi, hj]
              · simp [blk, Matrix.conjTranspose_apply, hm, hK_supp k r (inQubit st.ε₁ r) m j hm hj]
            rw [hEq, h]; by_cases hij : i = j
            · subst hij; simp [hi]
            · simp [hij]
          · intro q _ hqr; apply Finset.sum_eq_zero; intro m _
            have hNe : inQubit st.ε₁ r ≠ inQubit st.ε₁ q := fun heq => hqr ((inQubit_ne_iff st.ε₁ r q).mp heq).symm
            rw [hK_off k q (inQubit st.ε₁ r) hNe m j hj, mul_zero]
          · simp
        · rw [mediatorSupportProj, Matrix.diagonal_apply]
          have hij : i ≠ j := fun heq => hj (heq ▸ hi)
          rw [if_neg hij, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, hj])
      · rw [mediatorSupportProj, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_neg hi, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi])
        · rw [if_neg hij, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi])
    have hR : blk k r * (blk k r)ᴴ = mediatorSupportProj S := by
      have hK_from_S (i : M) (hi : i ∈ S) (j : M) (hj : j ∉ D) (q : Qubit) : Kof k (r, i) (q, j) = 0 := by
        have hInterP : Kof k * Qproj D = Qproj S * Kof k := by
          calc Kof k * Qproj D = (Kof k * Qproj D * (Kof k)ᴴ) * Kof k := by simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
            _ = Qproj S * Kof k := by rw [hKMove k]
        have h := congrFun (congrFun hInterP (r, i)) (q, j)
        have hL' : (Kof k * Qproj D) (r, i) (q, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single j]
            · simp [mediatorSupportProj, hj, Matrix.kroneckerMap_apply]
            · intro m _ hmj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hmj]
            · simp
          · intro p _ hpq; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
          · simp
        have hR' : (Qproj S * Kof k) (r, i) (q, j) = Kof k (r, i) (q, j) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single i]
            · simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
            · intro m _ hmi; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hmi)]
            · simp
          · intro p _ hpr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpr)])
          · simp
        rw [hL', hR'] at h; exact h.symm
      ext i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · have h := congrFun (congrFun (hKR k) (r, i)) (r, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (inQubit st.ε₁ r)] at h
          · simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
            rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
            have hEq : ∑ m : M, blk k r i m * (blk k r)ᴴ m j =
                ∑ m : M, Kof k (r, i) (inQubit st.ε₁ r, m) * (Kof k)ᴴ (inQubit st.ε₁ r, m) (r, j) := by
              apply Finset.sum_congr rfl; intro m _
              by_cases hm : m ∈ D
              · simp [blk, Matrix.conjTranspose_apply, hi, hj, hm]
              · simp [blk, Matrix.conjTranspose_apply, hm, hK_from_S i hi m hm (inQubit st.ε₁ r)]
            rw [hEq, h]; by_cases hij : i = j
            · subst hij; simp [hi]
            · simp [hij]
          · intro q _ hqr; apply Finset.sum_eq_zero; intro m _
            by_cases hm : m ∈ D
            · rw [hK_off k r q hqr i m hm, zero_mul]
            · rw [hK_from_S i hi m hm q, zero_mul]
          · simp
        · rw [mediatorSupportProj, Matrix.diagonal_apply]
          have hij : i ≠ j := fun heq => hj (heq ▸ hi)
          rw [if_neg hij, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hj])
      · rw [mediatorSupportProj, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_neg hi, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, hi])
        · rw [if_neg hij, Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [blk, hi])
    exact ⟨hL, hR⟩
  have hBlk_inter (k r : Qubit) : blk k r * Kc = st.ε₂ • (Ks * blk k r) := by
    have hInt : Kof k * ((1 : QMat) ⊗ₖ Kc) = (st.ε₂ • ((1 : QMat) ⊗ₖ Ks)) * Kof k := by
      calc Kof k * ((1 : QMat) ⊗ₖ Kc) = (Kof k * ((1 : QMat) ⊗ₖ Kc) * (Kof k)ᴴ) * Kof k := by
            simp only [Matrix.mul_assoc, hKL k, Matrix.mul_one]
        _ = (st.ε₂ • ((1 : QMat) ⊗ₖ Ks)) * Kof k := by rw [hKH k]
    ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ D
      · have h := congrFun (congrFun hInt (r, i)) (inQubit st.ε₁ r, j)
        have hLHS_h : (Kof k * ((1 : QMat) ⊗ₖ Kc)) (r, i) (inQubit st.ε₁ r, j) =
            ∑ m : M, Kof k (r, i) (inQubit st.ε₁ r, m) * Kc m j := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (inQubit st.ε₁ r)]
          · apply Finset.sum_congr rfl; intro m _; simp [Matrix.kroneckerMap_apply]
          · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
          · simp
        have hRHS_h : ((st.ε₂ • ((1 : QMat) ⊗ₖ Ks)) * Kof k) (r, i) (inQubit st.ε₁ r, j) =
            st.ε₂ * ∑ m : M, Ks i m * Kof k (r, m) (inQubit st.ε₁ r, j) := by
          rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
            Finset.sum_eq_single r]
          · congr 1; apply Finset.sum_congr rfl; intro m _; simp [Matrix.kroneckerMap_apply]
          · intro q _ hqr; exact Finset.sum_eq_zero (fun m _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
          · simp
        rw [hLHS_h, hRHS_h] at h
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have hL : ∑ m : M, blk k r i m * Kc m j = ∑ m : M, Kof k (r, i) (inQubit st.ε₁ r, m) * Kc m j := by
          apply Finset.sum_congr rfl; intro m _
          by_cases hm : m ∈ D
          · simp [blk, hi, hm]
          · simp [blk, Kc, Hnorm, hm]
        have hR : ∑ m : M, Ks i m * blk k r m j = ∑ m : M, Ks i m * Kof k (r, m) (inQubit st.ε₁ r, j) := by
          apply Finset.sum_congr rfl; intro m _
          by_cases hm : m ∈ S
          · simp [blk, hm, hj]
          · simp [blk, Ks, Hnorm, hm]
        rw [hL, hR]; exact h
      · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero (fun m _ => by simp [Kc, Hnorm, hj]),
            Finset.sum_eq_zero (fun m _ => by simp [blk, hj]), mul_zero]
    · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero (fun m _ => by simp [blk, hi]),
          Finset.sum_eq_zero (fun m _ => by simp [Ks, Hnorm, hi]), mul_zero]
  -- Helper: any `(k₁, r₁, k₂, r₂)` whose product `(blk k₁ r₁)ᴴ * blk k₂ r₂` is in `InStrictB2L H` on `D`
  -- equals `a₀ • P_D + b₀ • Kc`!
  have hProd_span (k₁ r₁ k₂ r₂ : Qubit) (R : QMat)
      (hSel : (k₁ = 0 ∧ k₂ = 0 ∧ R = sp.P₁) ∨ (k₁ = 1 ∧ k₂ = 1 ∧ R = sp.P₂) ∨ (k₁ = 0 ∧ k₂ = 1 ∧ R = sp.E₁₂))
      (hScalar : sliceA_r3 ctx.ω.matrix R (inQubit st.ε₁ r₂) (inQubit st.ε₁ r₁) ≠ 0) :
      ∃ a₀ b₀ : ℂ, (blk k₁ r₁)ᴴ * blk k₂ r₂ = a₀ • mediatorSupportProj D + b₀ • Kc := by
    let OA : QMat := Matrix.single r₁ r₂ (1 : ℂ)
    let O : PMat := OA ⊗ₖ (st.U_B * R * st.U_Bᴴ)
    have hInL := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
    rcases hInL with ⟨d_diag, c_H, hL_eq⟩
    set sc : ℂ := sliceA_r3 ctx.ω.matrix R (inQubit st.ε₁ r₂) (inQubit st.ε₁ r₁)
    have hMatch (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
        sc * ((blk k₁ r₁)ᴴ * blk k₂ r₂) i j = (if i = j then d_diag i else 0) + c_H * H i j := by
      have hEval := tiltedWordState_mat_obs_general ctx.ω.matrix D sp W st.K₁ st.K₂ st.U_B st.hUB_L
        st.hDecomp OA R k₁ k₂ hSel i j hi hj
      have hRhs : (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j)) =
          (if i = j then d_diag i else 0) + c_H * H i j := by
        have h := congrFun (congrFun hL_eq i) j
        simpa only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] using h
      rw [hRhs] at hEval
      rw [hEval]
      -- Evaluate `((Kof k₁)ᴴ * (OA ⊗ 1) * Kof k₂) (a₂, i) (a₁, j)`!
      have hBlock (a₁ a₂ : Qubit) :
          ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M)) * Kof k₂) (a₂, i) (a₁, j) =
            if a₂ = inQubit st.ε₁ r₁ ∧ a₁ = inQubit st.ε₁ r₂ then ((blk k₁ r₁)ᴴ * blk k₂ r₂) i j else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · have h1 : ∀ m : M, ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M))) (a₂, i) (r₂, m) =
              (Kof k₁)ᴴ (a₂, i) (r₁, m) := by
            intro m; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
            · rw [Finset.sum_eq_single m]
              · simp [OA, Matrix.kroneckerMap_apply]
              · intro x _ hxm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxm]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun x _ => by simp [OA, Matrix.kroneckerMap_apply, Ne.symm hqr])
            · simp
          simp_rw [h1]
          by_cases hcond : a₂ = inQubit st.ε₁ r₁ ∧ a₁ = inQubit st.ε₁ r₂
          · rw [if_pos hcond, hcond.1, hcond.2, Matrix.mul_apply]
            apply Finset.sum_congr rfl; intro m _
            by_cases hm : m ∈ S
            · simp [blk, Matrix.conjTranspose_apply, hm, hi, hj]
            · simp [blk, Matrix.conjTranspose_apply, hm, hK_supp k₂ r₂ (inQubit st.ε₁ r₂) m j hm hj]
          · rw [if_neg hcond]; apply Finset.sum_eq_zero; intro m _
            by_cases ha2 : a₂ = inQubit st.ε₁ r₁
            · have ha1 : a₁ ≠ inQubit st.ε₁ r₂ := fun h1' => hcond ⟨ha2, h1'⟩
              rw [hK_off k₂ r₂ a₁ ha1 m j hj, mul_zero]
            · rw [Matrix.conjTranspose_apply, hK_off k₁ r₁ a₂ ha2 m i hi, star_zero, zero_mul]
        · intro q _ hq2; apply Finset.sum_eq_zero; intro m _
          have h0 : ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M))) (a₂, i) (q, m) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            exact Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun x _ => by
              simp [OA, Matrix.kroneckerMap_apply, Ne.symm hq2]))
          rw [h0, zero_mul]
        · simp
      symm
      rw [Finset.sum_eq_single (inQubit st.ε₁ r₂)]
      · rw [Finset.sum_eq_single (inQubit st.ε₁ r₁)]
        · change sliceA_r3 ctx.ω.matrix R (inQubit st.ε₁ r₂) (inQubit st.ε₁ r₁) *
            ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M)) * Kof k₂) (inQubit st.ε₁ r₁, i) (inQubit st.ε₁ r₂, j) = _
          rw [hBlock, if_pos ⟨rfl, rfl⟩]
        · intro a₂ _ ha2; change sliceA_r3 ctx.ω.matrix R (inQubit st.ε₁ r₂) a₂ *
            ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M)) * Kof k₂) (a₂, i) (inQubit st.ε₁ r₂, j) = 0
          rw [hBlock, if_neg (fun h => ha2 h.1), mul_zero]
        · simp
      · intro a₁ _ ha1; apply Finset.sum_eq_zero; intro a₂ _
        change sliceA_r3 ctx.ω.matrix R a₁ a₂ *
          ((Kof k₁)ᴴ * (OA ⊗ₖ (1 : CMatrix M M)) * Kof k₂) (a₂, i) (a₁, j) = 0
        rw [hBlock, if_neg (fun h => ha1 h.2), mul_zero]
      · simp
    let A : CMatrix M M := (blk k₁ r₁)ᴴ * blk k₂ r₂
    have hOff : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → A i j = (sc⁻¹ * c_H) * H i j := by
      intro i hi j hj hij
      have h := hMatch i j hi hj
      rw [if_neg hij, zero_add] at h
      calc A i j = sc⁻¹ * (sc * A i j) := by rw [← mul_assoc, inv_mul_cancel₀ hScalar, one_mul]
        _ = (sc⁻¹ * c_H) * H i j := by rw [h]; ring
    -- Clean commutation directly:
    have hCommH : ∀ i ∈ D, ∀ j ∈ D,
        (∑ m ∈ D, A i m * H m j) = ∑ m ∈ D, H i m * A m j := by
      have hCommKc : A * Kc = Kc * A := by
        have hKc_h : Kcᴴ = Kc := (Hnorm_isHermitian H hH κ₀ D).eq
        have hKs_h : Ksᴴ = Ks := (Hnorm_isHermitian H hH κ₀ S).eq
        have hε2_r : star st.ε₂ = st.ε₂ := by rcases st.hε₂ with h | h <;> rw [h] <;> simp
        have hε2_sq : st.ε₂ * st.ε₂ = 1 := by rcases st.hε₂ with h | h <;> rw [h] <;> ring
        have hAdj : (blk k₁ r₁)ᴴ * Ks = st.ε₂ • (Kc * (blk k₁ r₁)ᴴ) := by
          have h := congrArg Matrix.conjTranspose (hBlk_inter k₁ r₁)
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hKc_h, hKs_h, hε2_r] at h
          calc (blk k₁ r₁)ᴴ * Ks = st.ε₂ • (st.ε₂ • ((blk k₁ r₁)ᴴ * Ks)) := by rw [smul_smul, hε2_sq, one_smul]
            _ = st.ε₂ • (Kc * (blk k₁ r₁)ᴴ) := by rw [← h]
        calc A * Kc = (blk k₁ r₁)ᴴ * (blk k₂ r₂ * Kc) := by simp only [A, Matrix.mul_assoc]
          _ = st.ε₂ • (((blk k₁ r₁)ᴴ * Ks) * blk k₂ r₂) := by rw [hBlk_inter k₂ r₂, Matrix.mul_smul, Matrix.mul_assoc]
          _ = st.ε₂ • (st.ε₂ • (Kc * (blk k₁ r₁)ᴴ) * blk k₂ r₂) := by rw [hAdj]
          _ = Kc * A := by simp only [A, Matrix.smul_mul, smul_smul, hε2_sq, one_smul, Matrix.mul_assoc]
      intro i hi j hj
      have h := congrFun (congrFun hCommKc i) j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ D),
        ← Finset.sum_subset (Finset.subset_univ D)] at h
      · have hL : ∑ m ∈ D, A i m * Kc m j = (κ₀ : ℂ) * ∑ m ∈ D, A i m * H m j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm; simp [Kc, Hnorm, hm, hj]; ring
        have hR : ∑ m ∈ D, Kc i m * A m j = (κ₀ : ℂ) * ∑ m ∈ D, H i m * A m j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm; simp [Kc, Hnorm, hi, hm]; ring
        rw [hL, hR] at h
        exact mul_left_cancel₀ hκ₀C h
      · intro m _ hm; simp [Kc, Hnorm, hm]
      · intro m _ hm; simp [Kc, Hnorm, hm]
    obtain ⟨d₀, hd₀⟩ := inL_comm_H_eq_linear H hH hDiag c A (sc⁻¹ * c_H) hOff hCommH
    refine ⟨d₀, (κ₀ : ℂ)⁻¹ * (sc⁻¹ * c_H), ?_⟩
    ext i j
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · have h := hd₀ i hi j hj
        change A i j = _
        rw [h]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj,
          Matrix.diagonal_apply, Kc, Hnorm, hi, hj, and_self, if_true]
        by_cases hij : i = j
        · subst hij; simp [hDiag i]
        · simp only [hij, if_false, zero_add, mul_zero]; field_simp [hκ₀C]
      · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          mediatorSupportProj, Matrix.diagonal_apply, Kc, Hnorm, hj, and_false, if_false, mul_zero, add_zero]
        have hij : i ≠ j := fun heq => hj (heq ▸ hi)
        rw [if_neg hij, mul_zero]
        exact Finset.sum_eq_zero (fun m _ => by simp [blk, hj])
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mediatorSupportProj, Matrix.diagonal_apply, Kc, Hnorm, hi, false_and, if_false, mul_zero, add_zero]
      split_ifs <;> simp only [mul_zero] <;>
        exact Finset.sum_eq_zero (fun m _ => by simp [blk, Matrix.conjTranspose_apply, hi])
  -- 1. Both `(blk 0 0)ᴴ * blk 0 1` and `(blk 1 0)ᴴ * blk 1 1` lie in `span(P_D, Kc)`!
  have hY1_01_ne : sliceA_r3 ctx.ω.matrix sp.P₁ 0 1 ≠ 0 := by
    have h := (congrFun (congrFun hDec.1.eq 0) 1).symm
    intro hz; rw [hz] at h; exact hY1_ne (star_eq_zero.mp h.symm)
  have hNeg : (-1 : ℂ) ≠ 1 := by norm_num
  have hBlk01 (k : Qubit) : ∃ a₀ b₀ : ℂ, (blk k 0)ᴴ * blk k 1 = a₀ • mediatorSupportProj D + b₀ • Kc := by
    rcases qubit_cases k with rfl | rfl
    · apply hProd_span 0 0 0 1 sp.P₁ (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases st.hε₁ with h | h
      · simp [inQubit, h, hY1_ne]
      · simp [inQubit, h, hNeg, hY1_01_ne]
    · apply hProd_span 1 0 1 1 sp.P₂ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      rcases st.hε₁ with h | h
      · simp [inQubit, h, hDec.2.2.2.2.2.2.2.2, hY1_ne]
      · simp [inQubit, h, hNeg, hDec.2.2.2.2.2.2.2.1, hY1_01_ne]
  refine ⟨hBlk01, ?_⟩
  -- 2. Since `S₁₂ ≠ 0` and `S₁₂ 0 0 = S₁₂ 1 1 = 0`, either `S₁₂ (inQubit 1) (inQubit 0) ≠ 0` or `S₁₂ (inQubit 0) (inQubit 1) ≠ 0`!
  have hS12_cases : sliceA_r3 ctx.ω.matrix sp.E₁₂ (inQubit st.ε₁ 1) (inQubit st.ε₁ 0) ≠ 0 ∨
      sliceA_r3 ctx.ω.matrix sp.E₁₂ (inQubit st.ε₁ 0) (inQubit st.ε₁ 1) ≠ 0 := by
    by_contra hBoth; push_neg at hBoth
    apply hS12_ne; ext p q
    rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl
    · exact hS12_00
    · rcases st.hε₁ with h | h
      · simp [inQubit, h] at hBoth; exact hBoth.2
      · simp [inQubit, h, hNeg] at hBoth; exact hBoth.1
    · rcases st.hε₁ with h | h
      · simp [inQubit, h] at hBoth; exact hBoth.1
      · simp [inQubit, h, hNeg] at hBoth; exact hBoth.2
    · exact hS12_11
  have hSpanMul (A B : CMatrix M M) (a₁ b₁ a₂ b₂ : ℂ)
      (hA : A = a₁ • mediatorSupportProj D + b₁ • Kc) (hB : B = a₂ • mediatorSupportProj D + b₂ • Kc) :
      ∃ a₀ b₀ : ℂ, A * B = a₀ • mediatorSupportProj D + b₀ • Kc := by
    have hKcP : Kc * mediatorSupportProj D = Kc := Hnorm_mul_proj_right H κ₀ D
    have hPKc : mediatorSupportProj D * Kc = Kc := proj_mul_Hnorm_left H κ₀ D
    refine ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    rw [hA, hB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      mediatorSupportProj_mul_self, hKcP, hPKc, hKc_sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSpanAdj (A : CMatrix M M) (a₁ b₁ : ℂ) (hA : A = a₁ • mediatorSupportProj D + b₁ • Kc) :
      Aᴴ = star a₁ • mediatorSupportProj D + star b₁ • Kc := by
    have hPD_h : (mediatorSupportProj D)ᴴ = mediatorSupportProj D := by
      ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ D <;> simp [hi]
      · simp [hij, Ne.symm hij]
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hPD_h, (Hnorm_isHermitian H hH κ₀ D).eq]
  rcases hS12_cases with h01 | h10
  · obtain ⟨a₁, b₁, hCross⟩ := hProd_span 0 0 1 1 sp.E₁₂ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h01
    obtain ⟨a₂, b₂, hK2_01⟩ := hBlk01 1
    have hEq : ((blk 0 0)ᴴ * blk 1 1) * ((blk 1 0)ᴴ * blk 1 1)ᴴ = (blk 0 0)ᴴ * blk 1 0 := by
      have hSuppR : blk 1 0 * mediatorSupportProj D = blk 1 0 := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hj : j ∈ D <;> simp [blk, mediatorSupportProj, hj]
        · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
        · simp
      have hSuppL : (blk 0 0)ᴴ * mediatorSupportProj S = (blk 0 0)ᴴ := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hj : j ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hj]
        · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
        · simp
      calc ((blk 0 0)ᴴ * blk 1 1) * ((blk 1 0)ᴴ * blk 1 1)ᴴ
          = (blk 0 0)ᴴ * (blk 1 1 * (blk 1 1)ᴴ) * blk 1 0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((blk 0 0)ᴴ * mediatorSupportProj S) * blk 1 0 := by rw [(hBlk_unit 1 1).2]
        _ = (blk 0 0)ᴴ * blk 1 0 := by rw [hSuppL]
    rw [← hEq]
    exact hSpanMul _ _ _ _ _ _ hCross (hSpanAdj _ _ _ hK2_01)
  · obtain ⟨a₁, b₁, hCross⟩ := hProd_span 0 1 1 0 sp.E₁₂ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h10
    obtain ⟨a₂, b₂, hK1_01⟩ := hBlk01 0
    have hEq : ((blk 0 0)ᴴ * blk 0 1) * ((blk 0 1)ᴴ * blk 1 0) = (blk 0 0)ᴴ * blk 1 0 := by
      have hSuppL : (blk 0 0)ᴴ * mediatorSupportProj S = (blk 0 0)ᴴ := by
        ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases hj : j ∈ S <;> simp [blk, Matrix.conjTranspose_apply, mediatorSupportProj, hj]
        · intro m _ hmj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hmj]
        · simp
      calc ((blk 0 0)ᴴ * blk 0 1) * ((blk 0 1)ᴴ * blk 1 0)
          = (blk 0 0)ᴴ * (blk 0 1 * (blk 0 1)ᴴ) * blk 1 0 := by simp only [Matrix.mul_assoc]
        _ = ((blk 0 0)ᴴ * mediatorSupportProj S) * blk 1 0 := by rw [(hBlk_unit 0 1).2]
        _ = (blk 0 0)ᴴ * blk 1 0 := by rw [hSuppL]
    rw [← hEq]
    exact hSpanMul _ _ _ _ _ _ hK1_01 hCross

end SixBirdsQGGR.Verdict.G16Cell1Dev
