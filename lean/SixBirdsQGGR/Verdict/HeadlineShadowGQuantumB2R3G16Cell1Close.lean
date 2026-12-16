import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Core
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Isolation
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1State
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1TheoremA
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1TheoremB

/-!
# Main Whole-Cell Closure for `G16_C1_TILTED_B_V2`

Combines `TiltedWordState` (Branch 1 & Branch 2), Theorem A (`r3_g16_tilted_matching_P0_eq_P1`),
and Theorem B (`r3_g16_tilted_matching_DK_zero`) into a single reverse-prefix word induction,
closing 100% of `G16_C1_TILTED_B_V2` with ZERO unpaid callbacks and exporting:
- `SixBirdsQGGR.Verdict.g16_cell1_v2_close`
- `SixBirdsQGGR.Verdict.g16_2cells_remaining`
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

open private phaseUniform_bob_wproj_factor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair Matching g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private e3Vec from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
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

/-! ### Part 1: Initial State & Permuted `Good4` Helper -/

omit [Nonempty B] in
private def tiltedWordState_init
    (H : CMatrix M M) (hH : H.IsHermitian)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (κ₀ : ℝ)
    {σ : QMat} (sp : TiltedBSpectral σ) (isBranch2 : Bool) :
    TiltedWordState H hH c r0 κ₀ sp (1 : WMat) (compSet H hH c) := by
  refine
    { hGood := Or.inl ⟨c, hc, rfl⟩
      hMove := by simp
      K₁ := 1
      K₂ := 1
      U_B := 1
      hK₁_L := by simp
      hK₂_L := by simp
      hUB_L := by simp
      hDecomp := ?_
      hK₁_move := by simp
      hK₂_move := by simp
      swapped := false
      ε₁ := 1
      ε₂ := 1
      hε₁ := Or.inl rfl
      hε₂ := Or.inl rfl
      hZ_conj := by simp
      hH_conj := by simp
      hMode := ?_ }
  · have hAdd : embedB (1 : Gate) (1 * sp.P₁) + embedB (1 : Gate) (1 * sp.P₂) = (1 : WMat) := by
      simp only [Matrix.one_mul]
      ext ⟨⟨a, p⟩, i⟩ ⟨⟨a', q⟩, j⟩
      simp only [Matrix.add_apply, embedB, Matrix.one_apply, Prod.mk.injEq]
      have hSum := congrFun (congrFun sp.hP_sum p) q
      simp only [Matrix.add_apply, Matrix.one_apply] at hSum
      by_cases ha : a = a' <;> by_cases hij : i = j
      · subst ha; subst hij; simp only [if_true, and_self, true_and, and_true, one_mul]; exact hSum
      · simp [ha, hij]
      · simp [ha, hij]
      · simp [ha, hij]
    rw [hAdd, Matrix.one_mul]
  · cases isBranch2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨by simp, by simp⟩)

omit [Nonempty B] in
private lemma good4_map_spec
    (H : CMatrix M M) (hH : H.IsHermitian) (w : ℂ) {S : Finset M}
    (hS : Good4 H hH w S) (π : M ≃ M) (hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) :
    Good4 H hH w (S.map π.toEmbedding) := by
  have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
    norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
  have hProd (i j : M) : H (π i) (π j) * H (π j) (π i) = H i j * H j i := by
    have hMulNorm (x y : M) : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
      have hh : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
      rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hMulNorm, hMulNorm, hNorm]
  rcases hS with ⟨d, hd, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hE1, hE2, hNeComp, rfl⟩
  · obtain ⟨i0, hi0⟩ := compSet_nonempty H hH d
    have hImg : (compSet H hH d).map π.toEmbedding = compSet H hH (compOf H hH (π i0)) := by
      simpa only [(Finset.mem_filter.mp hi0).2] using compSet_map_edge_permutation H hH π hGraph i0
    refine Or.inl ⟨compOf H hH (π i0), ?_, hImg⟩
    rw [← hImg, Finset.card_map]; exact hd
  · have hEdgeMap (x y : M) (hE : EdgePair H hH w x y) : EdgePair H hH w (π x) (π y) := by
      refine ⟨(hGraph x y).mpr hE.1, ?_, (hProd x y).trans hE.2.2⟩
      have hImg := compSet_map_edge_permutation H hH π hGraph x
      rw [hE.2.1] at hImg
      rw [← hImg]; ext z; simp
    refine Or.inr ⟨π x₁, π y₁, π x₂, π y₂, hEdgeMap x₁ y₁ hE1, hEdgeMap x₂ y₂ hE2, ?_, ?_⟩
    · intro hEq
      have h1 : π x₁ ∈ compSet H hH (compOf H hH (π x₂)) := by
        simp [compSet, hEq]
      have hImg2 := compSet_map_edge_permutation H hH π hGraph x₂
      rw [← hImg2, Finset.mem_map] at h1
      obtain ⟨z, hz, hzEq⟩ := h1
      have hzx : z = x₁ := π.injective hzEq
      subst hzx
      exact hNeComp (Finset.mem_filter.mp hz).2
    · ext z; simp

omit [Nonempty B] in
private lemma wproj_left_mul_of_move (W : WMat) (hWL : Wᴴ * W = 1) (D S : Finset M)
    (hMove : W * Wproj D * Wᴴ = Wproj S) :
    Wproj S * (W * Wproj D) = W * Wproj D := by
  calc Wproj S * (W * Wproj D) = (W * Wproj D * Wᴴ) * (W * Wproj D) := by rw [← hMove]
    _ = W * (Wproj D * (Wᴴ * W) * Wproj D) := by simp only [Matrix.mul_assoc]
    _ = W * Wproj D := by
          rw [hWL, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj_mul_self]

/-! ### Part 2: Bob Steps (Branch 1 & Branch 2) -/

private lemma tiltedWordState_step_bob_branch1
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (r0 : M) (κ₀ : ℝ)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    {σ : QMat} (sp : TiltedBSpectral σ)
    (W : WMat) (hW : W ∈ ctx.G) (S : Finset M)
    (st : TiltedWordState H hH c r0 κ₀ sp W S) (hKeq : st.K₁ = st.K₂)
    (b : Gate) (spec : TiltedBobActiveSpec H sp b)
    (hUnif : ∀ i j, Active H i → Active H j →
      spec.β i * star (spec.α i) = spec.β j * star (spec.α j)) :
    ∃ (S' : Finset M) (st' : TiltedWordState H hH c r0 κ₀ sp (localLiftB b * W) S'),
      st'.K₁ = st'.K₂ := by
  have hS_act : ∀ i ∈ S, Active H i :=
    r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG (largeWeight H hH c r0) st.hGood
  have hS_card : S.card = 4 :=
    r3_g16_good4_card_eq_four ctx H hH hDiag hNe hKern hSlice hr g hg hG (largeWeight H hH c r0) st.hGood
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨U_b, P_b, hUbL, hUbR, hPbL, hPbR, hPb_move, hPb_H, hLiftFactor, hLiftMove⟩ :=
    phaseUniform_bob_wproj_factor H sp b spec hUnif S hS_act hS_ne
  set D := compSet H hH c
  set S' := S.map spec.π.toEmbedding
  have hGood' : Good4 H hH (largeWeight H hH c r0) S' :=
    good4_map_spec H hH (largeWeight H hH c r0) st.hGood spec.π spec.hNorm
  have hMove' : (localLiftB b * W) * Wproj D * (localLiftB b * W)ᴴ = Wproj S' := by
    calc (localLiftB b * W) * Wproj D * (localLiftB b * W)ᴴ
        = localLiftB b * (W * Wproj D * Wᴴ) * (localLiftB b)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftB b * Wproj S * (localLiftB b)ᴴ := by rw [st.hMove]
      _ = Wproj S' := hLiftMove
  let K' : Gate := ((1 : QMat) ⊗ₖ P_b) * st.K₁
  have hK'_L : K'ᴴ * K' = 1 := by
    have hP1L : ((1 : QMat) ⊗ₖ P_b)ᴴ * ((1 : QMat) ⊗ₖ P_b) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hPbL, Matrix.one_kronecker_one]
    calc K'ᴴ * K' = st.K₁ᴴ * (((1 : QMat) ⊗ₖ P_b)ᴴ * ((1 : QMat) ⊗ₖ P_b)) * st.K₁ := by
          simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP1L, Matrix.mul_one, st.hK₁_L]
  have hK'_move : K' * Qproj D * K'ᴴ = Qproj S' := by
    calc K' * Qproj D * K'ᴴ
        = ((1 : QMat) ⊗ₖ P_b) * (st.K₁ * Qproj D * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ P_b)ᴴ := by
            simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((1 : QMat) ⊗ₖ P_b) * Qproj S * ((1 : QMat) ⊗ₖ P_bᴴ) := by
            rw [st.hK₁_move, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      _ = Qproj S' := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPb_move]
  have hUB'_L : (U_b * st.U_B)ᴴ * (U_b * st.U_B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_bᴴ U_b, hUbL, Matrix.one_mul, st.hUB_L]
  have hDecomp' : (localLiftB b * W) * Wproj D =
      (embedB K' ((U_b * st.U_B) * sp.P₁) + embedB K' ((U_b * st.U_B) * sp.P₂)) * Wproj D := by
    have hFactorE : (((1 : QMat) ⊗ₖ U_b) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) =
        embedB ((1 : QMat) ⊗ₖ P_b) U_b := by
      ext ⟨⟨a, p⟩, i⟩ ⟨⟨a', q⟩, j⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a, q)]
      · rw [Finset.sum_eq_single i]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one,
            HeadlineShadowGQFTExclusion.localLiftA_apply, embedB, if_true]
          ring
        · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
        · simp
      · intro ⟨r, s⟩ _ hrs; apply Finset.sum_eq_zero; intro k _
        by_cases ha : a = r
        · subst ha
          have hsq : s ≠ q := fun h => hrs (by rw [h])
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hsq]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha]
      · simp
    calc (localLiftB b * W) * Wproj D
        = localLiftB b * (Wproj S * (W * Wproj D)) := by
            rw [Matrix.mul_assoc, wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove]
      _ = (localLiftB b * Wproj S) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
      _ = embedB ((1 : QMat) ⊗ₖ P_b) U_b * (Wproj S * (W * Wproj D)) := by
            rw [hLiftFactor, hFactorE, Matrix.mul_assoc]
      _ = embedB ((1 : QMat) ⊗ₖ P_b) U_b * ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₁ (st.U_B * sp.P₂)) * Wproj D) := by
            rw [wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove, st.hDecomp, hKeq]
      _ = _ := by
            rw [← Matrix.mul_assoc, Matrix.mul_add, embedB_mul, embedB_mul]; simp only [K', Matrix.mul_assoc]
  have hPb_Z : ((1 : QMat) ⊗ₖ P_b) * (pauliZ ⊗ₖ mediatorSupportProj S) * ((1 : QMat) ⊗ₖ P_b)ᴴ =
      pauliZ ⊗ₖ mediatorSupportProj S' := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPb_move]
  have hPb_Hlift : ((1 : QMat) ⊗ₖ P_b) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * ((1 : QMat) ⊗ₖ P_b)ᴴ =
      spec.ξ₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPb_H κ₀, Matrix.kronecker_smul]
  have hSignMul (x y : ℂ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  refine ⟨S',
    { hGood := hGood'
      hMove := hMove'
      K₁ := K'
      K₂ := K'
      U_B := U_b * st.U_B
      hK₁_L := hK'_L
      hK₂_L := hK'_L
      hUB_L := hUB'_L
      hDecomp := hDecomp'
      hK₁_move := hK'_move
      hK₂_move := hK'_move
      swapped := st.swapped
      ε₁ := if st.swapped then st.ε₁ * spec.ξ₁ else st.ε₁
      ε₂ := if st.swapped then st.ε₂ else st.ε₂ * spec.ξ₁
      hε₁ := by cases st.swapped <;> [exact st.hε₁; exact hSignMul _ _ st.hε₁ spec.hξ₁_sign]
      hε₂ := by cases st.swapped <;> [exact hSignMul _ _ st.hε₂ spec.hξ₁_sign; exact st.hε₂]
      hZ_conj := ?_
      hH_conj := ?_
      hMode := Or.inl rfl }, rfl⟩
  · have hZ := st.hZ_conj
    cases hSw : st.swapped
    · rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ ⊢
      have h1 : K' * (pauliZ ⊗ₖ mediatorSupportProj D) * K'ᴴ = st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S') := by
        calc K' * (pauliZ ⊗ₖ mediatorSupportProj D) * K'ᴴ
            = ((1 : QMat) ⊗ₖ P_b) * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ P_b)ᴴ := by
                simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = st.ε₁ • (((1 : QMat) ⊗ₖ P_b) * (pauliZ ⊗ₖ mediatorSupportProj S) * ((1 : QMat) ⊗ₖ P_b)ᴴ) := by
                rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul]
          _ = st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S') := by rw [hPb_Z]
      exact ⟨h1, h1⟩
    · rw [hSw] at hZ; simp only [if_true] at hZ ⊢
      have h1 : K' * (pauliZ ⊗ₖ mediatorSupportProj D) * K'ᴴ = (st.ε₁ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
        calc K' * (pauliZ ⊗ₖ mediatorSupportProj D) * K'ᴴ
            = ((1 : QMat) ⊗ₖ P_b) * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ P_b)ᴴ := by
                simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = st.ε₁ • (((1 : QMat) ⊗ₖ P_b) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * ((1 : QMat) ⊗ₖ P_b)ᴴ) := by
                rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul]
          _ = (st.ε₁ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by rw [hPb_Hlift, smul_smul]
      exact ⟨h1, h1⟩
  · have hHc := st.hH_conj
    cases hSw : st.swapped
    · rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc ⊢
      have h1 : K' * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * K'ᴴ = (st.ε₂ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
        calc K' * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * K'ᴴ
            = ((1 : QMat) ⊗ₖ P_b) * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ P_b)ᴴ := by
                simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = st.ε₂ • (((1 : QMat) ⊗ₖ P_b) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * ((1 : QMat) ⊗ₖ P_b)ᴴ) := by
                rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul]
          _ = (st.ε₂ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by rw [hPb_Hlift, smul_smul]
      exact ⟨h1, h1⟩
    · rw [hSw] at hHc; simp only [if_true] at hHc ⊢
      have h1 : K' * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * K'ᴴ = st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S') := by
        calc K' * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * K'ᴴ
            = ((1 : QMat) ⊗ₖ P_b) * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ P_b)ᴴ := by
                simp only [K', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = st.ε₂ • (((1 : QMat) ⊗ₖ P_b) * (pauliZ ⊗ₖ mediatorSupportProj S) * ((1 : QMat) ⊗ₖ P_b)ᴴ) := by
                rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul]
          _ = st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S') := by rw [hPb_Z]
      exact ⟨h1, h1⟩

private lemma tiltedWordState_step_bob_branch2
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (r0 : M) (κ₀ : ℝ)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    {σ : QMat} (sp : TiltedBSpectral σ)
    (W : WMat) (hW : W ∈ ctx.G) (S : Finset M)
    (st : TiltedWordState H hH c r0 κ₀ sp W S)
    (hPermUB : (st.U_B * sp.P₁ * st.U_Bᴴ = sp.P₁ ∧ st.U_B * sp.P₂ * st.U_Bᴴ = sp.P₂) ∨
      (st.U_B * sp.P₁ * st.U_Bᴴ = sp.P₂ ∧ st.U_B * sp.P₂ * st.U_Bᴴ = sp.P₁))
    (b : Gate) (spec : TiltedBobActiveSpec H sp b)
    (hSameSign : spec.ξ₁ = spec.ξ₂)
    (hPermUb : (spec.U_b * sp.P₁ * spec.U_bᴴ = sp.P₁ ∧ spec.U_b * sp.P₂ * spec.U_bᴴ = sp.P₂) ∨
      (spec.U_b * sp.P₁ * spec.U_bᴴ = sp.P₂ ∧ spec.U_b * sp.P₂ * spec.U_bᴴ = sp.P₁)) :
    ∃ (S' : Finset M) (st' : TiltedWordState H hH c r0 κ₀ sp (localLiftB b * W) S'),
      (st'.U_B * sp.P₁ * st'.U_Bᴴ = sp.P₁ ∧ st'.U_B * sp.P₂ * st'.U_Bᴴ = sp.P₂) ∨
      (st'.U_B * sp.P₁ * st'.U_Bᴴ = sp.P₂ ∧ st'.U_B * sp.P₂ * st'.U_Bᴴ = sp.P₁) := by
  have hS_act : ∀ i ∈ S, Active H i :=
    r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG (largeWeight H hH c r0) st.hGood
  set D := compSet H hH c
  set S' := S.map spec.π.toEmbedding
  have hGood' : Good4 H hH (largeWeight H hH c r0) S' :=
    good4_map_spec H hH (largeWeight H hH c r0) st.hGood spec.π spec.hNorm
  -- Construct unitary phase-permutation matrices `P_α, P_β`:
  let mkP (φ : M → ℂ) : CMatrix M M := fun i j => if i = spec.π j then φ j else 0
  have hMkP_props (φ : M → ℂ) (hφ_unit : ∀ i, φ i * star (φ i) = 1)
      (hEdge : ∀ u v, star (φ u) * φ v * H (spec.π u) (spec.π v) = spec.ξ₁ * H u v) :
      (mkP φ)ᴴ * mkP φ = 1 ∧ mkP φ * (mkP φ)ᴴ = 1 ∧
      mkP φ * mediatorSupportProj S * (mkP φ)ᴴ = mediatorSupportProj S' ∧
      mkP φ * Hnorm H κ₀ S * (mkP φ)ᴴ = spec.ξ₁ • Hnorm H κ₀ S' := by
    have hL : (mkP φ)ᴴ * mkP φ = 1 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π i)]
      · simp only [mkP, Matrix.conjTranspose_apply, if_true, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl, mul_comm, hφ_unit i]
        · rw [if_neg (fun h => hij (spec.π.injective h)), if_neg hij, mul_zero]
      · intro k _ hki; simp [mkP, Matrix.conjTranspose_apply, hki]
      · simp
    have hR : mkP φ * (mkP φ)ᴴ = 1 := mul_eq_one_comm.mp hL
    have hMoveP : mkP φ * mediatorSupportProj S * (mkP φ)ᴴ = mediatorSupportProj S' := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm i)]
        · simp only [mkP, Matrix.conjTranspose_apply, Equiv.apply_symm_apply, if_true,
            mediatorSupportProj, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            simp only [if_true, S', Finset.mem_map, Equiv.coe_toEmbedding]
            by_cases hmem : spec.π.symm i ∈ S
            · have hInS' : ∃ a ∈ S, spec.π a = i := ⟨spec.π.symm i, hmem, spec.π.apply_symm_apply i⟩
              simp only [hmem, hInS', if_true, mul_one, hφ_unit]
            · have hNotS' : ¬ ∃ a ∈ S, spec.π a = i := by
                rintro ⟨a, ha, rfl⟩; rw [spec.π.symm_apply_apply] at hmem; exact hmem ha
              simp [hmem, hNotS']
          · have hSym : spec.π.symm i ≠ spec.π.symm j := fun h => hij (spec.π.symm.injective h)
            simp [hij, hSym]
        · intro k _ hk; simp [mkP, show i ≠ spec.π k from fun h => hk (by rw [h, spec.π.symm_apply_apply])]
        · simp
      · intro k _ hk; simp [mkP, Matrix.conjTranspose_apply, show j ≠ spec.π k from fun h => hk (by rw [h, spec.π.symm_apply_apply])]
      · simp
    have hHP : mkP φ * Hnorm H κ₀ S * (mkP φ)ᴴ = spec.ξ₁ • Hnorm H κ₀ S' := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm i)]
        · simp only [mkP, Matrix.conjTranspose_apply, Equiv.apply_symm_apply, if_true,
            Hnorm, Matrix.smul_apply, smul_eq_mul, S', Finset.mem_map, Equiv.coe_toEmbedding]
          have hMemI : (∃ a ∈ S, spec.π a = i) ↔ spec.π.symm i ∈ S :=
            ⟨fun ⟨a, ha, h⟩ => by rw [← h, spec.π.symm_apply_apply]; exact ha,
             fun h => ⟨spec.π.symm i, h, spec.π.apply_symm_apply i⟩⟩
          have hMemJ : (∃ a ∈ S, spec.π a = j) ↔ spec.π.symm j ∈ S :=
            ⟨fun ⟨a, ha, h⟩ => by rw [← h, spec.π.symm_apply_apply]; exact ha,
             fun h => ⟨spec.π.symm j, h, spec.π.apply_symm_apply j⟩⟩
          by_cases hBoth : spec.π.symm i ∈ S ∧ spec.π.symm j ∈ S
          · rw [if_pos hBoth, if_pos ⟨hMemI.mpr hBoth.1, hMemJ.mpr hBoth.2⟩]
            have hE := hEdge (spec.π.symm i) (spec.π.symm j)
            rw [spec.π.apply_symm_apply, spec.π.apply_symm_apply] at hE
            have hξ_sq : spec.ξ₁ * spec.ξ₁ = 1 := by rcases spec.hξ₁_sign with h | h <;> rw [h] <;> ring
            have hφi := hφ_unit (spec.π.symm i)
            have hφj := hφ_unit (spec.π.symm j)
            calc φ (spec.π.symm i) * ((κ₀ : ℂ) * H (spec.π.symm i) (spec.π.symm j)) * star (φ (spec.π.symm j))
                = (κ₀ : ℂ) * (φ (spec.π.symm i) * star (φ (spec.π.symm j)) * H (spec.π.symm i) (spec.π.symm j)) := by ring
              _ = (κ₀ : ℂ) * (spec.ξ₁ * spec.ξ₁) * (φ (spec.π.symm i) * star (φ (spec.π.symm j)) * H (spec.π.symm i) (spec.π.symm j)) := by
                    rw [hξ_sq, mul_one]
              _ = (κ₀ : ℂ) * spec.ξ₁ * (φ (spec.π.symm i) * star (φ (spec.π.symm j)) * (spec.ξ₁ * H (spec.π.symm i) (spec.π.symm j))) := by ring
              _ = (κ₀ : ℂ) * spec.ξ₁ * (φ (spec.π.symm i) * star (φ (spec.π.symm j)) * (star (φ (spec.π.symm i)) * φ (spec.π.symm j) * H i j)) := by rw [← hE]
              _ = (κ₀ : ℂ) * spec.ξ₁ * ((φ (spec.π.symm i) * star (φ (spec.π.symm i))) * (φ (spec.π.symm j) * star (φ (spec.π.symm j))) * H i j) := by ring
              _ = spec.ξ₁ * ((κ₀ : ℂ) * H i j) := by rw [hφi, hφj]; ring
          · have hNot' : ¬ ((∃ a ∈ S, spec.π a = i) ∧ (∃ a ∈ S, spec.π a = j)) :=
              fun ⟨h1, h2⟩ => hBoth ⟨hMemI.mp h1, hMemJ.mp h2⟩
            rw [if_neg hBoth, if_neg hNot']; ring
        · intro k _ hk; simp [mkP, show i ≠ spec.π k from fun h => hk (by rw [h, spec.π.symm_apply_apply])]
        · simp
      · intro k _ hk; simp [mkP, Matrix.conjTranspose_apply, show j ≠ spec.π k from fun h => hk (by rw [h, spec.π.symm_apply_apply])]
      · simp
    exact ⟨hL, hR, hMoveP, hHP⟩
  let P_α : CMatrix M M := mkP spec.α
  let P_β : CMatrix M M := mkP spec.β
  obtain ⟨hPαL, _, hPα_move, hPα_H⟩ := hMkP_props spec.α spec.hα_unit spec.hEdge₁
  obtain ⟨hPβL, _, hPβ_move, hPβ_H⟩ := hMkP_props spec.β spec.hβ_unit (by simpa only [← hSameSign] using spec.hEdge₂)
  -- `localLiftB b * Wproj S = (embedB (1 ⊗ P_α) (U_b * P₁) + embedB (1 ⊗ P_β) (U_b * P₂)) * Wproj S`!
  have hLiftB_decomp : localLiftB b * Wproj S =
      (embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁) + embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)) * Wproj S := by
    ext ⟨⟨a, p⟩, j⟩ ⟨⟨a', q⟩, i⟩
    have hMulW (X : WMat) : (X * Wproj S) ((a, p), j) ((a', q), i) =
        if i ∈ S then X ((a, p), j) ((a', q), i) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a', q)]
      · rw [Finset.sum_eq_single i]
        · by_cases hi : i ∈ S <;> simp [mediatorSupportProj, hi, Matrix.kroneckerMap_apply]
        · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hki]
        · simp
      · intro r _ hr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr])
      · simp
    rw [hMulW, hMulW]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.add_apply, embedB,
        Matrix.kroneckerMap_apply, Matrix.one_apply, P_α, P_β, mkP]
      by_cases ha : a = a'
      · subst ha; simp only [if_true, one_mul, spec.hCols p j q i]
        by_cases hj : j = spec.π i
        · subst hj; simp only [if_true]
          have hVi := congrFun (congrFun (spec.hV_active i (hS_act i hi)) p) q
          rw [hVi, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        · simp [hj]
      · simp [ha]
    · rw [if_neg hi, if_neg hi]
  -- Also `localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj S'`!
  have hLiftB_move : localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj S' := by
    have hWS_sq : Wproj S * Wproj S = Wproj S := wproj_mul_self_local S
    have hWS_h : (Wproj S)ᴴ = Wproj S := wproj_herm_local S
    have h1 : localLiftB b * Wproj S * (localLiftB b)ᴴ =
        (localLiftB b * Wproj S) * (localLiftB b * Wproj S)ᴴ := by
      calc localLiftB b * Wproj S * (localLiftB b)ᴴ
          = localLiftB b * (Wproj S * Wproj S) * (localLiftB b)ᴴ := by rw [hWS_sq]
        _ = (localLiftB b * Wproj S) * (localLiftB b * Wproj S)ᴴ := by
              rw [Matrix.conjTranspose_mul, hWS_h]; simp only [Matrix.mul_assoc]
    rw [h1, hLiftB_decomp]
    set X₁ := embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁)
    set X₂ := embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)
    have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
    have hUb_R : spec.U_b * spec.U_bᴴ = 1 := mul_eq_one_comm.mp spec.hUb_unit
    have hCross12 : X₁ * Wproj S * X₂ᴴ = 0 := by
      dsimp only [X₁, X₂]
      rw [wproj_eq_embedB, embedB_conjTranspose, embedB_mul, embedB_mul, Matrix.mul_one]
      have h0 : spec.U_b * sp.P₁ * (spec.U_b * sp.P₂)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, sp.hP₂_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₁, sp.hP_orth,
          Matrix.zero_mul, Matrix.mul_zero]
      rw [h0, embedB_zero_right]
    have hCross21 : X₂ * Wproj S * X₁ᴴ = 0 := by
      dsimp only [X₁, X₂]
      rw [wproj_eq_embedB, embedB_conjTranspose, embedB_mul, embedB_mul, Matrix.mul_one]
      have h0 : spec.U_b * sp.P₂ * (spec.U_b * sp.P₁)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, sp.hP₁_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₂, hP21,
          Matrix.zero_mul, Matrix.mul_zero]
      rw [h0, embedB_zero_right]
    have hDiag1 : X₁ * Wproj S * X₁ᴴ = embedB (Qproj S') (spec.U_b * sp.P₁ * spec.U_bᴴ) := by
      dsimp only [X₁]
      rw [wproj_eq_embedB, embedB_conjTranspose, embedB_mul, embedB_mul, Matrix.mul_one]
      congr 1
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hPα_move]
      · rw [Matrix.conjTranspose_mul, sp.hP₁_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₁, sp.hP₁_sq, Matrix.mul_assoc]
    have hDiag2 : X₂ * Wproj S * X₂ᴴ = embedB (Qproj S') (spec.U_b * sp.P₂ * spec.U_bᴴ) := by
      dsimp only [X₂]
      rw [wproj_eq_embedB, embedB_conjTranspose, embedB_mul, embedB_mul, Matrix.mul_one]
      congr 1
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hPβ_move]
      · rw [Matrix.conjTranspose_mul, sp.hP₂_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc sp.P₂, sp.hP₂_sq, Matrix.mul_assoc]
    calc ((X₁ + X₂) * Wproj S) * ((X₁ + X₂) * Wproj S)ᴴ
        = (X₁ + X₂) * Wproj S * (X₁ + X₂)ᴴ := by
            rw [Matrix.conjTranspose_mul, hWS_h, Matrix.mul_assoc, ← Matrix.mul_assoc (Wproj S), hWS_sq, ← Matrix.mul_assoc]
      _ = X₁ * Wproj S * X₁ᴴ + X₁ * Wproj S * X₂ᴴ + X₂ * Wproj S * X₁ᴴ + X₂ * Wproj S * X₂ᴴ := by
            rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
      _ = embedB (Qproj S') (spec.U_b * sp.P₁ * spec.U_bᴴ) + embedB (Qproj S') (spec.U_b * sp.P₂ * spec.U_bᴴ) := by
            rw [hCross12, hCross21, hDiag1, hDiag2, add_zero, add_zero]
      _ = embedB (Qproj S') (spec.U_b * (sp.P₁ + sp.P₂) * spec.U_bᴴ) := by
            rw [← embedB_add_right, Matrix.mul_add, Matrix.add_mul]
      _ = Wproj S' := by
            rw [sp.hP_sum, Matrix.mul_one, hUb_R, wproj_eq_embedB]
  -- Compose `localLiftB b * W`:
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hUB_R : st.U_B * st.U_Bᴴ = 1 := mul_eq_one_comm.mp st.hUB_L
  have hUb_R : spec.U_b * spec.U_bᴴ = 1 := mul_eq_one_comm.mp spec.hUb_unit
  have hUB'_L : (spec.U_b * st.U_B)ᴴ * (spec.U_b * st.U_B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc spec.U_bᴴ spec.U_b, spec.hUb_unit, Matrix.one_mul, st.hUB_L]
  have hPerm' : ((spec.U_b * st.U_B) * sp.P₁ * (spec.U_b * st.U_B)ᴴ = sp.P₁ ∧
      (spec.U_b * st.U_B) * sp.P₂ * (spec.U_b * st.U_B)ᴴ = sp.P₂) ∨
      ((spec.U_b * st.U_B) * sp.P₁ * (spec.U_b * st.U_B)ᴴ = sp.P₂ ∧
      (spec.U_b * st.U_B) * sp.P₂ * (spec.U_b * st.U_B)ᴴ = sp.P₁) := by
    have hComp (P : QMat) : (spec.U_b * st.U_B) * P * (spec.U_b * st.U_B)ᴴ =
        spec.U_b * (st.U_B * P * st.U_Bᴴ) * spec.U_bᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rcases hPermUB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hPermUb with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact Or.inl ⟨by rw [hComp, h1, g1], by rw [hComp, h2, g2]⟩
    · exact Or.inr ⟨by rw [hComp, h1, g1], by rw [hComp, h2, g2]⟩
    · exact Or.inr ⟨by rw [hComp, h1, g2], by rw [hComp, h2, g1]⟩
    · exact Or.inl ⟨by rw [hComp, h1, g2], by rw [hComp, h2, g1]⟩
  have hMove' : (localLiftB b * W) * Wproj D * (localLiftB b * W)ᴴ = Wproj S' := by
    calc (localLiftB b * W) * Wproj D * (localLiftB b * W)ᴴ
        = localLiftB b * (W * Wproj D * Wᴴ) * (localLiftB b)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftB b * Wproj S * (localLiftB b)ᴴ := by rw [st.hMove]
      _ = Wproj S' := hLiftB_move
  -- Helper to build the updated `TiltedWordState` given `(Pa, Pb)` paired with `(st.K₁, st.K₂)`:
  let hBuild (Pa Pb : CMatrix M M)
      (hPaL : Paᴴ * Pa = 1) (hPbL : Pbᴴ * Pb = 1)
      (hPa_move : Pa * mediatorSupportProj S * Paᴴ = mediatorSupportProj S')
      (hPb_move : Pb * mediatorSupportProj S * Pbᴴ = mediatorSupportProj S')
      (hPa_H : Pa * Hnorm H κ₀ S * Paᴴ = spec.ξ₁ • Hnorm H κ₀ S')
      (hPb_H : Pb * Hnorm H κ₀ S * Pbᴴ = spec.ξ₁ • Hnorm H κ₀ S')
      (hDecompNew : (localLiftB b * W) * Wproj D =
        (embedB (((1 : QMat) ⊗ₖ Pa) * st.K₁) ((spec.U_b * st.U_B) * sp.P₁) +
         embedB (((1 : QMat) ⊗ₖ Pb) * st.K₂) ((spec.U_b * st.U_B) * sp.P₂)) * Wproj D) :
      TiltedWordState H hH c r0 κ₀ sp (localLiftB b * W) S' := by
    have hKL_new (P : CMatrix M M) (hPL : Pᴴ * P = 1) (K : Gate) (hKL : Kᴴ * K = 1) :
        (((1 : QMat) ⊗ₖ P) * K)ᴴ * (((1 : QMat) ⊗ₖ P) * K) = 1 := by
      have h1 : ((1 : QMat) ⊗ₖ P)ᴴ * ((1 : QMat) ⊗ₖ P) = 1 := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, hPL, Matrix.one_kronecker_one]
      calc (((1 : QMat) ⊗ₖ P) * K)ᴴ * (((1 : QMat) ⊗ₖ P) * K)
          = Kᴴ * (((1 : QMat) ⊗ₖ P)ᴴ * ((1 : QMat) ⊗ₖ P)) * K := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hKL]
    have hKMove_new (P : CMatrix M M) (hPm : P * mediatorSupportProj S * Pᴴ = mediatorSupportProj S')
        (K : Gate) (hKm : K * Qproj D * Kᴴ = Qproj S) :
        (((1 : QMat) ⊗ₖ P) * K) * Qproj D * (((1 : QMat) ⊗ₖ P) * K)ᴴ = Qproj S' := by
      calc (((1 : QMat) ⊗ₖ P) * K) * Qproj D * (((1 : QMat) ⊗ₖ P) * K)ᴴ
          = ((1 : QMat) ⊗ₖ P) * (K * Qproj D * Kᴴ) * ((1 : QMat) ⊗ₖ P)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ P) * Qproj S * ((1 : QMat) ⊗ₖ Pᴴ) := by
              rw [hKm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        _ = Qproj S' := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPm]
    have hPZ (P : CMatrix M M) (hPm : P * mediatorSupportProj S * Pᴴ = mediatorSupportProj S') :
        ((1 : QMat) ⊗ₖ P) * (pauliZ ⊗ₖ mediatorSupportProj S) * ((1 : QMat) ⊗ₖ P)ᴴ =
        pauliZ ⊗ₖ mediatorSupportProj S' := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPm]
    have hPH (P : CMatrix M M) (hPh : P * Hnorm H κ₀ S * Pᴴ = spec.ξ₁ • Hnorm H κ₀ S') :
        ((1 : QMat) ⊗ₖ P) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * ((1 : QMat) ⊗ₖ P)ᴴ =
        spec.ξ₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPh, Matrix.kronecker_smul]
    have hSignMul (x y : ℂ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    refine
      { hGood := hGood'
        hMove := hMove'
        K₁ := ((1 : QMat) ⊗ₖ Pa) * st.K₁
        K₂ := ((1 : QMat) ⊗ₖ Pb) * st.K₂
        U_B := spec.U_b * st.U_B
        hK₁_L := hKL_new Pa hPaL st.K₁ st.hK₁_L
        hK₂_L := hKL_new Pb hPbL st.K₂ st.hK₂_L
        hUB_L := hUB'_L
        hDecomp := hDecompNew
        hK₁_move := hKMove_new Pa hPa_move st.K₁ st.hK₁_move
        hK₂_move := hKMove_new Pb hPb_move st.K₂ st.hK₂_move
        swapped := st.swapped
        ε₁ := if st.swapped then st.ε₁ * spec.ξ₁ else st.ε₁
        ε₂ := if st.swapped then st.ε₂ else st.ε₂ * spec.ξ₁
        hε₁ := by cases st.swapped <;> [exact st.hε₁; exact hSignMul _ _ st.hε₁ spec.hξ₁_sign]
        hε₂ := by cases st.swapped <;> [exact hSignMul _ _ st.hε₂ spec.hξ₁_sign; exact st.hε₂]
        hZ_conj := ?_
        hH_conj := ?_
        hMode := Or.inr hPerm' }
    · have hZ := st.hZ_conj
      cases hSw : st.swapped
      · rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false] at hZ ⊢
        constructor
        · calc (((1 : QMat) ⊗ₖ Pa) * st.K₁) * (pauliZ ⊗ₖ mediatorSupportProj D) * (((1 : QMat) ⊗ₖ Pa) * st.K₁)ᴴ
              = ((1 : QMat) ⊗ₖ Pa) * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ Pa)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S') := by rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul, hPZ Pa hPa_move]
        · calc (((1 : QMat) ⊗ₖ Pb) * st.K₂) * (pauliZ ⊗ₖ mediatorSupportProj D) * (((1 : QMat) ⊗ₖ Pb) * st.K₂)ᴴ
              = ((1 : QMat) ⊗ₖ Pb) * (st.K₂ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₂ᴴ) * ((1 : QMat) ⊗ₖ Pb)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = st.ε₁ • (pauliZ ⊗ₖ mediatorSupportProj S') := by rw [hZ.2, Matrix.mul_smul, Matrix.smul_mul, hPZ Pb hPb_move]
      · rw [hSw] at hZ; simp only [if_true] at hZ ⊢
        constructor
        · calc (((1 : QMat) ⊗ₖ Pa) * st.K₁) * (pauliZ ⊗ₖ mediatorSupportProj D) * (((1 : QMat) ⊗ₖ Pa) * st.K₁)ᴴ
              = ((1 : QMat) ⊗ₖ Pa) * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ Pa)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (st.ε₁ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                  rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul, hPH Pa hPa_H, smul_smul]
        · calc (((1 : QMat) ⊗ₖ Pb) * st.K₂) * (pauliZ ⊗ₖ mediatorSupportProj D) * (((1 : QMat) ⊗ₖ Pb) * st.K₂)ᴴ
              = ((1 : QMat) ⊗ₖ Pb) * (st.K₂ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₂ᴴ) * ((1 : QMat) ⊗ₖ Pb)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (st.ε₁ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                  rw [hZ.2, Matrix.mul_smul, Matrix.smul_mul, hPH Pb hPb_H, smul_smul]
    · have hHc := st.hH_conj
      cases hSw : st.swapped
      · rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false] at hHc ⊢
        constructor
        · calc (((1 : QMat) ⊗ₖ Pa) * st.K₁) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (((1 : QMat) ⊗ₖ Pa) * st.K₁)ᴴ
              = ((1 : QMat) ⊗ₖ Pa) * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ Pa)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (st.ε₂ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                  rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul, hPH Pa hPa_H, smul_smul]
        · calc (((1 : QMat) ⊗ₖ Pb) * st.K₂) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (((1 : QMat) ⊗ₖ Pb) * st.K₂)ᴴ
              = ((1 : QMat) ⊗ₖ Pb) * (st.K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₂ᴴ) * ((1 : QMat) ⊗ₖ Pb)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (st.ε₂ * spec.ξ₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                  rw [hHc.2, Matrix.mul_smul, Matrix.smul_mul, hPH Pb hPb_H, smul_smul]
      · rw [hSw] at hHc; simp only [if_true] at hHc ⊢
        constructor
        · calc (((1 : QMat) ⊗ₖ Pa) * st.K₁) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (((1 : QMat) ⊗ₖ Pa) * st.K₁)ᴴ
              = ((1 : QMat) ⊗ₖ Pa) * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * ((1 : QMat) ⊗ₖ Pa)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                  rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul, hPZ Pa hPa_move]
        · calc (((1 : QMat) ⊗ₖ Pb) * st.K₂) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (((1 : QMat) ⊗ₖ Pb) * st.K₂)ᴴ
              = ((1 : QMat) ⊗ₖ Pb) * (st.K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₂ᴴ) * ((1 : QMat) ⊗ₖ Pb)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = st.ε₂ • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                  rw [hHc.2, Matrix.mul_smul, Matrix.smul_mul, hPZ Pb hPb_move]
  -- Now split on whether `st.U_B` fixes or swaps `{P₁, P₂}`!
  rcases hPermUB with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩
  · have hP1U : sp.P₁ * st.U_B = st.U_B * sp.P₁ := by
      calc sp.P₁ * st.U_B = (st.U_B * sp.P₁ * st.U_Bᴴ) * st.U_B := by rw [hU1]
        _ = st.U_B * sp.P₁ := by simp only [Matrix.mul_assoc, st.hUB_L, Matrix.mul_one]
    have hP2U : sp.P₂ * st.U_B = st.U_B * sp.P₂ := by
      calc sp.P₂ * st.U_B = (st.U_B * sp.P₂ * st.U_Bᴴ) * st.U_B := by rw [hU2]
        _ = st.U_B * sp.P₂ := by simp only [Matrix.mul_assoc, st.hUB_L, Matrix.mul_one]
    have hD_new : (localLiftB b * W) * Wproj D =
        (embedB (((1 : QMat) ⊗ₖ P_α) * st.K₁) ((spec.U_b * st.U_B) * sp.P₁) +
         embedB (((1 : QMat) ⊗ₖ P_β) * st.K₂) ((spec.U_b * st.U_B) * sp.P₂)) * Wproj D := by
      calc (localLiftB b * W) * Wproj D
          = localLiftB b * (W * Wproj D) := Matrix.mul_assoc _ _ _
        _ = localLiftB b * (Wproj S * (W * Wproj D)) := by
              rw [wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove]
        _ = (localLiftB b * Wproj S) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
        _ = (embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁) + embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)) *
            (Wproj S * (W * Wproj D)) := by rw [hLiftB_decomp, Matrix.mul_assoc]
        _ = (embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁) + embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)) *
            ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₂ (st.U_B * sp.P₂)) * Wproj D) := by
              rw [wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove, st.hDecomp]
        _ = _ := by
              rw [← Matrix.mul_assoc]; congr 1
              simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul]
              have h11 : spec.U_b * sp.P₁ * (st.U_B * sp.P₁) = spec.U_b * st.U_B * sp.P₁ := by
                calc spec.U_b * sp.P₁ * (st.U_B * sp.P₁) = spec.U_b * (sp.P₁ * st.U_B) * sp.P₁ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₁ * sp.P₁) := by rw [hP1U]; simp only [Matrix.mul_assoc]
                  _ = _ := by rw [sp.hP₁_sq]
              have h12 : spec.U_b * sp.P₁ * (st.U_B * sp.P₂) = 0 := by
                calc spec.U_b * sp.P₁ * (st.U_B * sp.P₂) = spec.U_b * (sp.P₁ * st.U_B) * sp.P₂ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₁ * sp.P₂) := by rw [hP1U]; simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [sp.hP_orth, Matrix.mul_zero]
              have h21 : spec.U_b * sp.P₂ * (st.U_B * sp.P₁) = 0 := by
                calc spec.U_b * sp.P₂ * (st.U_B * sp.P₁) = spec.U_b * (sp.P₂ * st.U_B) * sp.P₁ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₂ * sp.P₁) := by rw [hP2U]; simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hP21, Matrix.mul_zero]
              have h22 : spec.U_b * sp.P₂ * (st.U_B * sp.P₂) = spec.U_b * st.U_B * sp.P₂ := by
                calc spec.U_b * sp.P₂ * (st.U_B * sp.P₂) = spec.U_b * (sp.P₂ * st.U_B) * sp.P₂ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₂ * sp.P₂) := by rw [hP2U]; simp only [Matrix.mul_assoc]
                  _ = _ := by rw [sp.hP₂_sq]
              rw [h11, h12, h21, h22]
              have hEmb0 (X : Gate) : embedB X (0 : QMat) = 0 := by ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [embedB]
              rw [hEmb0, hEmb0, add_zero, zero_add]
    exact ⟨S', hBuild P_α P_β hPαL hPβL hPα_move hPβ_move hPα_H hPβ_H hD_new, hPerm'⟩
  · have hP2U : sp.P₂ * st.U_B = st.U_B * sp.P₁ := by
      calc sp.P₂ * st.U_B = (st.U_B * sp.P₁ * st.U_Bᴴ) * st.U_B := by rw [hU1]
        _ = st.U_B * sp.P₁ := by simp only [Matrix.mul_assoc, st.hUB_L, Matrix.mul_one]
    have hP1U : sp.P₁ * st.U_B = st.U_B * sp.P₂ := by
      calc sp.P₁ * st.U_B = (st.U_B * sp.P₂ * st.U_Bᴴ) * st.U_B := by rw [hU2]
        _ = st.U_B * sp.P₂ := by simp only [Matrix.mul_assoc, st.hUB_L, Matrix.mul_one]
    have hD_new : (localLiftB b * W) * Wproj D =
        (embedB (((1 : QMat) ⊗ₖ P_β) * st.K₁) ((spec.U_b * st.U_B) * sp.P₁) +
         embedB (((1 : QMat) ⊗ₖ P_α) * st.K₂) ((spec.U_b * st.U_B) * sp.P₂)) * Wproj D := by
      calc (localLiftB b * W) * Wproj D
          = localLiftB b * (W * Wproj D) := Matrix.mul_assoc _ _ _
        _ = localLiftB b * (Wproj S * (W * Wproj D)) := by
              rw [wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove]
        _ = (localLiftB b * Wproj S) * (W * Wproj D) := by simp only [Matrix.mul_assoc]
        _ = (embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁) + embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)) *
            (Wproj S * (W * Wproj D)) := by rw [hLiftB_decomp, Matrix.mul_assoc]
        _ = (embedB ((1 : QMat) ⊗ₖ P_α) (spec.U_b * sp.P₁) + embedB ((1 : QMat) ⊗ₖ P_β) (spec.U_b * sp.P₂)) *
            ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₂ (st.U_B * sp.P₂)) * Wproj D) := by
              rw [wproj_left_mul_of_move W (ctx.hG_unit W hW).1 D S st.hMove, st.hDecomp]
        _ = _ := by
              rw [← Matrix.mul_assoc]; congr 1
              simp only [Matrix.add_mul, Matrix.mul_add, embedB_mul]
              have h11 : spec.U_b * sp.P₁ * (st.U_B * sp.P₁) = 0 := by
                calc spec.U_b * sp.P₁ * (st.U_B * sp.P₁) = spec.U_b * (sp.P₁ * st.U_B) * sp.P₁ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₂ * sp.P₁) := by rw [hP1U]; simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hP21, Matrix.mul_zero]
              have h12 : spec.U_b * sp.P₁ * (st.U_B * sp.P₂) = spec.U_b * st.U_B * sp.P₂ := by
                calc spec.U_b * sp.P₁ * (st.U_B * sp.P₂) = spec.U_b * (sp.P₁ * st.U_B) * sp.P₂ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₂ * sp.P₂) := by rw [hP1U]; simp only [Matrix.mul_assoc]
                  _ = _ := by rw [sp.hP₂_sq]
              have h21 : spec.U_b * sp.P₂ * (st.U_B * sp.P₁) = spec.U_b * st.U_B * sp.P₁ := by
                calc spec.U_b * sp.P₂ * (st.U_B * sp.P₁) = spec.U_b * (sp.P₂ * st.U_B) * sp.P₁ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₁ * sp.P₁) := by rw [hP2U]; simp only [Matrix.mul_assoc]
                  _ = _ := by rw [sp.hP₁_sq]
              have h22 : spec.U_b * sp.P₂ * (st.U_B * sp.P₂) = 0 := by
                calc spec.U_b * sp.P₂ * (st.U_B * sp.P₂) = spec.U_b * (sp.P₂ * st.U_B) * sp.P₂ := by simp only [Matrix.mul_assoc]
                  _ = spec.U_b * st.U_B * (sp.P₁ * sp.P₂) := by rw [hP2U]; simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [sp.hP_orth, Matrix.mul_zero]
              rw [h11, h12, h21, h22]
              have hEmb0 (X : Gate) : embedB X (0 : QMat) = 0 := by ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [embedB]
              rw [hEmb0, hEmb0, zero_add, add_zero, add_comm]
    exact ⟨S', hBuild P_β P_α hPβL hPαL hPβ_move hPα_move hPβ_H hPα_H hD_new, hPerm'⟩

/-! ### Part 3: Alice G16 & Arbitrary Alice Steps -/

private lemma tiltedWordState_step_alice_g16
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
    (W : WMat) (hW : W ∈ ctx.G) (S : Finset M)
    (st : TiltedWordState H hH c r0 κ₀ sp W S)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ (S' : Finset M) (st' : TiltedWordState H hH c r0 κ₀ sp (localLiftA a * W) S'),
      (st.K₁ = st.K₂ → st'.K₁ = st'.K₂) ∧
      (st'.U_B = st.U_B) := by
  set D := compSet H hH c
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  -- First obtain `(S', s₁, s₂)` for `a` acting on `S` (either large component OR matching via Theorems A & B)!
  have hPush : ∃ (S' : Finset M) (s₁ s₂ : ℂ),
      Good4 H hH (largeWeight H hH c r0) S' ∧
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      a * Qproj S * aᴴ = Qproj S' ∧
      a * (pauliZ ⊗ₖ mediatorSupportProj S) * aᴴ = s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') ∧
      a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ S) * aᴴ = s₂ • (pauliZ ⊗ₖ mediatorSupportProj S') := by
    rcases st.hGood with ⟨d, hd, hSd⟩ | ⟨x₁, y₁, x₂, y₂, hE1, hE2, hNeComp, hSm⟩
    · subst hSd
      exact r3_g16_large_gate_transport ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG κ₀ hκ₀_sq d hd a ha hA
    · subst hSm
      obtain ⟨U, hPushU⟩ := r3_g16_tilted_matching_P0_eq_P1 ctx H hH hDiag hNe hKern hSlice hr
        c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 W hW x₁ y₁ x₂ y₂ hE1 hE2 hNeComp st a ha hA
      have hDK0 := r3_g16_tilted_matching_DK_zero ctx H hH hDiag hNe hKern hSlice hr
        c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 W hW x₁ y₁ x₂ y₂ hE1 hE2 hNeComp st a ha hA U hPushU
      dsimp only at hDK0
      obtain ⟨hUcard, hUclosed, _, hB0_sq, hSqW, hZ_B0, s', hs', hH_Z⟩ :=
        r3_g16_matching_B0_push ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 κ₀ hκ₀_sq a ha hA
          x₁ y₁ x₂ y₂ hE1 hE2 hNeComp U hPushU
      have ha' : localLiftA aᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
      obtain ⟨hGoodU, s_B, hsB, hB0_eq⟩ := r3_g16_matching_good4_of_B0_diag_zero ctx H hH hDiag hNe hKern hSlice hr
        c hc r0 hr0 g hg hG κ₀ hκ₀_sq U hUcard hUclosed
        ((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1.DK e3Vec)
        ((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1.cK e3Vec)
        hSqW hB0_sq hDK0
      refine ⟨U, s_B, s', hGoodU, hsB, hs', hPushU, ?_, hH_Z⟩
      rw [hZ_B0, hB0_eq, Matrix.kronecker_smul]
  obtain ⟨S', s₁, s₂, hGood', hs₁, hs₂, hPushS', hPushZ, hPushH⟩ := hPush
  have hMove' : (localLiftA a * W) * Wproj D * (localLiftA a * W)ᴴ = Wproj S' := by
    calc (localLiftA a * W) * Wproj D * (localLiftA a * W)ᴴ
        = localLiftA a * (W * Wproj D * Wᴴ) * (localLiftA a)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = localLiftA a * localLiftA (Qproj S) * localLiftA aᴴ := by
            rw [st.hMove, wproj_eq_localLiftA, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      _ = Wproj S' := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
              hPushS', ← wproj_eq_localLiftA]
  have hDecomp' : (localLiftA a * W) * Wproj D =
      (embedB (a * st.K₁) (st.U_B * sp.P₁) + embedB (a * st.K₂) (st.U_B * sp.P₂)) * Wproj D := by
    calc (localLiftA a * W) * Wproj D = localLiftA a * (W * Wproj D) := by simp only [Matrix.mul_assoc]
      _ = embedB a 1 * ((embedB st.K₁ (st.U_B * sp.P₁) + embedB st.K₂ (st.U_B * sp.P₂)) * Wproj D) := by
            rw [localLiftA_eq_embedB, st.hDecomp]
      _ = _ := by simp only [← Matrix.mul_assoc, Matrix.mul_add, embedB_mul, Matrix.one_mul]
  have hSignMul (x y : ℂ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hKL_new (K : Gate) (hKL : Kᴴ * K = 1) : (a * K)ᴴ * (a * K) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, hKL]
  have hKMove_new (K : Gate) (hKm : K * Qproj D * Kᴴ = Qproj S) : (a * K) * Qproj D * (a * K)ᴴ = Qproj S' := by
    calc (a * K) * Qproj D * (a * K)ᴴ = a * (K * Qproj D * Kᴴ) * aᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Qproj S' := by rw [hKm, hPushS']
  refine ⟨S',
    { hGood := hGood'
      hMove := hMove'
      K₁ := a * st.K₁
      K₂ := a * st.K₂
      U_B := st.U_B
      hK₁_L := hKL_new st.K₁ st.hK₁_L
      hK₂_L := hKL_new st.K₂ st.hK₂_L
      hUB_L := st.hUB_L
      hDecomp := hDecomp'
      hK₁_move := hKMove_new st.K₁ st.hK₁_move
      hK₂_move := hKMove_new st.K₂ st.hK₂_move
      swapped := !st.swapped
      ε₁ := if st.swapped then st.ε₁ * s₂ else st.ε₁ * s₁
      ε₂ := if st.swapped then st.ε₂ * s₁ else st.ε₂ * s₂
      hε₁ := by cases st.swapped <;> [exact hSignMul _ _ st.hε₁ hs₁; exact hSignMul _ _ st.hε₁ hs₂]
      hε₂ := by cases st.swapped <;> [exact hSignMul _ _ st.hε₂ hs₂; exact hSignMul _ _ st.hε₂ hs₁]
      hZ_conj := ?_
      hH_conj := ?_
      hMode := by
        rcases st.hMode with hKeq | hPerm
        · exact Or.inl (by rw [hKeq])
        · exact Or.inr hPerm }, fun hKeq => by dsimp only; rw [hKeq], rfl⟩
  · have hZ := st.hZ_conj
    cases hSw : st.swapped
    · rw [hSw] at hZ; simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at hZ ⊢
      constructor
      · calc (a * st.K₁) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * st.K₁)ᴴ
            = a * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₁ * s₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul, hPushZ, smul_smul]
      · calc (a * st.K₂) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * st.K₂)ᴴ
            = a * (st.K₂ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₂ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₁ * s₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                rw [hZ.2, Matrix.mul_smul, Matrix.smul_mul, hPushZ, smul_smul]
    · rw [hSw] at hZ; simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at hZ ⊢
      constructor
      · calc (a * st.K₁) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * st.K₁)ᴴ
            = a * (st.K₁ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₁ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₁ * s₂) • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                rw [hZ.1, Matrix.mul_smul, Matrix.smul_mul, hPushH, smul_smul]
      · calc (a * st.K₂) * (pauliZ ⊗ₖ mediatorSupportProj D) * (a * st.K₂)ᴴ
            = a * (st.K₂ * (pauliZ ⊗ₖ mediatorSupportProj D) * st.K₂ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₁ * s₂) • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                rw [hZ.2, Matrix.mul_smul, Matrix.smul_mul, hPushH, smul_smul]
  · have hHc := st.hH_conj
    cases hSw : st.swapped
    · rw [hSw] at hHc; simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at hHc ⊢
      constructor
      · calc (a * st.K₁) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (a * st.K₁)ᴴ
            = a * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₂ * s₂) • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul, hPushH, smul_smul]
      · calc (a * st.K₂) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (a * st.K₂)ᴴ
            = a * (st.K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₂ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₂ * s₂) • (pauliZ ⊗ₖ mediatorSupportProj S') := by
                rw [hHc.2, Matrix.mul_smul, Matrix.smul_mul, hPushH, smul_smul]
    · rw [hSw] at hHc; simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at hHc ⊢
      constructor
      · calc (a * st.K₁) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (a * st.K₁)ᴴ
            = a * (st.K₁ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₁ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₂ * s₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                rw [hHc.1, Matrix.mul_smul, Matrix.smul_mul, hPushZ, smul_smul]
      · calc (a * st.K₂) * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * (a * st.K₂)ᴴ
            = a * (st.K₂ * ((1 : QMat) ⊗ₖ Hnorm H κ₀ D) * st.K₂ᴴ) * aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (st.ε₂ * s₁) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ S') := by
                rw [hHc.2, Matrix.mul_smul, Matrix.smul_mul, hPushZ, smul_smul]

private lemma tiltedWordState_step_alice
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
    (W : WMat) (hW : W ∈ ctx.G) (S : Finset M)
    (st : TiltedWordState H hH c r0 κ₀ sp W S)
    (a : Gate) (ha : localLiftA a ∈ ctx.G) :
    ∃ (S' : Finset M) (st' : TiltedWordState H hH c r0 κ₀ sp (localLiftA a * W) S'),
      (st.K₁ = st.K₂ → st'.K₁ = st'.K₂) ∧
      (st'.U_B = st.U_B) := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hDa | hGa
  · -- Class-D Alice gate: write `a = gᴴ * (g * a)` where BOTH `g * a` and `gᴴ` are G16!
    have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc a ha
      (fun v => (hDa v).1) (fun v => (hDa v).2)).1
    have hga : localLiftA (g * a) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg _ ha
    have hGA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (g * a) hga).1 :=
      g16_mul_classD ctx H hH hDiag hNe hKern hSlice hr c hc g a hg ha hG ⟨_, hU⟩ hga
    have hg' : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg').1 :=
      r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
    obtain ⟨S1, st1, hK1, hU1⟩ := tiltedWordState_step_alice_g16 ctx H hH hDiag hNe hKern hSlice hr
      c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 W hW S st (g * a) hga hGA
    have hW1 : localLiftA (g * a) * W ∈ ctx.G := ctx.hG_mul _ hga _ hW
    obtain ⟨S2, st2, hK2, hU2⟩ := tiltedWordState_step_alice_g16 ctx H hH hDiag hNe hKern hSlice hr
      c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 (localLiftA (g * a) * W) hW1 S1 st1 gᴴ hg' hG'
    have hEqW : localLiftA gᴴ * (localLiftA (g * a) * W) = localLiftA a * W := by
      have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      rw [← Matrix.mul_assoc, HeadlineShadowGQFTExclusion.localLiftA_mul, ← Matrix.mul_assoc, hgL, Matrix.one_mul]
    have hCast : ∀ {W₁ W₂ : WMat}, W₁ = W₂ →
        (st2' : TiltedWordState H hH c r0 κ₀ sp W₁ S2) →
        ∃ st2'' : TiltedWordState H hH c r0 κ₀ sp W₂ S2,
          st2''.K₁ = st2'.K₁ ∧ st2''.K₂ = st2'.K₂ ∧ st2''.U_B = st2'.U_B := by
      intro W₁ W₂ hEq st2'; subst hEq; exact ⟨st2', rfl, rfl, rfl⟩
    obtain ⟨st2', hK2'1, hK2'2, hU2'⟩ := hCast hEqW st2
    exact ⟨S2, st2', fun h => by rw [hK2'1, hK2'2]; exact hK2 (hK1 h), hU2'.trans (hU2.trans hU1)⟩
  · exact tiltedWordState_step_alice_g16 ctx H hH hDiag hNe hKern hSlice hr
      c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 W hW S st a ha hGa

/-! ### Part 4: Full Whole-Cell Closure (`G16_C1_TILTED_B_V2`) -/

/-- **Whole-Cell Discharge of `G16_C1_TILTED_B_V2` (`False`):** -/
theorem r3_g16_tiltedB_whole_cell_false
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
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hTilt : G16Cell3_TiltedB ctx) :
    False := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH c
  have hSqW := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr2 c hc r0 hr0 g hg hG
  dsimp only at hSqW
  set κ₀ : ℝ := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK e3Vec / 2
  have hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := hSqW
  obtain ⟨sp, hS12_ne, hS12_00, hS12_11⟩ :=
    r3_g16_tiltedB_reducedB_spectral_decomp ctx hSlice hr3 hTilt
  have hDich := r3_g16_tiltedB_word_bob_eigenbasis_dichotomy ctx H hH hDiag hNe hKern hSlice hr3
    c hc g hg hG word hWord hTilt sp
  -- Helper: prefix words stay in `ctx.G`:
  have hCircMem (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) : localCircuit w ∈ ctx.G := by
    induction w with
    | nil => simpa [localCircuit] using ctx.hG_one
    | cons l tail ih =>
      simp only [localCircuit]
      exact ctx.hG_mul _ (ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))) _ (hw l (List.mem_cons_self ..))
  -- Induct on `word` via `List.reverseRecOn` (since `localCircuit (u ++ [l]) = l.toMatrix * localCircuit u`)!
  have hFinal : ∃ (S : Finset M), Good4 H hH (largeWeight H hH c r0) S ∧
      ctx.T * Wproj (compSet H hH c) * ctx.Tᴴ = Wproj S := by
    rcases hDich with hBranch1 | hBranch2
    · -- BRANCH 1: all Bob letters in `word` are phase-uniform (`K₁ = K₂`)!
      have hInd : ∀ (w : List (LocalLetter B)), (∀ l ∈ w, l ∈ word) →
          ∃ (S : Finset M) (st : TiltedWordState H hH c r0 κ₀ sp (localCircuit w) S), st.K₁ = st.K₂ := by
        intro w
        refine List.reverseRecOn w ?_ ?_
        · intro _
          exact ⟨compSet H hH c, by simpa [localCircuit] using tiltedWordState_init H hH c hc r0 κ₀ sp false, rfl⟩
        · intro u l ih hSub
          obtain ⟨S, st, hKeq⟩ := ih (fun x hx => hSub x (List.mem_append_left _ hx))
          have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
          have hWu : localCircuit u ∈ ctx.G := hCircMem u (fun x hx => hWord x (hSub x (List.mem_append_left _ hx)))
          have hApp : localCircuit (u ++ [l]) = l.toMatrix * localCircuit u := by
            simp [localCircuit_append, localCircuit]
          rw [hApp]
          cases l with
          | siteA a =>
            obtain ⟨S', st', hK', _⟩ := tiltedWordState_step_alice ctx H hH hDiag hNe hKern hSlice hr2
              c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 (localCircuit u) hWu S st a (hWord _ hl_mem)
            exact ⟨S', st', hK' hKeq⟩
          | siteB b =>
            obtain ⟨spec, hUnif⟩ := hBranch1 b hl_mem
            exact tiltedWordState_step_bob_branch1 ctx H hH hDiag hNe hKern hSlice hr2 c r0 κ₀ g hg hG sp
              (localCircuit u) hWu S st hKeq b spec hUnif
      obtain ⟨S, st, _⟩ := hInd word (fun _ h => h)
      exact ⟨S, st.hGood, by simpa only [hT] using st.hMove⟩
    · -- BRANCH 2: all Bob letters in `word` permute `{P₁, P₂}`!
      have hInd : ∀ (w : List (LocalLetter B)), (∀ l ∈ w, l ∈ word) →
          ∃ (S : Finset M) (st : TiltedWordState H hH c r0 κ₀ sp (localCircuit w) S),
            (st.U_B * sp.P₁ * st.U_Bᴴ = sp.P₁ ∧ st.U_B * sp.P₂ * st.U_Bᴴ = sp.P₂) ∨
            (st.U_B * sp.P₁ * st.U_Bᴴ = sp.P₂ ∧ st.U_B * sp.P₂ * st.U_Bᴴ = sp.P₁) := by
        intro w
        refine List.reverseRecOn w ?_ ?_
        · intro _
          exact ⟨compSet H hH c, by simpa [localCircuit] using tiltedWordState_init H hH c hc r0 κ₀ sp true,
            Or.inl ⟨by simp [tiltedWordState_init], by simp [tiltedWordState_init]⟩⟩
        · intro u l ih hSub
          obtain ⟨S, st, hPermUB⟩ := ih (fun x hx => hSub x (List.mem_append_left _ hx))
          have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
          have hWu : localCircuit u ∈ ctx.G := hCircMem u (fun x hx => hWord x (hSub x (List.mem_append_left _ hx)))
          have hApp : localCircuit (u ++ [l]) = l.toMatrix * localCircuit u := by
            simp [localCircuit_append, localCircuit]
          rw [hApp]
          cases l with
          | siteA a =>
            obtain ⟨S', st', _, hUB'⟩ := tiltedWordState_step_alice ctx H hH hDiag hNe hKern hSlice hr2
              c hc r0 hr0 g hg hG κ₀ hκ₀_sq sp hS12_ne hS12_00 hS12_11 (localCircuit u) hWu S st a (hWord _ hl_mem)
            exact ⟨S', st', by rwa [hUB']⟩
          | siteB b =>
            obtain ⟨spec, hPermUb⟩ := hBranch2 b hl_mem
            have hSameSign := (r3_g16_tiltedB_monomial_bob_equal_edge_sign ctx H hH hDiag hNe hKern hSlice hr3
              c hc g b hg (hWord _ hl_mem) hG word hWord hT hTilt sp hS12_ne hS12_00 hS12_11 spec).1
            exact tiltedWordState_step_bob_branch2 ctx H hH hDiag hNe hKern hSlice hr2 c r0 κ₀ g hg hG sp
              (localCircuit u) hWu S st hPermUB b spec hSameSign hPermUb
      obtain ⟨S, st, _⟩ := hInd word (fun _ h => h)
      exact ⟨S, st.hGood, by simpa only [hT] using st.hMove⟩
  obtain ⟨S, hGood, hMove⟩ := hFinal
  have hCard : S.card ≤ 4 := by
    have h4 := r3_g16_good4_card_eq_four ctx H hH hDiag hNe hKern hSlice hr2 g hg hG (largeWeight H hH c r0) hGood
    omega
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr2 c hc g hg hG S hCard hMove

end SixBirdsQGGR.Verdict.G16Cell1Dev

namespace SixBirdsQGGR.Verdict

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16FinitePartition
open HeadlineShadowGQuantumB2R3G16ThreeCellPartition
open G16Cell1Dev

/-- **Whole-Cell Return for `G16_C1_TILTED_B_V2` (`hC1_TiltedB` callback of `g16_3cell_partition`):** -/
theorem g16_cell1_v2_close
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (ctx' : QuantumContext B)
    (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hg' : localLiftA g ∈ ctx'.G)
    (word' : List (LocalLetter B))
    (hr3' : Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3)
    (hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1)
    (hWord' : ∀ l ∈ word', l.toMatrix ∈ ctx'.G)
    (hT' : localCircuit word' = ctx'.T)
    (hTilt' : G16Cell3_TiltedB ctx') :
    False :=
  r3_g16_tiltedB_whole_cell_false ctx' H hH hDiag hNe hKern' hSlice' hr3' c hc g hg' hG' word' hWord' hT' hTilt'

/-- **2-Cell Remaining Return for `V2.V.ROWS.Q.3.G16` (Shrinking Frozen 3-Cell Partition to 2 Cells):** -/
theorem g16_2cells_remaining
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : Model)
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC2A_EqNonI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_NonI2 ctx' → False)
    (hC2B_EqI2 : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell3_EqB_I2 ctx' → False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  g16_3cell_partition m ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG word hWord hT
    (g16_cell1_v2_close H hH hDiag hNe c hc g) hC2A_EqNonI2 hC2B_EqI2

end SixBirdsQGGR.Verdict
