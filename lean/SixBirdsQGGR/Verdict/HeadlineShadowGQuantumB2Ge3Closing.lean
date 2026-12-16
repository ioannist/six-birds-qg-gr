import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing

open FrozenCarrier Semantics
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext
open HeadlineShadowGDecision
open HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2R12ClockedGraphs
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2FourVertexCore
open HeadlineShadowGQuantumB2FourVertexClose
open HeadlineShadowGQuantumB2ShiftedAndR2Close
open HeadlineShadowGQuantumB2Ge3Master
open HeadlineShadowGQuantumB2Ge3Unconditional
open HeadlineShadowGQuantumB2Ge3Final
open HeadlineShadowGQuantumB2Ge3ZeroWrapper
open HeadlineShadowGQuantumB2Ge3FinalClose
open HeadlineShadowGQuantumB2Ge3Finish

private theorem triangle_card_ge_three {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0) :
    3 ≤ Fintype.card M := by
  have hab' : a ≠ b := fun e => hab (e ▸ hDiag b)
  have hbc' : b ≠ c := fun e => hbc (e ▸ hDiag c)
  have hac' : a ≠ c := fun e => hca (e ▸ hDiag c)
  have hc : ({a, b, c} : Finset M).card = 3 := by simp [hab', hbc', hac']
  exact hc ▸ Finset.card_le_univ {a, b, c}

private theorem shifted_beta_pop_A_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (p0 p1 : ℝ)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (k : Qubit × B) :
    InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
  obtain ⟨he, δ, z, hL⟩ :=
    localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
  rw [he] at hL
  exact ⟨fun i => (δ i : ℂ), (z : ℂ), hL⟩

/-- The two-site matter probe forces the antipodal point when the opposite
site transports the involution to itself up to sign. Population probes then
exclude either signed transport or two diagonal cross rows on site A. -/
theorem ctx_shifted_betaA_false_of_signed_partner
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (Q : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hIPQ : ‖vecIP Q.u0p Q.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hQW : Q.Wᴴ * (Matrix.diagonal d + γ • H) * Q.W = (σ : ℂ) • (Matrix.diagonal d + γ • H))
    (hF : let G := Matrix.diagonal d + γ • H
      F.Wᴴ * G * F.W = G ∨ F.Wᴴ * G * F.W = -G ∨
        (∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
        (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) :
    False := by
  by_cases hAnti : ‖F.u0p 0‖ ^ 2 = 1 / 2 ∧
      (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) = 0 ∧
      F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0
  · obtain ⟨hHalf, _, hAnti⟩ := hAnti
    have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
    obtain ⟨hl, hr⟩ := ctx.hG_unit _ hg
    have hPop := shifted_beta_pop_A_in_L ctx H hH hDiag hNe hKern p0 p1 hMargA g hg
    have hRow := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern
      B0 B1 hIndep hω_r2 g hg 1 0).1
    rcases hF with hPlus | hMinus | ⟨hRow0, hRow1⟩
    · exact beta_antipodal_c_half_symW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
        d γ hγ hG hGsq hTrPp hTrPm hShift g (localLiftA_unitary_left g hl)
        (localLiftA_unitary_right g hr) F hIP hBeta hHalf hAnti hPlus hRow p0 p1 hp0 hp1 hpSum hPop
    · exact beta_antipodal_c_half_negSymW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
        d γ hγ hG hGsq hTrPp hTrPm hShift g (localLiftA_unitary_left g hl)
        (localLiftA_unitary_right g hr) F hIP hBeta hHalf hAnti hMinus hRow p0 p1 hp0 hp1 hpSum hPop
    · exact ctx_connected_beta_both_row_diagonal_antipodal_false_A ctx
        (triangle_card_ge_three H hDiag a b c hab hbc hca) H hDiag hConn a b hab d γ hγ hG hGsq
        hH hKern g hg F hIP hBeta hAnti hRow0 hRow1 p0 p1 hp0 hp1 hpSum hMargA
  · exact nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hKern w hω B0 B1 hIndep hω_r2
      p0 p1 hp0 hp1 hpSum hMargA g h hg hh F hIP hBeta Q hIPQ σ hσ hQW hAnti

/-- The transport and cross-row conditions of the mixed beta branch. -/
def HasMixedBetaTransport {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen G g) : Prop :=
  (∀ i j, i ≠ j → (F.Wᴴ * G * F.W) i j = 0) ∧
    ∃ r : Qubit, (∀ i j, i ≠ j → (gBlk g r 0 * (gBlk g r 1)ᴴ) i j = 0) ∧
      ∃ i j, i ≠ j ∧ (gBlk g (1 - r) 0 * (gBlk g (1 - r) 1)ᴴ) i j ≠ 0

private theorem shifted_beta_transport_cases {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hCol : InStrictB2L H ((gBlk g 0 1)ᴴ * gBlk g 1 1))
    (hNoRows : (∀ i j, i ≠ j → (F.Wᴴ * (Matrix.diagonal d + γ • H) * F.W) i j = 0) →
      (∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) →
      (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) → False)
    (hNoAnti : (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0) →
      (∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) →
      (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) → False) :
    let G := Matrix.diagonal d + γ • H
    F.Wᴴ * G * F.W = G ∨ F.Wᴴ * G * F.W = -G ∨ HasMixedBetaTransport G g F := by
  intro G
  rcases nonbipartite_shifted_active_beta_branch_dichotomy H hDiag hConn a b c hab hbc hca
      d γ hγ hG hGsq g F hIP hBeta hCol with
    (hPlus | hMinus) | ⟨hDiagW, hR0, hR1⟩ | ⟨_, hR0, hR1⟩ | ⟨hDiagW, hMixed⟩
  · exact Or.inl hPlus
  · exact Or.inr (Or.inl hMinus)
  · exact (hNoRows hDiagW hR0 hR1).elim
  · rcases beta_both_row_grams_diag_forces_symW_or_antipodal G hG hGsq g hgl
      (mul_eq_one_comm.mp hgl) F hIP hBeta hR0 hR1 with hPlus | hAnti
    · exact Or.inl hPlus
    · exact (hNoAnti hAnti hR0 hR1).elim
  · right; right
    refine ⟨hDiagW, ?_⟩
    rcases hMixed with ⟨hD, hND⟩ | ⟨hND, hD⟩
    · exact ⟨0, hD, by simpa using hND⟩
    · exact ⟨1, hD, by simpa using hND⟩

/-- If both relative phases of a shifted beta pair are nonantipodal, both
transports are diagonal and each gate has exactly one diagonal cross row. -/
theorem ctx_shifted_beta_pair_forces_mixed_transport_of_nonantipodal
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hActA : ¬ IsPassiveColSlice g 0) (hActB : ¬ IsPassiveColSlice h 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (Q : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIPF : ‖vecIP F.u0p F.u0m‖ < 1)
    (hIPQ : ‖vecIP Q.u0p Q.u0m‖ < 1)
    (hBetaF : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hBetaQ : ‖Q.u0p 0‖ ^ 2 = ‖Q.u0m 0‖ ^ 2)
    (hAntiF : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0)
    (hAntiQ : Q.u0p 0 * Q.u0m 1 + Q.u0p 1 * Q.u0m 0 ≠ 0) :
    let G := Matrix.diagonal d + γ • H
    HasMixedBetaTransport G g F ∧ HasMixedBetaTransport G h Q := by
  intro G
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  obtain ⟨_, hIndepB, hωB, _, _, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A0 := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A1 := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  have hGA := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
  have hGB := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hωB h hh 1 0).2
  have hCasesA := shifted_beta_transport_cases H hDiag hConn a b c hab hbc hca d γ hγ hG hGsq g
    (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) F hIPF hBetaF hGA
    (ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_A ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern B0 B1 hIndep hω_r2 g hg hActA F hIPF hBetaF)
    (fun hAnti _ _ => hAntiF hAnti)
  have hCasesB := shifted_beta_transport_cases H hDiag hConn a b c hab hbc hca d γ hγ hG hGsq h
    (localLiftB_unitary_left h (ctx.hG_unit _ hh).1) Q hIPQ hBetaQ hGB
    (ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_B ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern A0 A1 hIndepB hωB h hh hActB Q hIPQ hBetaQ)
    (fun hAnti _ _ => hAntiQ hAnti)
  have hNoSignedA (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (he : F.Wᴴ * G * F.W = (σ : ℂ) • G) : False :=
    nonbipartite_shifted_beta_siteB_arbitrary_W_nonantipodal_twoSite_false ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hKern w hw hω B0 B1 hIndep hω_r2
      p0 p1 hp0 hp1 hpSum hMargA g h hg hh F hIPF σ hσ he Q hIPQ hBetaQ
      (fun x => hAntiQ x.2.2)
  have hNoSignedB (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (he : Q.Wᴴ * G * Q.W = (σ : ℂ) • G) : False :=
    nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hKern w hω B0 B1 hIndep hω_r2
      p0 p1 hp0 hp1 hpSum hMargA g h hg hh F hIPF hBetaF Q hIPQ σ hσ he
      (fun x => hAntiF x.2.2)
  constructor
  · rcases hCasesA with e | e | hm
    · exact (hNoSignedA 1 (Or.inl rfl) (by simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul] using e)).elim
    · exact (hNoSignedA (-1) (Or.inr rfl) (by simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul] using e)).elim
    · exact hm
  · rcases hCasesB with e | e | hm
    · exact (hNoSignedB 1 (Or.inl rfl) (by simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul] using e)).elim
    · exact (hNoSignedB (-1) (Or.inr rfl) (by simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul] using e)).elim
    · exact hm

private theorem localCircuit_siteA_map {B : Type*} [Fintype B] [DecidableEq B]
    (gs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))) :
    localCircuit (gs.map LocalLetter.siteA) = localLiftA gs.reverse.prod := by
  induction gs with
  | nil => exact (localLiftA_one (M := Qubit × B)).symm
  | cons g gs ih =>
    rw [List.map_cons, localCircuit, ih, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul gs.reverse.prod g)

private theorem localCircuit_siteB_map {B : Type*} [Fintype B] [DecidableEq B]
    (hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))) :
    localCircuit (hs.map LocalLetter.siteB) = localLiftB hs.reverse.prod := by
  induction hs with
  | nil => exact (localLiftB_one (M := Qubit × B)).symm
  | cons h hs ih =>
    rw [List.map_cons, localCircuit, ih, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul hs.reverse.prod h)

open private swap_strict_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

open private gBlk_mul_zw from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

private theorem pure_prep_lifts
    {M : Type*} [Fintype M] [DecidableEq M]
    (g h : CMatrix (Qubit × M) (Qubit × M)) (A B : CMatrix Qubit Qubit) :
    localLiftB (h * (B ⊗ₖ (1 : CMatrix M M))) *
        localLiftA (g * (A ⊗ₖ (1 : CMatrix M M))) =
      (localLiftB h * localLiftA g) * ((A ⊗ₖ B) ⊗ₖ (1 : CMatrix M M)) := by
  have hA : localLiftA (A ⊗ₖ (1 : CMatrix M M)) =
      (A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M) := by
    ext ⟨⟨i,j⟩,m⟩ ⟨⟨k,l⟩,n⟩
    by_cases he : j = l <;>
      simp [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, he]
  have hB : localLiftB (B ⊗ₖ (1 : CMatrix M M)) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ B) ⊗ₖ (1 : CMatrix M M) := by
    ext ⟨⟨i,j⟩,m⟩ ⟨⟨k,l⟩,n⟩
    by_cases he : i = k <;>
      simp [localLiftB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, he]
  have hComm : Commute (localLiftB (B ⊗ₖ (1 : CMatrix M M))) (localLiftA g) := by
    show localLiftB (B ⊗ₖ (1 : CMatrix M M)) * localLiftA g =
      localLiftA g * localLiftB (B ⊗ₖ (1 : CMatrix M M))
    rw [hB]
    ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, localLiftA_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel, mul_comm]
  rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul,
      ← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]
  have hAB : localLiftB (B ⊗ₖ (1 : CMatrix M M)) *
      localLiftA (A ⊗ₖ (1 : CMatrix M M)) = (A ⊗ₖ B) ⊗ₖ (1 : CMatrix M M) := by
    rw [hB, hA, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one]
  calc
    _ = localLiftB h * (localLiftB (B ⊗ₖ (1 : CMatrix M M)) * localLiftA g) *
        localLiftA (A ⊗ₖ (1 : CMatrix M M)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hComm.eq]
      simp only [Matrix.mul_assoc, hAB]

private theorem pure_product_then_second_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (ψ φ : Qubit → ℂ)
    (hψ : ∑ a : Qubit, star (ψ a) * ψ a = 1)
    (hφ : ∑ b : Qubit, star (φ b) * φ b = 1)
    (hω : ∀ a b c d : Qubit, ctx.ω.matrix (a,b) (c,d) =
      (ψ a * star (ψ c)) * (φ b * star (φ d)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftB h * localLiftA g) * (ctx.ω.matrix ⊗ₖ ρ) *
        (localLiftB h * localLiftA g)ᴴ))).PosSemidef := by
  let M := Qubit × B
  let A : CMatrix Qubit Qubit := Matrix.of fun a c => if c = 0 then ψ a else 0
  let P : CMatrix Qubit Qubit := Matrix.of fun b d => if d = 0 then φ b else 0
  let g' := g * (A ⊗ₖ (1 : CMatrix M M))
  let h' := h * (P ⊗ₖ (1 : CMatrix M M))
  let τ : CMatrix Qubit Qubit := Matrix.vecMulVec ψ (star ψ)
  have hτTr : Matrix.trace τ = 1 := by simpa [τ, Matrix.trace, Matrix.diag_apply, mul_comm] using hψ
  have hωS (a b c d : Qubit) : ctx.swap.ω.matrix (a,b) (c,d) =
      φ a * star (φ c) * τ b d := by
    change ctx.ω.matrix (b,a) (d,c) = _
    rw [hω]
    simp [τ, Matrix.vecMulVec_apply, mul_comm]
  have hPass : IsPassiveColSlice h' 0 := by
    have hBlock (b : Qubit) :
        gBlk h' b 0 = ∑ c : Qubit, φ c • gBlk h b c := by
      have hMat (c : Qubit) : gBlk (P ⊗ₖ (1 : CMatrix M M)) c 0 = φ c • 1 := by
        ext i j
        simp [gBlk, P, Matrix.kroneckerMap_apply, Matrix.smul_apply]
      dsimp only [h']
      rw [gBlk_mul_zw, hMat, hMat, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one, Fin.sum_univ_two]
    intro a b i j hij
    rw [hBlock, hBlock]
    exact ctx_pure_slice_connected_ge3_gram_diag ctx.swap H hH hDiag hNe
      (swap_strict_kernel ctx H hKern) r hCard φ hφ τ hτTr hωS h hh a b i j hij
  let w : Path → ℝ := fun p => if p = (0,0) then 1 else 0
  let D := Matrix.diagonal (fun p => (w p : ℂ))
  let W := localLiftB h * localLiftA g
  let W' := localLiftB h' * localLiftA g'
  let L := A ⊗ₖ P
  have hD : L * D * Lᴴ = ctx.ω.matrix := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [hω]
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      L, A, P, D, w, Fintype.sum_prod_type]
    ring
  have hPrep : (L ⊗ₖ (1 : CMatrix M M)) * (D ⊗ₖ ρ) *
      (L ⊗ₖ (1 : CMatrix M M))ᴴ = ctx.ω.matrix ⊗ₖ ρ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hD]
  have hW : W' = W * (L ⊗ₖ (1 : CMatrix M M)) := pure_prep_lifts g h A P
  have hOut : W' * (D ⊗ₖ ρ) * W'ᴴ = W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ := by
    rw [hW, Matrix.conjTranspose_mul, ← hPrep]
    simp only [Matrix.mul_assoc]
  have hPass' : ∀ a b, w (a,b) ≠ 0 → IsPassiveColSlice h' b := by
    intro a b hn
    have hb : (a,b) = (0,0) := by
      by_contra he
      exact hn (if_neg he)
    have hb0 : b = 0 := congrArg Prod.snd hb
    rw [hb0]
    exact hPass
  have hP := isPSDProductSum_ppt (twoSite_diag_second_passive_sep w
    (fun p => by by_cases he : p = (0,0) <;> simp [w, he]) g' h' hPass' ρ hρ)
  change (Classification.partialTranspose (partialTraceRight (W' * (D ⊗ₖ ρ) * W'ᴴ))).PosSemidef at hP
  rwa [hOut] at hP

private theorem localLiftB_reverse_prod_mem
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G) :
    localLiftB hs.reverse.prod ∈ ctx.G := by
  induction hs with
  | nil =>
    simpa only [List.reverse_nil, List.prod_nil, localLiftB_one] using ctx.hG_one
  | cons h hs ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton,
      ← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]
    exact ctx.hG_mul _ (ih fun k hk => hh k (List.mem_cons_of_mem h hk)) _
      (hh h List.mem_cons_self)

/-- Arbitrary pure product inputs have PPT outputs in both two-block
orders on a strict graph with a component of size at least three. -/
theorem ctx_strictB2_r1_pure_product_two_blocks_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (ψ φ : Qubit → ℂ)
    (hψ : ∑ a : Qubit, star (ψ a) * ψ a = 1)
    (hφ : ∑ b : Qubit, star (φ b) * φ b = 1)
    (hω : ∀ a b c d : Qubit, ctx.ω.matrix (a, b) (c, d) =
      (ψ a * star (ψ c)) * (φ b * star (φ d)))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (firstA : Bool)
    (hg : ∀ g ∈ gs, localLiftA g ∈ ctx.G)
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let wsA := gs.map LocalLetter.siteA
    let wsB := hs.map LocalLetter.siteB
    let W := localCircuit (if firstA then wsA ++ wsB else wsB ++ wsA)
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  cases firstA
  · have hωS (a b c d : Qubit) : ctx.swap.ω.matrix (a, b) (c, d) =
        (φ a * star (φ c)) * (ψ b * star (ψ d)) := by
      change ctx.ω.matrix (b, a) (d, c) = _
      rw [hω, mul_comm]
    have hMem : ∀ g ∈ gs, localLiftB g ∈ ctx.swap.G := by
      intro g hIn
      change swapWholeMatrix (localLiftB g) ∈ ctx.G
      rw [localLiftB_swap]
      exact hg g hIn
    have hLast : localLiftB gs.reverse.prod ∈ ctx.swap.G :=
      localLiftB_reverse_prod_mem ctx.swap gs hMem
    have hP := pure_product_then_second_ppt ctx.swap H hH hDiag hNe
      (swap_strict_kernel ctx H hKern) r hCard φ ψ hφ hψ hωS hs.reverse.prod gs.reverse.prod hLast ρ hρ
    let W := localCircuit (hs.map LocalLetter.siteB ++ gs.map LocalLetter.siteA)
    let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)
    have hW : localCircuit (hs.map LocalLetter.siteA ++ gs.map LocalLetter.siteB) =
        swapWholeMatrix W := by
      dsimp [W]
      rw [localCircuit_append, localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map,
        localCircuit_siteB_map, localCircuit_siteA_map, swapWholeMatrix_mul, localLiftA_swap,
        localLiftB_swap]
    have hOut : partialTraceRight (swapWholeMatrix W * (ctx.swap.ω.matrix ⊗ₖ ρ) *
        (swapWholeMatrix W)ᴴ) = swapPathMatrix R := by
      have hKr : ctx.swap.ω.matrix ⊗ₖ ρ = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρ) := rfl
      rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      rfl
    rw [← hW, localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map] at hOut
    rw [hOut] at hP
    change (Classification.partialTranspose R).PosSemidef
    have hPT : Classification.partialTranspose R =
        (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rfl
    rw [hPT]
    exact (hP.submatrix (Equiv.prodComm Qubit Qubit)).transpose
  · simp only [ite_true]
    rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map]
    exact pure_product_then_second_ppt ctx H hH hDiag hNe hKern r hCard ψ φ hψ hφ hω
      gs.reverse.prod hs.reverse.prod (localLiftB_reverse_prod_mem ctx hs hh) ρ hρ

/-- Native GIE exclusion for the pure two-block circuit. -/
theorem ctx_strictB2_r1_pure_product_two_blocks_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (ψ φ : Qubit → ℂ)
    (hψ : ∑ a : Qubit, star (ψ a) * ψ a = 1)
    (hφ : ∑ b : Qubit, star (φ b) * φ b = 1)
    (hω : ∀ a b c d : Qubit, ctx.ω.matrix (a, b) (c, d) =
      (ψ a * star (ψ c)) * (φ b * star (φ d)))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (firstA : Bool)
    (hg : ∀ g ∈ gs, localLiftA g ∈ ctx.G)
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : let wsA := gs.map LocalLetter.siteA
      let wsB := hs.map LocalLetter.siteB
      let W := localCircuit (if firstA then wsA ++ wsB else wsB ++ wsA)
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ.matrix) * Wᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_strictB2_r1_pure_product_two_blocks_ppt ctx H hH hDiag hNe hKern r hCard
    ψ φ hψ hφ hω gs hs firstA hg hh ρ.matrix ρ.positive

/-- Arbitrary-length pure circuits with at most one site change are PPT
in either order on a strict graph with a component of size at least three. -/
theorem ctx_strictB2_r1_pure_two_blocks_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (a b : Qubit)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p : Path => if p = (a, b) then (1 : ℂ) else 0))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (firstA : Bool)
    (hg : ∀ g ∈ gs, localLiftA g ∈ ctx.G)
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let wsA := gs.map LocalLetter.siteA
    let wsB := hs.map LocalLetter.siteB
    let W := localCircuit (if firstA then wsA ++ wsB else wsB ++ wsA)
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let ψ : Qubit → ℂ := fun i => if i = a then 1 else 0
  let φ : Qubit → ℂ := fun j => if j = b then 1 else 0
  have hψ : ∑ i : Qubit, star (ψ i) * ψ i = 1 := by simp [ψ]
  have hφ : ∑ j : Qubit, star (φ j) * φ j = 1 := by simp [φ]
  have hProd (i j k l : Qubit) : ctx.ω.matrix (i, j) (k, l) =
      ψ i * star (ψ k) * (φ j * star (φ l)) := by
    by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = a <;>
      by_cases hl : l = b <;> simp_all [ψ, φ, Matrix.diagonal_apply, Prod.mk.injEq] <;> grind
  exact ctx_strictB2_r1_pure_product_two_blocks_ppt ctx H hH hDiag hNe hKern r hCard
    ψ φ hψ hφ hProd gs hs firstA hg hh ρ hρ

/-- Native GIE exclusion for the pure two-block circuit. -/
theorem ctx_strictB2_r1_pure_two_blocks_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (a b : Qubit)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p : Path => if p = (a, b) then (1 : ℂ) else 0))
    (gs hs : List (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (firstA : Bool)
    (hg : ∀ g ∈ gs, localLiftA g ∈ ctx.G)
    (hh : ∀ h ∈ hs, localLiftB h ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : let wsA := gs.map LocalLetter.siteA
      let wsB := hs.map LocalLetter.siteB
      let W := localCircuit (if firstA then wsA ++ wsB else wsB ++ wsA)
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ.matrix) * Wᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_strictB2_r1_pure_two_blocks_ppt ctx H hH hDiag hNe hKern r hCard
    a b hω gs hs firstA hg hh ρ.matrix ρ.positive

open private inStrictB2L_sub from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

open private alpha_diagonal_grams shadow_shifted_form scalar_beta_product_population_path_false from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

private theorem scalar_anticommutator_of_odd_row
    {M : Type} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (i j : M) (hij : i ≠ j) (hEdge : H i j ≠ 0)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G K : CMatrix M M) (hGH : G = Matrix.diagonal d + γ • H)
    (hGG : G * G = 1) (hKK : K * K = 1)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (hReg : Function.Injective (fun X : CMatrix M M => (G - K * G * K) * X))
    (hY : InStrictB2L H (G * K * G - (K * G * K) * K * (K * G * K))) :
    ∃ u : ℂ, (1 / 2 : ℂ) • (G * K + K * G) = u • (1 : CMatrix M M) := by
  let T := K * G * K
  let Y := G * K * G - T * K * T
  have hKKT (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hKK, one_mul]
  have hGGT (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hGG, one_mul]
  have hTT : T * T = 1 := by simp only [T, Matrix.mul_assoc, hKKT, hGGT, hKK]
  have hKT : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hKK, one_mul]
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, hKK, mul_one]
  have hInter : G * Y + Y * T = 0 := by
    simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hGGT, hTT, mul_one, hTK]
    abel
  obtain ⟨e, α, he⟩ := shadow_shifted_form H Y d γ hγ hY
  rw [← hGH] at he
  have hD : ∀ m : M, e m = -α * t m := by
    intro m
    obtain ⟨n, hmn, hHmn⟩ := connected_has_incident_edge H hConn i j hij hEdge m
    have hHnm : H n m ≠ 0 := (graphAdj_symm H hH ⟨hmn, hHmn⟩).2
    have hGnm : G n m ≠ 0 := by
      rw [hGH, Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn.symm, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero hγ hHnm
    have hf := congrFun (congrFun hInter n) m
    rw [he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hGG,
      show T = Matrix.diagonal t from ht, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.mul_diagonal] at hf
    simp only [Matrix.smul_apply, Matrix.one_apply_ne hmn.symm, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hmn.symm] at hf
    have hz : G n m * (e m + α * t m) = 0 := by linear_combination hf
    linear_combination (mul_eq_zero.mp hz).resolve_left hGnm
  have hYeq : Y = α • (G - T) := by
    rw [he, show T = Matrix.diagonal t from ht]
    ext m n
    by_cases h : m = n
    · subst n
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, hD]
      ring
    · simp [Matrix.diagonal_apply_ne _ h]
  have hFact : (G - T) * (G * K + K * G) = Y := by
    have hCancel : T * (K * G) = K := by rw [← hTK, ← Matrix.mul_assoc, hTT, one_mul]
    have hSwap : T * (G * K) = T * K * T := by rw [← hKT, ← Matrix.mul_assoc]
    calc
      (G - T) * (G * K + K * G) =
          (G * (G * K) + G * (K * G)) - (T * (G * K) + T * (K * G)) := by
        rw [Matrix.sub_mul, Matrix.mul_add G, Matrix.mul_add T]
      _ = Y := by
        rw [hGGT, hCancel, hSwap]
        dsimp only [Y]
        rw [Matrix.mul_assoc G K G]
        abel
  have hEq : G * K + K * G = α • (1 : CMatrix M M) := by
    apply hReg
    change (G - T) * (G * K + K * G) = (G - T) * (α • (1 : CMatrix M M))
    rw [hFact, hYeq, Matrix.mul_smul, mul_one]
  exact ⟨(1 / 2 : ℂ) * α, by rw [hEq, smul_smul]⟩

private theorem odd_row_in_shadow_of_same_sign_edges
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G K : CMatrix M M) (hGH : G = Matrix.diagonal d + γ • H)
    (hGG : G * G = 1) (hKK : K * K = 1)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (hEdge : ∀ i j, i ≠ j → t i = t j → H i j ≠ 0)
    (R : CMatrix M M) (hR : InStrictB2L H R) (z : ℂ) (hz : z ≠ 0)
    (hOdd : R - K * R * K = z • (G * K * G - (K * G * K) * K * (K * G * K))) :
    InStrictB2L H (G * K * G - (K * G * K) * K * (K * G * K)) := by
  let T := K * G * K
  let A := G - T
  let S := G * K + K * G
  let Y := G * K * G - T * K * T
  have hKKT (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hKK, one_mul]
  have hGGT (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGG, one_mul]
  have hTT : T * T = 1 := by simp only [T, Matrix.mul_assoc, hKKT, hGGT, hKK]
  have hKT : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hKK, one_mul]
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, hKK, mul_one]
  have hYseq : Y = A * S := by
    have hCancel : T * (K * G) = K := by rw [← hTK, ← Matrix.mul_assoc, hTT, one_mul]
    have hSwap : T * (G * K) = T * K * T := by rw [← hKT, ← Matrix.mul_assoc]
    symm
    calc
      A * S = (G * (G * K) + G * (K * G)) - (T * (G * K) + T * (K * G)) := by
        simp only [A, S, Matrix.sub_mul, Matrix.mul_add]
        abel
      _ = Y := by
        rw [hGGT, hCancel, hSwap]
        dsimp only [Y]
        rw [Matrix.mul_assoc G K G]
        abel
  have hSG : Commute G S := by
    show G * (G * K + K * G) = (G * K + K * G) * G
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hGGT, hGG, mul_one, add_comm]
  have hST : Commute T S := by
    show T * (G * K + K * G) = (G * K + K * G) * T
    rw [← hKT, ← hTK]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T T K,
      hTT, mul_one, one_mul, add_comm]
  have hSY : Commute A Y := by rw [hYseq]; exact (Commute.refl A).mul_right (hSG.sub_left hST)
  obtain ⟨e, c, hRform⟩ := shadow_shifted_form H R d γ hγ hR
  rw [← hGH] at hRform
  let D := Matrix.diagonal e
  let E := K * D * K
  have hDZ : D - E = z • Y - c • A := by
    change R - K * R * K = z • Y at hOdd
    rw [hRform] at hOdd
    change D + c • G - K * (D + c • G) * K = z • Y at hOdd
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at hOdd
    change D + c • G - (E + c • T) = z • Y at hOdd
    rw [← hOdd]
    dsimp only [A]
    module
  have hComm : Commute A (D - E) := by
    rw [hDZ]
    exact (hSY.smul_right z).sub_right ((Commute.refl A).smul_right c)
  have hTD : T * D = D * T := by
    rw [show T = Matrix.diagonal t from ht]
    simp only [D, Matrix.diagonal_mul_diagonal, mul_comm]
  have hGE : G * E = E * G := by
    calc
      G * E = (G * K) * D * K := by simp only [E, Matrix.mul_assoc]
      _ = K * (T * D) * K := by rw [← hKT, Matrix.mul_assoc K T D]
      _ = E * G := by rw [hTD]; simp only [E, Matrix.mul_assoc, hTK]
  have hComEq : G * D - D * G + (T * E - E * T) = 0 := by
    have he := hComm.eq
    change (G - T) * (D - E) = (D - E) * (G - T) at he
    simp only [Matrix.mul_sub, Matrix.sub_mul, hGE, hTD] at he
    calc
      _ = (G * D - D * T - (E * G - T * E)) -
          (D * G - E * G - (D * T - E * T)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have heClass (i j : M) (hte : t i = t j) : e i = e j := by
    by_cases h : i = j
    · rw [h]
    have hne : G i j ≠ 0 := by
      rw [hGH, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, zero_add, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero hγ (hEdge i j h hte)
    have he := congrFun (congrFun hComEq i) j
    simp only [D, show T = Matrix.diagonal t from ht, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, hte] at he
    have hz : G i j * (e i - e j) = 0 := by linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)
  have hSigns (i : M) : t i = 1 ∨ t i = -1 := by
    have he := congrFun (congrFun hTT i) i
    simp only [show T = Matrix.diagonal t from ht, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at he
    exact sq_eq_one_iff.mp (by rwa [sq])
  have hDform : ∃ u v : ℂ, D = u • (1 : CMatrix M M) + v • T := by
    let i₀ : M := Classical.choice ‹Nonempty M›
    by_cases h : ∀ i, t i = t i₀
    · refine ⟨e i₀, 0, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst j; simp [D, heClass i i₀ (h i)]
      · simp [D, hij]
    · push_neg at h
      obtain ⟨i₁, hi₁⟩ := h
      let v := (e i₀ - e i₁) / (t i₀ - t i₁)
      let u := e i₀ - v * t i₀
      have hν : v * (t i₀ - t i₁) = e i₀ - e i₁ := div_mul_cancel₀ _ (sub_ne_zero.mpr hi₁.symm)
      have hval (i : M) : e i = u + v * t i := by
        have hCase : t i = t i₀ ∨ t i = t i₁ := by
          rcases hSigns i with he | he <;> rcases hSigns i₀ with h₀ | h₀ <;>
            rcases hSigns i₁ with h₁ | h₁ <;> simp_all
        rcases hCase with he | he
        · rw [heClass i i₀ he, he]
          dsimp [u]
          ring
        · rw [heClass i i₁ he, he]
          dsimp only [u]
          linear_combination hν
      refine ⟨u, v, ?_⟩
      rw [show T = Matrix.diagonal t from ht]
      ext i j
      by_cases h : i = j
      · subst j; simpa [D, Matrix.add_apply, Matrix.smul_apply] using hval i
      · simp [D, h]
  obtain ⟨u, v, hDE⟩ := hDform
  have hEform : E = u • (1 : CMatrix M M) + v • G := by
    simp only [E, hDE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hKK, hKT, Matrix.mul_assoc G K K, mul_one]
  rw [hDE, hEform] at hDZ
  have hEq : z • Y = (c - v) • A := by
    rw [← sub_add_cancel (z • Y) (c • A), ← hDZ]
    dsimp only [A]
    module
  have hGL : InStrictB2L H G := ⟨d, γ, hGH⟩
  have hTL : InStrictB2L H T := ⟨t, 0, by simpa only [zero_smul, add_zero] using ht⟩
  have hL := inStrictB2L_smul (c - v) (inStrictB2L_sub hGL hTL)
  change InStrictB2L H ((c - v) • A) at hL
  rw [← hEq] at hL
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using inStrictB2L_smul z⁻¹ hL

/-- The balanced alpha marginal isolates the odd transport row when
the beta block norms agree or its diagonal sign classes contain all internal edges. -/
theorem ctx_alpha_mixed_beta_false_of_injective_difference
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (i j k : Qubit × B) (hik : i ≠ k) (hij : H i j ≠ 0) (hkj : H k j ≠ 0)
    (d dA : (Qubit × B) → ℂ) (γ γA : ℂ) (hγ : γ ≠ 0) (hγA : γA ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hGA : (Matrix.diagonal dA + γA • H).IsHermitian)
    (hGAsq : (Matrix.diagonal dA + γA • H) * (Matrix.diagonal dA + γA • H) = 1)
    (hTrA0 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal dA + γA • H) 0)).re)
    (hTrA1 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal dA + γA • H) 1)).re)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : IsShiftedAlphaWitness (Matrix.diagonal dA + γA • H) g)
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h)
    (hCases : Q.r * Q.r = Q.s * Q.s ∨
      let T := Q.K * (Matrix.diagonal d + γ • H) * Q.K
      ∀ i j, i ≠ j → T i i = T j j → H i j ≠ 0)
    (hReg : let G := Matrix.diagonal d + γ • H
      Function.Injective (fun X : CMatrix (Qubit × B) (Qubit × B) => (G - Q.K * G * Q.K) * X)) :
    False := by
  let M := Qubit × B
  let G := Matrix.diagonal d + γ • H
  let GA := Matrix.diagonal dA + γA • H
  let K := Q.K
  let V := Q.V
  let T := K * G * K
  have hNe : H ≠ 0 := fun e => hij (by rw [e]; rfl)
  have hij' : i ≠ j := fun e => hij (e ▸ hDiag j)
  let p (a : Qubit) := w (a, 0) + w (a, 1)
  let q (b : Qubit) := w (0, b) + w (1, b)
  have hMargA (a b : Qubit) : matterMarginalA ctx.ω.matrix a b =
      if a = b then (if a = 0 then (p 0 : ℂ) else (p 1 : ℂ)) else 0 := by
    by_cases e : a = b
    · subst b
      fin_cases a <;> simp [hω, matterMarginalA, Fin.sum_univ_two, p]
    · simp [hω, matterMarginalA, e]
  have hMargB (a b : Qubit) : matterMarginalB ctx.ω.matrix a b =
      if a = b then (q a : ℂ) else 0 := by
    by_cases e : a = b <;> simp [hω, matterMarginalB, Fin.sum_univ_two, e, q]
  have hpSum : p 0 + p 1 = 1 := by
    have he := ctx.ω.trace_one
    rw [hω] at he
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two] at he
    dsimp only [p]
    exact_mod_cast he
  obtain ⟨r, h0, h1⟩ := alpha_diagonal_grams GA hGA hGAsq g F
  obtain ⟨_, F, hIP, hp, hm, _, hW⟩ := F
  have hBal := alpha_active_pop_forces_p_half H hDiag hConn dA γA hγA hGA hGAsq hTrA0 hTrA1
    g F hIP hp hm (hW 0) (hW 1) (p 0) (p 1) (add_nonneg (hw _) (hw _))
    (add_nonneg (hw _) (hw _)) hpSum
    (shifted_beta_pop_A_in_L ctx H hH hDiag hNe hKern (p 0) (p 1) hMargA g hg)
  let x (b : Qubit) := (w (0, b) : ℂ) - (w (1, b) : ℂ)
  have hx : x 1 = -x 0 := by
    have he : p 0 = p 1 := hBal.1.trans hBal.2.1.symm
    have he' : ((p 0 : ℝ) : ℂ) = (p 1 : ℂ) := congrArg Complex.ofReal he
    simp only [p, Complex.ofReal_add] at he'
    dsimp [x]
    linear_combination he'
  have hxne : x 0 ≠ 0 := by
    intro he
    have he' : x 1 = 0 := by rw [hx, he, neg_zero]
    have h0 : w (0, 0) = w (1, 0) := by exact_mod_cast sub_eq_zero.mp he
    have h1 : w (0, 1) = w (1, 1) := by exact_mod_cast sub_eq_zero.mp he'
    exact hDet (by rw [h0, h1, mul_comm, sub_self])
  let z₀ : ℂ := (Q.r : ℂ) * (Q.r : ℂ)
  let z₁ : ℂ := (Q.s : ℂ) * (Q.s : ℂ)
  have hNz : z₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.hr) (Complex.ofReal_ne_zero.mpr Q.hr)
  have hSum : z₀ + z₁ ≠ 0 := by
    dsimp only [z₀, z₁]
    exact_mod_cast (add_pos_of_pos_of_nonneg (mul_self_pos.mpr Q.hr) (mul_self_nonneg Q.s)).ne'
  let R := z₀ • (Vᴴ * GA * V) - z₁ • (K * (Vᴴ * GA * V) * K)
  let X := Vᴴ * GA * V
  have hGram (b : Qubit) :
      (w (0, b) : ℂ) • ((gBlk g r 0)ᴴ * gBlk g r 0) +
      (w (1, b) : ℂ) • ((gBlk g r 1)ᴴ * gBlk g r 1) =
      (1 / 2 : ℂ) • ((q b : ℂ) • (1 : CMatrix M M) + x b • GA) := by
    rw [h0, h1]
    simp only [invSectorP, q, x, Complex.ofReal_add, smul_add, smul_sub, smul_smul]
    module
  have hhProbe := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh r r
    (Q.row 0) (Q.row 0)
  rw [hGram 0, hGram 1, Q.h00, Q.h01] at hhProbe
  have hProbeEq :
      (Q.c00 • V)ᴴ * ((1 / 2 : ℂ) • ((q 0 : ℂ) • (1 : CMatrix M M) + x 0 • GA)) * (Q.c00 • V) +
      (Q.c01 • (V * K))ᴴ * ((1 / 2 : ℂ) • ((q 1 : ℂ) • (1 : CMatrix M M) + x 1 • GA)) *
        (Q.c01 • (V * K)) =
      (1 / 2 : ℂ) • ((z₀ * (q 0 : ℂ) + z₁ * (q 1 : ℂ)) • (1 : CMatrix M M) + x 0 • R) := by
    have hPull (c : ℂ) (U Y : CMatrix M M) :
        (c • U)ᴴ * ((1 / 2 : ℂ) • Y) * (c • U) =
          (star c * c / 2) • (Uᴴ * Y * U) := by
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ring
    have hStar00 : star Q.c00 * Q.c00 = z₀ := Q.hn00
    have hStar01 : star Q.c01 * Q.c01 = z₁ := Q.hn01
    rw [hPull, hPull, hStar00, hStar01]
    have hUnit : (V * K)ᴴ * (V * K) = 1 := by
      rw [Matrix.conjTranspose_mul, show Kᴴ = K from Q.hK, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᴴ V, show Vᴴ * V = 1 from Q.hV, one_mul, Q.hKsq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show Vᴴ * V = 1 from Q.hV, hUnit]
    have hConj : (V * K)ᴴ * GA * (V * K) = K * X * K := by
      simp only [X, Matrix.conjTranspose_mul, show Kᴴ = K from Q.hK, Matrix.mul_assoc]
    rw [hConj, show Vᴴ * GA * V = X from rfl, hx]
    dsimp only [R, X]
    module
  change InStrictB2L H _ at hhProbe
  rw [hProbeEq] at hhProbe
  have hScalar : InStrictB2L H ((z₀ * (q 0 : ℂ) + z₁ * (q 1 : ℂ)) • (1 : CMatrix M M)) := by
    refine ⟨fun _ => z₀ * (q 0 : ℂ) + z₁ * (q 1 : ℂ), 0, ?_⟩
    ext a b
    by_cases e : a = b <;> simp [e]
  have hIn : InStrictB2L H R := by
    have hScale := inStrictB2L_smul 2 hhProbe
    rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at hScale
    have hSub := inStrictB2L_sub hScale hScalar
    rw [add_comm, add_sub_cancel_right] at hSub
    simpa only [smul_smul, inv_mul_cancel₀ hxne, one_smul] using inStrictB2L_smul (x 0)⁻¹ hSub
  let a := γA / γ
  let D := Matrix.diagonal (fun m => dA m - a * d m)
  have ha : a ≠ 0 := div_ne_zero hγA hγ
  have hShift : GA = D + a • G := by
    have hA : a * γ = γA := div_mul_cancel₀ _ hγ
    ext u v
    by_cases e : u = v
    · subst v
      simp only [GA, D, G, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(H u u) * hA
    · simp only [GA, D, G, Matrix.add_apply, Matrix.diagonal_apply_ne _ e, Matrix.smul_apply,
        smul_eq_mul, zero_add]
      linear_combination -(H u v) * hA
  obtain ⟨e, he⟩ := Q.hDdiag
  change V * K * Vᴴ = Matrix.diagonal e at he
  have hDV : K * (Vᴴ * D * V) * K = Vᴴ * D * V := by
    have hComm : (V * K * Vᴴ) * D = D * (V * K * Vᴴ) := by
      rw [he, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext l
      exact mul_comm _ _
    have hVV (Z : CMatrix M M) : V * (Vᴴ * Z) = Z := by
      rw [← Matrix.mul_assoc, mul_eq_one_comm.mp Q.hV, one_mul]
    have hCV := congrArg (fun Z : CMatrix M M => Vᴴ * Z * V) hComm
    have hLeft (Z : CMatrix M M) : Vᴴ * (V * Z) = Z := by
      rw [← Matrix.mul_assoc, Q.hV, one_mul]
    have hC : K * (Vᴴ * D * V) = (Vᴴ * D * V) * K := by
      simpa only [Matrix.mul_assoc, hLeft, hVV, show Vᴴ * V = 1 from Q.hV, mul_one] using hCV
    rw [hC, Matrix.mul_assoc, show K * K = 1 from Q.hKsq, mul_one]
  have hX : X = Vᴴ * D * V + (a * Q.ε) • (G * K * G) := by
    simp only [X, hShift, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      show Vᴴ * G * V = Q.ε • (G * K * G) from Q.hConj, smul_smul]
  have hEqY : X - K * X * K = (a * Q.ε) • (G * K * G - T * K * T) := by
    have hKK (Z : CMatrix M M) : K * (K * Z) = Z := by rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
    have hTK : K * (G * K * G) * K = T * K * T := by
      simp only [T, Matrix.mul_assoc, hKK]
    let D' := Vᴴ * D * V
    let Y := G * K * G
    let b := a * Q.ε
    have hExpand : K * (D' + b • Y) * K = D' + b • (T * K * T) := by
      calc
        K * (D' + b • Y) * K = (K * D' + K * (b • Y)) * K :=
          congrArg (fun Z => Z * K) (Matrix.mul_add K D' (b • Y))
        _ = K * D' * K + K * (b • Y) * K := Matrix.add_mul _ _ _
        _ = D' + b • (T * K * T) := by
          rw [hDV, Matrix.mul_smul K b Y, Matrix.smul_mul, hTK]
    rw [hX, hExpand]
    dsimp only [D', Y, b]
    module
  have hε : Q.ε ≠ 0 := fun he => by have hh := Q.hε; simp [he] at hh
  obtain ⟨t, ht⟩ := Q.hTdiag
  have hL : InStrictB2L H (G * K * G - T * K * T) := by
    rcases hCases with hEq | hEdges
    · have he : z₁ = z₀ := by dsimp only [z₁, z₀]; exact_mod_cast hEq.symm
      have hR : R = z₀ • (X - K * X * K) := by
        change z₀ • X - z₁ • (K * X * K) = _
        rw [he, smul_sub]
      rw [hR, hEqY, smul_smul] at hIn
      simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hNz (mul_ne_zero ha hε)), one_smul]
        using inStrictB2L_smul (z₀ * (a * Q.ε))⁻¹ hIn
    · have hKK (Z : CMatrix M M) : K * (K * Z) = Z := by rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
      have hXK : K * (K * X * K) * K = X := by
        simp only [Matrix.mul_assoc, show K * K = 1 from Q.hKsq, mul_one, hKK]
      have hOdd : R - K * R * K =
          ((z₀ + z₁) * (a * Q.ε)) • (G * K * G - T * K * T) := by
        have hKR : K * R * K = z₀ • (K * X * K) - z₁ • X := by
          change K * (z₀ • X - z₁ • (K * X * K)) * K = _
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul K z₀ X,
            Matrix.mul_smul K z₁ (K * X * K), Matrix.smul_mul, Matrix.smul_mul, hXK]
        rw [hKR]
        calc
          _ = (z₀ + z₁) • (X - K * X * K) := by
            change z₀ • X - z₁ • (K * X * K) - (z₀ • (K * X * K) - z₁ • X) = _
            module
          _ = _ := by rw [hEqY, smul_smul]
      exact odd_row_in_shadow_of_same_sign_edges H d γ hγ G K rfl hGsq Q.hKsq t ht
        (fun i j hij he => hEdges i j hij (by
          change T i i = T j j
          simpa only [show T = Matrix.diagonal t from ht, Matrix.diagonal_apply_eq] using he))
        R hIn _ (mul_ne_zero hSum (mul_ne_zero ha hε)) hOdd
  obtain ⟨u, hu⟩ := scalar_anticommutator_of_odd_row H hH hConn i j hij' hij d γ hγ G K rfl
    hGsq Q.hKsq t ht hReg hL
  have hq0 : 0 < q 0 := by
    by_contra! h
    have h0 : w (0, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
    have h1 : w (1, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
    exact hDet (by simp [h0, h1])
  exact scalar_beta_product_population_path_false ctx H G hH hDiag i j k hik hij hkj
    d γ hγ rfl hG.eq hGsq hKern q hq0 (add_nonneg (hw _) (hw _)) hMargB h hh Q u hu

open HeadlineShadowGQuantumB2ConnectedGe3

private theorem det_four (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
      A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
      A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
      A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
      A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
      A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
      A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change
      (-1 : ℂ) ^ 0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
      A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
      A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    + (-1 : ℂ) ^ 1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
      A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + (-1 : ℂ) ^ 2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
      A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    + (-1 : ℂ) ^ 3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
      A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
      A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) = _
  ring

private theorem tilted_sub_sign_det_ne_zero
    (cs sn ct st : ℝ) (hCS : cs ^ 2 + sn ^ 2 = 1) (hCT : ct ^ 2 + st ^ 2 = 1)
    (hcs : cs ≠ 0) (hsn : sn ≠ 0) (hst : st ≠ 0)
    (t : Fin 4 → ℂ) (ht : ∀ i, t i = 1 ∨ t i = -1) (htr : ∑ i, t i = 0) :
    (tiltedGt cs sn ct st - Matrix.diagonal t).det ≠ 0 := by
  let c : ℂ := ct
  let u : ℂ := (st : ℂ) * cs
  let v : ℂ := (st : ℂ) * sn
  have hGsum : c ^ 2 + u ^ 2 + v ^ 2 = 1 := by
    have a : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hCS
    have b : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast hCT
    dsimp only [c, u, v]
    linear_combination (st : ℂ) ^ 2 * a + b
  have hct0 : c - 1 ≠ 0 := sub_ne_zero.mpr (fun he => by
    change (ct : ℂ) = 1 at he
    have he' : ct = 1 := by exact_mod_cast he
    nlinarith [sq_pos_of_ne_zero hst])
  have hct1 : c + 1 ≠ 0 := fun he => by
    have he' : c = -1 := by linear_combination he
    change (ct : ℂ) = -1 at he'
    have hr : ct = -1 := by exact_mod_cast he'
    nlinarith [sq_pos_of_ne_zero hst]
  have hu : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hst) (Complex.ofReal_ne_zero.mpr hcs)
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hst) (Complex.ofReal_ne_zero.mpr hsn)
  have hTable : tiltedGt cs sn ct st - Matrix.diagonal t =
      !![c - t 0, 0, u, v; 0, c - t 1, -v, u; u, -v, -c - t 2, 0; v, u, 0, -c - t 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltedGt, weightedSignedC4H, weightedSignedC4Zbip, c, u, v]
  rw [hTable, det_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  rcases ht 0 with ht0 | ht0 <;> rcases ht 1 with ht1 | ht1 <;>
    rcases ht 2 with ht2 | ht2 <;> rcases ht 3 with ht3 | ht3 <;>
    norm_num [Fin.sum_univ_four, ht0, ht1, ht2, ht3] at htr
  all_goals simp only [ht0, ht1, ht2, ht3, sub_neg_eq_add]
  all_goals have hFour : (4 : ℂ) ≠ 0 := by norm_num
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hct0)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 + 3 - 4 * c) * hGsum)
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hv)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 - 1) * hGsum)
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hu)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 - 1) * hGsum)
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hu)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 - 1) * hGsum)
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hv)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 - 1) * hGsum)
  · intro hz
    exact (mul_ne_zero hFour (pow_ne_zero 2 hct1)) (by
      linear_combination hz - (c ^ 2 + u ^ 2 + v ^ 2 + 3 + 4 * c) * hGsum)

private theorem weightedSignedC4Gauge_diagonal
    {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (C : WeightedSignedC4Gauge M H) (d : M → ℂ) :
    C.toCanon (Matrix.diagonal d) = Matrix.diagonal (fun i => d (C.e i)) := by
  ext i j
  rw [C.toCanon_apply]
  by_cases e : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    calc
      star (C.φ i) * d (C.e i) * C.φ i = d (C.e i) * (C.φ i * star (C.φ i)) := by ring
      _ = d (C.e i) := by rw [C.hφ, mul_one]
  · simp only [Matrix.diagonal_apply_ne _ (C.e.injective.ne e), Matrix.diagonal_apply_ne _ e,
      mul_zero, zero_mul]

private theorem weightedSignedC4Gauge_trace
    {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (C : WeightedSignedC4Gauge M H) (A : CMatrix M M) :
    Matrix.trace (C.toCanon A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp C.e (fun i => A i i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [C.toCanon_apply]
  calc
    star (C.φ i) * A (C.e i) (C.e i) * C.φ i =
        A (C.e i) (C.e i) * (C.φ i * star (C.φ i)) := by ring
    _ = A (C.e i) (C.e i) := by rw [C.hφ, mul_one]

private theorem weightedSignedC4Gauge_injective
    {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (C : WeightedSignedC4Gauge M H) : Function.Injective C.toCanon := by
  have hφ (i : Fin 4) : C.φ i ≠ 0 := by
    intro e
    simpa [e] using C.hφ i
  intro X Y hEq
  ext i j
  have h := congrFun (congrFun hEq (C.e.symm i)) (C.e.symm j)
  simp only [C.toCanon_apply, Equiv.apply_symm_apply] at h
  exact mul_left_cancel₀ (star_ne_zero.mpr (hφ _)) (mul_right_cancel₀ (hφ _) h)

private theorem weightedSignedC4_axis_difference_and_same_sign_edges
    {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (C : WeightedSignedC4Gauge M H)
    (G K : CMatrix M M) (hK : K * K = 1)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon G = tiltedGt C.cs C.sn ct st)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t) (hGs : G * G = 1) :
    Function.Injective (fun X : CMatrix M M => (G - K * G * K) * X) ∧
      (t (C.e 0) ≠ t (C.e 1) → ∀ i j, i ≠ j → t i = t j → H i j ≠ 0) := by
  let s : Fin 4 → ℂ := t ∘ C.e
  have hTs : Matrix.diagonal t * Matrix.diagonal t = 1 := by
    rw [← ht]
    have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hK, one_mul]
    have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hGs, one_mul]
    simp only [Matrix.mul_assoc, hKK, hGG, hK]
  have hSign (i : Fin 4) : s i = 1 ∨ s i = -1 := by
    have he := congrFun (congrFun hTs (C.e i)) (C.e i)
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at he
    exact sq_eq_one_iff.mp (by rw [sq]; exact he)
  have hTr : ∑ i, s i = 0 := by
    change Matrix.trace (Matrix.diagonal (fun i => t (C.e i))) = 0
    rw [← weightedSignedC4Gauge_diagonal C t, weightedSignedC4Gauge_trace, ← ht,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hK, one_mul, ← weightedSignedC4Gauge_trace C G, hAxis]
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_four]
  have hDet := tilted_sub_sign_det_ne_zero C.cs C.sn ct st C.hcs hct C.hcs_ne C.hsn_ne hst s hSign hTr
  have hSub : C.toCanon (G - K * G * K) = tiltedGt C.cs C.sn ct st - Matrix.diagonal s := by
    rw [ht, sub_eq_add_neg, ← neg_one_smul ℂ (Matrix.diagonal t), C.toCanon_add, C.toCanon_smul,
      hAxis, weightedSignedC4Gauge_diagonal, neg_one_smul, ← sub_eq_add_neg]
    rfl
  refine ⟨?_, ?_⟩
  · intro X Y he
    have hEq := congrArg C.toCanon he
    rw [C.toCanon_mul, C.toCanon_mul, hSub] at hEq
    let D := tiltedGt C.cs C.sn ct st - Matrix.diagonal s
    have hEq' : C.toCanon X = C.toCanon Y := by
      have h := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => D⁻¹ * A) hEq
      change D⁻¹ * (D * C.toCanon X) = D⁻¹ * (D * C.toCanon Y) at h
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hDet), one_mul] using h
    exact weightedSignedC4Gauge_injective C hEq'
  · intro hSplit i j hij hijSign hZero
    have h01 : s 0 ≠ s 1 := hSplit
    have hPair : s 0 + s 1 = 0 := by
      rcases hSign 0 with h0 | h0 <;> rcases hSign 1 with h1 | h1 <;>
        norm_num [h0, h1] at h01 <;> norm_num [h0, h1]
    have h23 : s 2 ≠ s 3 := by
      intro he
      rw [Fin.sum_univ_four] at hTr
      have hz : (2 : ℂ) * s 2 = 0 := by linear_combination hTr - hPair + he
      have hs : s 2 = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
      rcases hSign 2 with h | h <;> rw [hs] at h <;> norm_num at h
    let x := C.e.symm i
    let y := C.e.symm j
    have hxy : x ≠ y := C.e.symm.injective.ne hij
    have hsxy : s x = s y := by simpa [s, x, y, Function.comp_def] using hijSign
    have hEdge : weightedSignedC4H C.cs C.sn x y ≠ 0 := by
      revert hxy hsxy
      generalize x = x'
      generalize y = y'
      intro hxy hsxy
      fin_cases x' <;> fin_cases y'
      all_goals first
        | exact (hxy rfl).elim
        | exact (h01 hsxy).elim
        | exact (h01 hsxy.symm).elim
        | exact (h23 hsxy).elim
        | exact (h23 hsxy.symm).elim
        | exact Complex.ofReal_ne_zero.mpr C.hcs_ne
        | exact Complex.ofReal_ne_zero.mpr C.hsn_ne
        | exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr C.hsn_ne)
    have hEq : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
    have h := congrFun (congrFun hEq x) y
    have hx : C.e x = i := C.e.apply_symm_apply i
    have hy : C.e y = j := C.e.apply_symm_apply j
    rw [C.toCanon_apply, hx, hy, hZero, mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul] at h
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα) hEdge) h.symm

/-- On weighted signed C₄, an alpha cannot pair with a mixed involution
beta of equal block norms or with mixed diagonal signs across a graph side.
Their tilted axes may differ. -/
theorem ctx_weightedSignedC4_alpha_mixed_beta_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d dA : (Qubit × B) → ℂ) (γ γA : ℂ) (hγ : γ ≠ 0) (hγA : γA ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hGA : (Matrix.diagonal dA + γA • H).IsHermitian)
    (hGAsq : (Matrix.diagonal dA + γA • H) * (Matrix.diagonal dA + γA • H) = 1)
    (hTrA0 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal dA + γA • H) 0)).re)
    (hTrA1 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal dA + γA • H) 1)).re)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon (Matrix.diagonal d + γ • H) = tiltedGt C.cs C.sn ct st)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : IsShiftedAlphaWitness (Matrix.diagonal dA + γA • H) g)
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h)
    (hCase : Q.r * Q.r = Q.s * Q.s ∨
      let T := Q.K * (Matrix.diagonal d + γ • H) * Q.K
      T (C.e 0) (C.e 0) ≠ T (C.e 1) (C.e 1)) :
    False := by
  have hHc : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
  have hEdge (i : Fin 4) (hi : weightedSignedC4H C.cs C.sn i 2 ≠ 0) : H (C.e i) (C.e 2) ≠ 0 := by
    intro he
    have he' := congrFun (congrFun hHc i) 2
    rw [C.toCanon_apply, he, mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul] at he'
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα) hi) he'.symm
  have h02 := hEdge 0 (by
    change (C.cs : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr C.hcs_ne)
  have h12 := hEdge 1 (by
    change -(C.sn : ℂ) ≠ 0
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr C.hsn_ne))
  obtain ⟨t, ht⟩ := Q.hTdiag
  obtain ⟨hReg, hEdges⟩ := weightedSignedC4_axis_difference_and_same_sign_edges C
    (Matrix.diagonal d + γ • H) Q.K Q.hKsq ct st hct hst hAxis t ht hGsq
  have hCases : Q.r * Q.r = Q.s * Q.s ∨
      let T := Q.K * (Matrix.diagonal d + γ • H) * Q.K
      ∀ i j, i ≠ j → T i i = T j j → H i j ≠ 0 := by
    rcases hCase with he | he
    · exact Or.inl he
    · have hSplit : t (C.e 0) ≠ t (C.e 1) := by
        simpa only [ht, Matrix.diagonal_apply_eq] using he
      exact Or.inr (by simpa only [ht, Matrix.diagonal_apply_eq] using (hEdges hSplit))
  exact ctx_alpha_mixed_beta_false_of_injective_difference ctx H hH hDiag hConn
    (C.e 0) (C.e 2) (C.e 1) (C.e.injective.ne (by decide)) h02 h12 d dA γ γA hγ hγA
    hG hGsq hGA hGAsq hTrA0 hTrA1 hKern w hw hω hDet g h hg hh F Q hCases hReg

open private mul_ketBra_left ketBra_mul_herm_right ketBra_apply_f from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final
open private diagonal_marginal_pop_readout from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

private def betaSectorSign (p : Qubit) : ℂ := if p = 0 then 1 else -1

private theorem sector_mul_axis {M : Type} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (hA : A * A = 1) (p : Qubit) :
    invSectorP A p * A = betaSectorSign p • invSectorP A p := by
  fin_cases p
  · simp [invSectorP, betaSectorSign, Matrix.add_mul, hA, add_comm]
  · change invSectorP A 1 * A = (-1 : ℂ) • invSectorP A 1
    simp only [invSectorP, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hA, neg_one_smul]
    module

private theorem commute_invSectorP_right {M : Type} [Fintype M] [DecidableEq M]
    {A B : CMatrix M M} (h : Commute A B) (p : Qubit) :
    Commute A (invSectorP B p) := by
  fin_cases p
  · exact ((Commute.one_right A).add_right h).smul_right _
  · exact ((Commute.one_right A).sub_right h).smul_right _

private theorem ketBra_pair_smul {M : Type} (a b : ℂ) (v w : M → ℂ) :
    ketBra (a • v) (b • w) = (a * star b) • ketBra v w := by
  ext i j
  simp only [ketBra_apply_f, Pi.smul_apply, smul_eq_mul, star_mul',
    Matrix.smul_apply]
  ring


private theorem diagonal_axis_population_row
    {M : Type} [Fintype M] [DecidableEq M]
    (G K T : CMatrix M M) (hTh : T.IsHermitian) (hTs : T * T = 1)
    (ev : M → ℝ) (hev : ∀ i, ev i ≠ 2 ∧ ev i ≠ -2)
    (hTS : Commute T (Matrix.diagonal fun i => (ev i : ℂ)))
    (hKS : Commute K (Matrix.diagonal fun i => (ev i : ℂ)))
    (hGS : Commute G (Matrix.diagonal fun i => (ev i : ℂ)))
    (hSum : G + T = Matrix.diagonal (fun i => (ev i : ℂ)) * K)
    (hAnti : T * K + K * T = Matrix.diagonal (fun i => (ev i : ℂ)))
    (v : M → ℂ) (e : ℂ) (he : e = 1 ∨ e = -1) (hKv : K.mulVec v = e • v)
    (α β χ : ℂ) (hβ : β ≠ 0)
    (E : CMatrix M M)
    (hE : E = α • ketBra v v + β • ketBra (G.mulVec v) (G.mulVec v) +
      χ • ketBra (T.mulVec v) (T.mulVec v))
    (D : CMatrix M M) (hDT : Commute D T) (c : ℂ) (hL : E = D + c • G) :
    ∃ a : ℂ, (Matrix.diagonal fun i => (ev i : ℂ)).mulVec v = a • v := by
  let S := Matrix.diagonal (fun i => (ev i : ℂ))
  let Q := invSectorP T
  have hOff {A : CMatrix M M} (hA : Commute A S) {i j : M} (hij : ev i ≠ ev j) :
      A i j = 0 := by
    have h := congrFun (congrFun hA.eq i) j
    change (A * S) i j = (S * A) i j at h
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact (mul_eq_zero.mp (show ((ev i : ℂ) - (ev j : ℂ)) * A i j = 0 by linear_combination -h)).resolve_left
      (sub_ne_zero.mpr (fun eq => hij (Complex.ofReal_injective eq)))
  have hQ (t : Qubit) : Commute (Q t) S := (commute_invSectorP_right hTS.symm t).symm
  have hQt (t : Qubit) : Q t * T = betaSectorSign t • Q t := sector_mul_axis T hTs t
  have hGv : G.mulVec v = e • S.mulVec v - T.mulVec v := by
    have hh := congrArg (fun A : CMatrix M M => A.mulVec v) hSum
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hKv, Matrix.mulVec_smul] at hh
    exact eq_sub_of_add_eq hh
  have hProjection (t : Qubit) (i : M) :
      (Q t).mulVec (G.mulVec v) i = (e * (ev i : ℂ) - betaSectorSign t) * (Q t).mulVec v i := by
    have hh : (Q t).mulVec (T.mulVec v) = betaSectorSign t • (Q t).mulVec v := by
      rw [Matrix.mulVec_mulVec, hQt, Matrix.smul_mulVec]
    rw [hGv, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hQ t).eq,
      ← Matrix.mulVec_mulVec, hh]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, S, Matrix.mulVec_diagonal]
    ring
  have hSupport (m : M) (hm : v m ≠ 0) (t : Qubit) :
      ∃ i : M, ev i = ev m ∧ (Q t).mulVec v i ≠ 0 := by
    by_contra! hn
    let u (i : M) := if ev i = ev m then v i else 0
    have hu : u ≠ 0 := fun he => hm (by simpa [u] using congrFun he m)
    have hMask {A : CMatrix M M} (hA : Commute A S) (i : M) :
        A.mulVec u i = if ev i = ev m then A.mulVec v i else 0 := by
      rw [Matrix.mulVec, dotProduct]
      by_cases hi : ev i = ev m
      · simp only [if_pos hi]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : ev j = ev m
        · simp [u, hj]
        · simp [hOff hA (fun eq => hj (eq.symm.trans hi)), u]
      · simp only [if_neg hi]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : ev j = ev m
        · simp [hOff hA (hj ▸ hi), u]
        · simp [u, hj]
    have hQz : (Q t).mulVec u = 0 := by
      funext i
      rw [hMask (hQ t)]
      by_cases hi : ev i = ev m <;> simp [hi, hn]
    have hTu : T.mulVec u = -(betaSectorSign t) • u := by
      have hsum : Q 0 + Q 1 = 1 := invSectorP_sum T
      have hdiff : Q 0 - Q 1 = T := invSectorP_sub_eq T
      have h := congrArg (fun A : CMatrix M M => A.mulVec u) hsum
      have hD := congrArg (fun A : CMatrix M M => A.mulVec u) hdiff
      simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h
      simp only [Matrix.sub_mulVec] at hD
      fin_cases t
      · change (Q 0).mulVec u = 0 at hQz
        rw [hQz, zero_add] at h
        rw [← hD, hQz, zero_sub, h]
        simp [betaSectorSign]
      · change (Q 1).mulVec u = 0 at hQz
        rw [hQz, add_zero] at h
        rw [← hD, hQz, sub_zero, h]
        simp [betaSectorSign]
    have hKu : K.mulVec u = e • u := by
      funext i
      rw [hMask hKS, congrFun hKv i]
      by_cases hi : ev i = ev m <;> simp [u, hi]
    have hSu : S.mulVec u = (ev m : ℂ) • u := by
      funext i
      simp only [S, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : ev i = ev m <;> simp [u, hi]
    have hAct := congrArg (fun A : CMatrix M M => A.mulVec u) hAnti
    change (T * K + K * T).mulVec u = S.mulVec u at hAct
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hKu, hTu,
      Matrix.mulVec_smul, smul_smul, hSu, ← add_smul] at hAct
    have hCoeff : e * -betaSectorSign t + -betaSectorSign t * e = (ev m : ℂ) :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hAct, sub_self])).resolve_right hu)
    have hRe := congrArg Complex.re hCoeff
    fin_cases t <;> rcases he with rfl | rfl <;>
      norm_num [betaSectorSign, Complex.add_re, Complex.mul_re] at hRe
    all_goals first
      | exact (hev m).1 (by linarith)
      | exact (hev m).2 (by linarith)
  have hCoeffs (i j : M) (t u : Qubit) (ht : t ≠ u) (hij : ev i ≠ ev j)
      (hi : (Q t).mulVec v i ≠ 0) (hj : (Q u).mulVec v j ≠ 0) :
      α + β * ((e * (ev i : ℂ) - betaSectorSign t) *
        star (e * (ev j : ℂ) - betaSectorSign u)) +
        χ * (betaSectorSign t * star (betaSectorSign u)) = 0 := by
    have hD : Q t * D * Q u = 0 := by
      have hd : Q t * D = D * Q t := (commute_invSectorP_right hDT t).symm.eq
      have hOrth : Q t * Q u = 0 := invSectorP_orth T hTs _ _ ht
      rw [hd, Matrix.mul_assoc, hOrth, mul_zero]
    have hCross : (Q t * G * Q u) i j = 0 :=
      hOff (((hQ t).mul_left hGS).mul_left (hQ u)) hij
    have hEq : (Q t * E * Q u) i j = 0 := by
      rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hD,
        zero_add, Matrix.smul_apply, hCross, smul_zero]
    have hQu : (Q u)ᴴ = Q u := (invSectorP_herm T hTh u).eq
    have hTv (t : Qubit) : (Q t).mulVec (T.mulVec v) = betaSectorSign t • (Q t).mulVec v := by
      rw [Matrix.mulVec_mulVec, hQt, Matrix.smul_mulVec]
    rw [hE] at hEq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_ketBra_left, ketBra_mul_herm_right (Q u) hQu, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ketBra_apply_f, hProjection, hTv, Pi.smul_apply, star_mul'] at hEq
    have hfactor :
        (α + β * ((e * (ev i : ℂ) - betaSectorSign t) *
          star (e * (ev j : ℂ) - betaSectorSign u)) +
          χ * (betaSectorSign t * star (betaSectorSign u))) *
        ((Q t).mulVec v i * star ((Q u).mulVec v j)) = 0 := by linear_combination hEq
    exact (mul_eq_zero.mp hfactor).resolve_right (mul_ne_zero hi (star_ne_zero.mpr hj))
  by_cases hz : v = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨m, hm⟩ : ∃ m, v m ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨ev m, ?_⟩
  funext n
  change (S.mulVec v) n = ((ev m : ℂ) • v) n
  by_cases hn : v n = 0
  · simp [S, Matrix.mulVec_diagonal, hn]
  have hmn : ev m = ev n := by
    by_contra hne
    obtain ⟨i0, hi0, hn0⟩ := hSupport m hm 0
    obtain ⟨i1, hi1, hn1⟩ := hSupport m hm 1
    obtain ⟨j0, hj0, hm0⟩ := hSupport n hn 0
    obtain ⟨j1, hj1, hm1⟩ := hSupport n hn 1
    have h0 := hCoeffs i0 j1 0 1 (by decide) (by rwa [hi0, hj1]) hn0 hm1
    have h1 := hCoeffs i1 j0 1 0 (by decide) (by rwa [hi1, hj0]) hn1 hm0
    have heS : star e = e := by rcases he with rfl | rfl <;> simp
    simp [betaSectorSign, hi0, hi1, hj0, hj1, star_sub, star_mul', heS] at h0 h1
    have hc : (2 * e * ((ev m : ℂ) - (ev n : ℂ))) * β = 0 := by
      linear_combination h0 - h1
    have hen : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hen)
      (sub_ne_zero.mpr (fun hh => hne (Complex.ofReal_injective hh)))) hβ) hc
  simp [S, Matrix.mulVec_diagonal, hmn]

private theorem hermitian_axis_population_row
    {M : Type} [Fintype M] [DecidableEq M]
    (G K T S : CMatrix M M) (hTh : T.IsHermitian) (hTs : T * T = 1)
    (hSh : S.IsHermitian)
    (hExtreme : ∀ u : M → ℂ, (S * S).mulVec u = (4 : ℂ) • u → u = 0)
    (hTS : Commute T S) (hKS : Commute K S) (hGS : Commute G S)
    (hSum : G + T = S * K) (hAnti : T * K + K * T = S)
    (v : M → ℂ) (e : ℂ) (he : e = 1 ∨ e = -1) (hKv : K.mulVec v = e • v)
    (α β χ : ℂ) (hβ : β ≠ 0) (E : CMatrix M M)
    (hE : E = α • ketBra v v + β • ketBra (G.mulVec v) (G.mulVec v) +
      χ • ketBra (T.mulVec v) (T.mulVec v))
    (D : CMatrix M M) (hDT : Commute D T) (c : ℂ) (hL : E = D + c • G) :
    ∃ a : ℂ, S.mulVec v = a • v := by
  let U : CMatrix M M := hSh.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (CMatrix M M) (star hSh.eigenvectorUnitary)
  let ev := hSh.eigenvalues
  let F := Matrix.diagonal (fun i => (ev i : ℂ))
  have hF : φ S = F := hSh.conjStarAlgAut_star_eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  have hφ (A : CMatrix M M) : φ A = Uᴴ * A * U :=
    Unitary.conjStarAlgAut_star_apply hSh.eigenvectorUnitary A
  let f (w : M → ℂ) := Uᴴ.mulVec w
  have hf : Function.Injective f := by
    intro x y h
    have hz := congrArg U.mulVec h
    simpa only [f, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using hz
  have hfv (A : CMatrix M M) (w : M → ℂ) : f (A.mulVec w) = (φ A).mulVec (f w) := by
    rw [hφ]
    simp only [f, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, mul_one]
  have hfs (z : ℂ) (w : M → ℂ) : f (z • w) = z • f w := Matrix.mulVec_smul _ _ _
  have hKet (x y : M → ℂ) : φ (ketBra x y) = ketBra (f x) (f y) := by
    rw [hφ, mul_ketBra_left]
    ext i j
    simp only [ketBra_apply_f, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      f, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hSq : φ (S * S) = F * F := by rw [map_mul, hF]
  have hev (i : M) : ev i ≠ 2 ∧ ev i ≠ -2 := by
    have h4 (r : ℝ) (hr : ev i = r) (hrSq : (r : ℂ) * r = 4) : False := by
      let w : M → ℂ := Pi.single i 1
      let u := U.mulVec w
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hSh.eigenvectorUnitary
      have hw : f u = w := by
        simp only [f, u, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have huw : (S * S).mulVec u = (4 : ℂ) • u := by
        apply hf
        rw [hfv, hfs, hSq, hw, Matrix.diagonal_mul_diagonal]
        funext j
        rw [Matrix.mulVec_diagonal]
        by_cases hj : j = i
        · subst j
          simp [w, hr, hrSq]
        · simp [w, hj]
      have hz := congrFun (congrArg f (hExtreme u huw)) i
      simp [hw, f, w] at hz
    exact ⟨fun hi => h4 2 hi (by norm_num), fun hi => h4 (-2) hi (by norm_num)⟩
  have hcomm {A B : CMatrix M M} (h : Commute A B) : Commute (φ A) (φ B) := by
    change φ A * φ B = φ B * φ A
    rw [← map_mul, ← map_mul, h.eq]
  have hT : (φ T).IsHermitian := by
    change star (φ T) = φ T
    rw [← map_star, Matrix.star_eq_conjTranspose, hTh.eq]
  have hT2 : φ T * φ T = 1 := by rw [← map_mul, hTs, map_one]
  have hG' : Commute (φ G) F := hF ▸ hcomm hGS
  have hK' : Commute (φ K) F := hF ▸ hcomm hKS
  have hT' : Commute (φ T) F := hF ▸ hcomm hTS
  have hSum' : φ G + φ T = F * φ K := by rw [← map_add, hSum, map_mul, hF]
  have hAnti' : φ T * φ K + φ K * φ T = F := by rw [← map_mul, ← map_mul, ← map_add, hAnti, hF]
  have hKv' : (φ K).mulVec (f v) = e • f v := by rw [← hfv, hKv, hfs]
  have hE' : φ E = α • ketBra (f v) (f v) +
      β • ketBra ((φ G).mulVec (f v)) ((φ G).mulVec (f v)) +
      χ • ketBra ((φ T).mulVec (f v)) ((φ T).mulVec (f v)) := by
    rw [hE]
    simp only [map_add, map_smul, hKet, hfv]
  have hL' : φ E = φ D + c • φ G := by rw [hL, map_add, map_smul]
  obtain ⟨a, ha⟩ := diagonal_axis_population_row (φ G) (φ K) (φ T) hT hT2 ev hev hT' hK' hG'
    hSum' hAnti' (f v) e he hKv' α β χ hβ (φ E) hE' (φ D) (hcomm hDT) c hL'
  exact ⟨a, hf (by rw [hfv, hF, hfs]; exact ha)⟩

private theorem ctx_mixed_beta_involution_false_of_injective_difference
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (i j k : Qubit × B) (hik : i ≠ k) (hij : H i j ≠ 0) (hkj : H k j ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G : CMatrix (Qubit × B) (Qubit × B)) (hG' : G = Matrix.diagonal d + γ • H)
    (hG : Gᴴ = G) (hGsq : G * G = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ) (hq0 : 0 < q 0) (hq1 : 0 ≤ q 1)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (Q : MixedBetaInvolutionBlocks G h)
    (hReg : Function.Injective (fun X : CMatrix (Qubit × B) (Qubit × B) => (G - Q.K * G * Q.K) * X)) :
    False := by
  let M := Qubit × B
  let K := Q.K
  let V := Q.V
  let T := K * G * K
  let S := G * K + K * G
  have hKh : Kᴴ = K := Q.hK
  have hKsq : K * K = 1 := Q.hKsq
  have hVV : Vᴴ * V = 1 := Q.hV
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hVV
  have hKK (X : CMatrix M M) : K * (K * X) = X := by
    rw [← Matrix.mul_assoc, hKsq, one_mul]
  have hGG (X : CMatrix M M) : G * (G * X) = X := by
    rw [← Matrix.mul_assoc, hGsq, one_mul]
  have hTh : Tᴴ = T := by simp only [T, Matrix.conjTranspose_mul, hG, hKh, Matrix.mul_assoc]
  have hTs : T * T = 1 := by simp only [T, Matrix.mul_assoc, hKK, hGG, hKsq]
  have hSh : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hG, hKh, add_comm]
  have hSG : Commute S G := by
    show S * G = G * S
    simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hGG, hGsq, mul_one, add_comm]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hKK, hKsq, mul_one, add_comm]
  have hTS : Commute T S := (hSK.symm.mul_left hSG.symm).mul_left hSK.symm
  have hSum : G + T = S * K := by
    simp only [S, T, Matrix.add_mul, Matrix.mul_assoc G K K, hKsq, mul_one]
  have hAnti : T * K + K * T = S := by
    simp only [S, T, Matrix.mul_assoc, hKK, hKsq, mul_one, add_comm]
  have hExtreme (u : M → ℂ) (hu : (S * S).mulVec u = (4 : ℂ) • u) : u = 0 := by
    have hSsq : S * S = (G + T) * (G + T) := by
      have hKSum : Commute K (G + T) := by
        show K * (G + T) = (G + T) * K
        simp only [T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hKK, hKsq, mul_one, add_comm]
      have hRight : (G + T) * K = S := by rw [hSum, Matrix.mul_assoc, hKsq, mul_one]
      calc
        _ = (G + T) * K * ((G + T) * K) := by simp only [hRight]
        _ = _ := by
          rw [Matrix.mul_assoc (G + T), ← Matrix.mul_assoc K, hKSum.eq,
            Matrix.mul_assoc (G + T) K K, hKsq, mul_one]
    have hComp : (G - T) * (G - T) = (4 : ℂ) • 1 - S * S := by
      rw [hSsq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hGsq, hTs]
      module
    have hInject : Function.Injective (G - T).mulVec :=
      Matrix.mul_right_injective_iff_mulVec_injective.mp hReg
    apply hInject
    apply hInject
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hComp,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_self]
  obtain ⟨t, ht⟩ := Q.hTdiag
  change T = Matrix.diagonal t at ht
  obtain ⟨e, he⟩ := Q.hDdiag
  change V * K * Vᴴ = Matrix.diagonal e at he
  have hESq : Matrix.diagonal e * Matrix.diagonal e = 1 := by
    rw [← he, Matrix.mul_assoc (V * K) Vᴴ (V * K * Vᴴ),
      Matrix.mul_assoc V K Vᴴ, ← Matrix.mul_assoc Vᴴ V (K * Vᴴ), hVV, one_mul,
      Matrix.mul_assoc, hKK, hVV']
  have heSign (l : M) : e l = 1 ∨ e l = -1 := by
    have hz := congrFun (congrFun hESq l) l
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hz
    exact sq_eq_one_iff.mp (by rw [sq]; exact hz)
  have heNorm (l : M) : e l * star (e l) = 1 := by
    rcases heSign l with he1 | he1 <;> simp [he1]
  have hKV : K * Vᴴ = Vᴴ * Matrix.diagonal e := by
    rw [← he, Matrix.mul_assoc V K Vᴴ, ← Matrix.mul_assoc Vᴴ V, hVV, one_mul]
  let col (A : CMatrix M M) (l : M) : M → ℂ := fun n => A n l
  have hColMul (A C : CMatrix M M) (l : M) : col (A * C) l = A.mulVec (col C l) := rfl
  have hColSmul (c : ℂ) (A : CMatrix M M) (l : M) : col (c • A) l = c • col A l := rfl
  let v := col Vᴴ
  have hv (l : M) : col Vᴴ l = v l := rfl
  have hKv (l : M) : K.mulVec (v l) = e l • v l := by
    funext n
    change (K * Vᴴ) n l = e l * Vᴴ n l
    rw [hKV, Matrix.mul_diagonal, mul_comm]
  have hKG : K * G = T * K := by
    simp only [T, Matrix.mul_assoc, hKsq, mul_one]
  have hEigen (l : M) : ∃ a : ℂ, S.mulVec (v l) = a • v l := by
    let E := compressedEffect ctx.ω.matrix (localLiftB h) l
    have hRead00 : (gBlk h (Q.row 0) 0)ᴴ = star Q.c00 • Vᴴ := by
      rw [Q.h00, Matrix.conjTranspose_smul]
    have hRead10 : (gBlk h (Q.row 1) 0)ᴴ = star Q.c10 • (G * Vᴴ) := by
      rw [Q.h10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hG]
    have hRead01 : (gBlk h (Q.row 0) 1)ᴴ = star Q.c01 • (K * Vᴴ) := by
      rw [Q.h01, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKh]
    have hRead11 : (gBlk h (Q.row 1) 1)ᴴ = star Q.c11 • (T * (K * Vᴴ)) := by
      rw [Q.h11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hG, hKh, ← Matrix.mul_assoc K G Vᴴ, hKG, Matrix.mul_assoc]
    have hPop : E = (((q 0 : ℂ) * ((Q.r : ℂ) * Q.r)) + ((q 1 : ℂ) * ((Q.s : ℂ) * Q.s))) •
        ketBra (v l) (v l) +
        ((q 0 : ℂ) * ((Q.s : ℂ) * Q.s)) • ketBra (G.mulVec (v l)) (G.mulVec (v l)) +
        ((q 1 : ℂ) * ((Q.r : ℂ) * Q.r)) • ketBra (T.mulVec (v l)) (T.mulVec (v l)) := by
      have hRead := diagonal_marginal_pop_readout ctx q hMarg h Q.row l
      change E = (q 0 : ℂ) •
          (ketBra (col (gBlk h (Q.row 0) 0)ᴴ l) (col (gBlk h (Q.row 0) 0)ᴴ l) +
            ketBra (col (gBlk h (Q.row 1) 0)ᴴ l) (col (gBlk h (Q.row 1) 0)ᴴ l)) +
        (q 1 : ℂ) •
          (ketBra (col (gBlk h (Q.row 0) 1)ᴴ l) (col (gBlk h (Q.row 0) 1)ᴴ l) +
            ketBra (col (gBlk h (Q.row 1) 1)ᴴ l) (col (gBlk h (Q.row 1) 1)ᴴ l)) at hRead
      rw [hRead, hRead00, hRead10, hRead01, hRead11]
      simp only [hColSmul, hColMul, hv, hKv, Matrix.mulVec_smul, ketBra_pair_smul, star_star,
        Q.hn00, Q.hn10, Q.hn01, Q.hn11, heNorm, one_smul]
      module
    have hNe : H ≠ 0 := fun ez => hij (by rw [ez]; rfl)
    obtain ⟨dv, z, hL⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hh l
    let D := Matrix.diagonal (fun n => (dv n : ℂ) - (z : ℂ) / γ * d n)
    have hDT : Commute D T := by
      show D * T = T * D
      rw [ht]
      simp only [D, Matrix.diagonal_mul_diagonal, mul_comm]
    have hED : E = D + ((z : ℂ) / γ) • G := by
      change E = _ at hL
      rw [hL, hG', smul_add, smul_smul, div_mul_cancel₀ _ hγ]
      ext m n
      by_cases emn : m = n
      · subst n
        simp [D, Matrix.smul_apply]
        ring
      · simp [D, Matrix.diagonal_apply_ne _ emn]
    exact hermitian_axis_population_row G K T S hTh hTs hSh hExtreme hTS hSK.symm hSG.symm
      hSum hAnti (v l) (e l) (heSign l) (hKv l) _ _ _
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne')
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.hs) (Complex.ofReal_ne_zero.mpr Q.hs)))
      E hPop D hDT _ hED
  choose a ha using hEigen
  have hJV : S * Vᴴ = Vᴴ * Matrix.diagonal a := by
    ext n l
    have hz := congrFun (ha l) n
    change (S * Vᴴ) n l = a l * Vᴴ n l at hz
    rw [Matrix.mul_diagonal, mul_comm]
    exact hz
  let L := V * S * Vᴴ
  have hL : L = Matrix.diagonal a := by
    rw [show L = V * S * Vᴴ from rfl, Matrix.mul_assoc, hJV, ← Matrix.mul_assoc, hVV', one_mul]
  have hConj : Commute S (Vᴴ * G * V) := by
    rw [show Vᴴ * G * V = Q.ε • (G * K * G) from Q.hConj]
    exact ((hSG.mul_right hSK).mul_right hSG).smul_right _
  have hLG : L * G = G * L := by
    have hcancel (A : CMatrix M M) : V * (Vᴴ * A) = A := by rw [← Matrix.mul_assoc, hVV', one_mul]
    calc
      _ = V * (S * (Vᴴ * G * V)) * Vᴴ := by
        simp only [L, Matrix.mul_assoc, hVV', mul_one]
      _ = V * ((Vᴴ * G * V) * S) * Vᴴ := by rw [hConj.eq]
      _ = _ := by simp only [L, Matrix.mul_assoc, hcancel]
  obtain ⟨u, hu⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d γ hγ a
    (by simpa only [← hG', ← hL] using hLG)
  have hLu : L = u • 1 := by
    rw [hL]
    ext n l
    by_cases en : n = l <;> simp [en, hu]
  have hSu : S = u • 1 := by
    have hz := congrArg (fun A : CMatrix M M => Vᴴ * A * V) hLu
    change Vᴴ * (V * S * Vᴴ) * V = _ at hz
    have hcancel (A : CMatrix M M) : Vᴴ * (V * A) = A := by rw [← Matrix.mul_assoc, hVV, one_mul]
    simpa only [Matrix.mul_assoc, hcancel, hVV, mul_one, one_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hz
  have hScal : (1 / 2 : ℂ) • S = ((1 / 2 : ℂ) * u) • 1 := by
    rw [hSu, smul_smul]
  exact scalar_beta_product_population_path_false ctx H G hH hDiag i j k hik hij hkj d γ hγ hG'
    hG hGsq hKern q hq0 hq1 hMarg h hh Q _ hScal


/-- The one-site population probes exclude normalized mixed involution
beta blocks on a tilted weighted signed C₄, for every transported sign
pattern and every nonzero pair of block norms. -/
theorem ctx_weightedSignedC4_mixed_beta_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon (Matrix.diagonal d + γ • H) = tiltedGt C.cs C.sn ct st)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ) (hq0 : 0 < q 0) (hq1 : 0 ≤ q 1)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h) :
    False := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨t, ht⟩ := Q.hTdiag
  obtain ⟨hReg, _⟩ := weightedSignedC4_axis_difference_and_same_sign_edges C G Q.K
    Q.hKsq ct st hct hst hAxis t ht hGsq
  have hEdge (i : Fin 4) (hi : weightedSignedC4H C.cs C.sn i 2 ≠ 0) : H (C.e i) (C.e 2) ≠ 0 := by
    intro he
    have hC : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
    have he' := congrFun (congrFun hC i) 2
    rw [C.toCanon_apply, he, mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul] at he'
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα) hi) he'.symm
  have h02 := hEdge 0 (Complex.ofReal_ne_zero.mpr C.hcs_ne)
  have h12 := hEdge 1 (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr C.hsn_ne))
  exact ctx_mixed_beta_involution_false_of_injective_difference ctx H hH hDiag hConn (C.e 0)
    (C.e 2) (C.e 1) (C.e.injective.ne (by decide)) h02 h12 d γ hγ G rfl hG.eq hGsq
    hKern q hq0 hq1 hMarg h hh Q hReg

/-- On weighted signed C₄, an alpha excludes a normalized mixed
involution beta for all block norms and diagonal sign patterns. -/
theorem ctx_weightedSignedC4_alpha_mixed_beta_false_all_norms
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d _dA : (Qubit × B) → ℂ) (γ _γA : ℂ) (hγ : γ ≠ 0) (_hγA : _γA ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (_hGA : (Matrix.diagonal _dA + _γA • H).IsHermitian)
    (_hGAsq : (Matrix.diagonal _dA + _γA • H) * (Matrix.diagonal _dA + _γA • H) = 1)
    (_hTrA0 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal _dA + _γA • H) 0)).re)
    (_hTrA1 : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal _dA + _γA • H) 1)).re)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon (Matrix.diagonal d + γ • H) = tiltedGt C.cs C.sn ct st)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (_g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (_hg : localLiftA _g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (_F : IsShiftedAlphaWitness (Matrix.diagonal _dA + _γA • H) _g)
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h)
    : False := by
  let q (b : Qubit) := w (0, b) + w (1, b)
  have hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c =
      if b = c then (q b : ℂ) else 0 := by
    intro b c
    by_cases he : b = c
    · subst c
      simp [matterMarginalB, hω, Fin.sum_univ_two, q]
    · simp [matterMarginalB, hω, he]
  have hq0 : 0 < q 0 := by
    by_contra! hq
    have h0 : w (0, 0) = 0 := by linarith [hw (0, 0), hw (1, 0), show w (0, 0) + w (1, 0) ≤ 0 from hq]
    have h1 : w (1, 0) = 0 := by linarith [hw (0, 0), hw (1, 0), show w (0, 0) + w (1, 0) ≤ 0 from hq]
    exact hDet (by simp [h0, h1])
  exact ctx_weightedSignedC4_mixed_beta_false ctx H hH hDiag hConn C d γ hγ hG hGsq
    ct st hct hst hAxis hKern q hq0 (add_nonneg (hw _) (hw _)) hMarg h hh Q

open private unit_phase_re_lt_one triangle_mixed_beta_scalar_anticommutator_square_false from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

private theorem mixed_beta_extreme_cross_eq
    (A B : ℝ) (hB : 0 < B) (t : ℝ) (ht : 0 < t)
    (L μ : ℂ) (hLnorm : L * star L = 1) (hL : L ≠ 1)
    (hμnorm : μ * star μ = 1) (hμ : μ ≠ 1)
    (he : (A : ℂ) + (1 - (A : ℂ)) * L +
      ((B * t : ℝ) : ℂ) * (1 - L) * (1 - μ) = 0) :
    A < 1/2 ∧
      1 - 2 * A = 2 * B * t * (1 - μ.re) ∧
      L.im * (1 - μ.re) = (1 - 2 * A) * μ.im * (1 - L.re) := by
  have hu : (1 - star L) * (1 - L) = ((2 * (1 - L.re) : ℝ) : ℂ) := by
    have hSum : L + star L = ((2 * L.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [two_mul]
      · simp
    push_cast at hSum ⊢
    linear_combination hLnorm - hSum
  have hx : (1 - star L) * ((A : ℂ) + (1 - (A : ℂ)) * L) =
      (A : ℂ) * (1 - star L) + (1 - (A : ℂ)) * (L - 1) := by
    linear_combination -(1 - (A : ℂ)) * hLnorm
  have he' : (A : ℂ) * (1 - star L) + (1 - (A : ℂ)) * (L - 1) +
      ((2 * (1 - L.re) * B * t : ℝ) : ℂ) * (1 - μ) = 0 := by
    have hh := congrArg (fun x : ℂ => (1 - star L) * x) he
    dsimp only at hh
    rw [mul_add, hx, mul_zero] at hh
    convert hh using 1
    rw [show (1 - star L) * (((B * t : ℝ) : ℂ) * (1 - L) * (1 - μ)) =
      (((B * t : ℝ) : ℂ) * ((1 - star L) * (1 - L))) * (1 - μ) by ring, hu]
    push_cast
    ring
  have hr := congrArg Complex.re he'
  have hi := congrArg Complex.im he'
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_mul,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at hr hi
  have hF : (1 - L.re) * (2 * A - 1 + 2 * B * t * (1 - μ.re)) = 0 := by
    linear_combination hr
  have hLpos := sub_pos.mpr (unit_phase_re_lt_one L hLnorm hL)
  have hμpos := sub_pos.mpr (unit_phase_re_lt_one μ hμnorm hμ)
  have hV : 1 - 2 * A = 2 * B * t * (1 - μ.re) := by
    have hz := (mul_eq_zero.mp hF).resolve_left hLpos.ne'
    linarith
  refine ⟨?_, hV, ?_⟩
  · have hp : 0 < 2 * B * t * (1 - μ.re) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hB) ht) hμpos
    linarith
  · linear_combination (1 - μ.re) * hi - μ.im * (1 - L.re) * hV

private theorem mixed_beta_opposite_phase_cross_false
    (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A')
    (hH : A < 1/2)
    (L M : ℂ) (hL : L.re < 1) (hM : M.re < 1)
    (hPhase : L.im ≠ 0 ∨ M.im ≠ 0)
    (σ : ℝ) (hσ : σ * σ = 1)
    (h1 : σ * L.im * (1 - M.re) = -(1 - 2 * A) * M.im * (1 - L.re))
    (h2 : σ * M.im * (1 - L.re) = -(1 - 2 * A') * L.im * (1 - M.re)) :
    False := by
  let U := L.im * (1 - M.re)
  let V := M.im * (1 - L.re)
  have hX : σ * U = -(1 - 2 * A) * V := by dsimp [U, V]; linear_combination h1
  have hY : σ * V = -(1 - 2 * A') * U := by dsimp [U, V]; linear_combination h2
  have hP : (1 - 2 * A) * (1 - 2 * A') < 1 := by
    calc
      _ < (1 - 2 * A) * 1 := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      _ < 1 := by linarith
  have hU : U = 0 := by
    have hz : (1 - (1 - 2 * A) * (1 - 2 * A')) * U = 0 := by
      linear_combination σ * hX - (1 - 2 * A) * hY - U * hσ
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_gt hP))
  have hV : V = 0 := by
    rw [hU, mul_zero] at hX
    exact (mul_eq_zero.mp hX.symm).resolve_left (by linarith)
  rcases hPhase with hn | hn
  · exact (mul_ne_zero hn (sub_ne_zero.mpr hM.ne')) hU
  · exact (mul_ne_zero hn (sub_ne_zero.mpr hL.ne')) hV

/-- A nonconstant squared spectrum forces a population row with two distinct
squared levels. Connectivity then excludes the opposite extreme. -/
private theorem phase_population_spectral_class
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G S V U : CMatrix M M) (hG : G = Matrix.diagonal d + γ • H)
    (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (ev : M → ℝ) (hS : S = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
    (hSG : Commute (V * S * Vᴴ) G)
    (A : ℝ) (L R : ℂ) (hL : L.re < 1) (hR : R.re < 1)
    (hNonanti : L.im ≠ 0 ∨ R.im ≠ 0)
    (hNS : ¬ ∃ c : ℂ, S * S = c • (1 : CMatrix M M))
    (hCross : ∀ k i j : M, (V * U) k i ≠ 0 → (V * U) k j ≠ 0 →
      ev i ^ 2 ≠ ev j ^ 2 →
      A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (ev i = σ ∨ ev j = σ) ∧
        σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re))
    (hExt : ∀ k i j : M, (V * U) k i ≠ 0 → (V * U) k j ≠ 0 →
      ev i = 1 → ev j = -1 → A = 1/2) :
    A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∃ i, ev i = σ) ∧
      (∀ j, ev j ≠ -σ) ∧
      σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re) := by
  let B := V * U
  have hB : Bᴴ * B = 1 := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V,
      hV, one_mul, hU]
  have hB' : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
  let Mdiag (q : M → ℂ) := B * Matrix.diagonal q * Bᴴ
  have hDg : V * S * Vᴴ = Mdiag (fun i => (ev i : ℂ)) := by
    rw [hS]
    simp only [Mdiag, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hSq : V * (S * S) * Vᴴ = Mdiag (fun i => (ev i : ℂ) * ev i) := by
    have he : S * S = U * Matrix.diagonal (fun i => (ev i : ℂ) * ev i) * Uᴴ := by
      rw [hS]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal (fun i => (ev i : ℂ))) (Matrix.diagonal (fun i => (ev i : ℂ))),
        Matrix.diagonal_mul_diagonal]
    rw [he]
    simp only [Mdiag, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hComm (q : M → ℂ) (hq : ∀ i j, ev i = ev j → q i = q j) :
      Commute (Mdiag q) G := by
    let G' := Bᴴ * G * B
    have hP (X Y : CMatrix M M) :
        (B * X * Bᴴ) * (B * Y * Bᴴ) = B * (X * Y) * Bᴴ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB, one_mul]
    have hG' : B * G' * Bᴴ = G := by
      simp only [G', Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ, hB', one_mul, mul_one]
    have hCG : Commute (Matrix.diagonal (fun i => (ev i : ℂ))) G' := by
      have hh := hSG.eq
      rw [hDg, ← hG', hP, hP] at hh
      have he := congrArg (fun X : CMatrix M M => Bᴴ * X * B) hh
      simpa only [Mdiag, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB, one_mul, mul_one] using he
    have hNew : Matrix.diagonal q * G' = G' * Matrix.diagonal q := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases he : ev i = ev j
      · rw [hq i j he, mul_comm]
      · have hi := congrFun (congrFun hCG.eq i) j
        change (Matrix.diagonal (fun i => (ev i : ℂ)) * G') i j =
          (G' * Matrix.diagonal (fun i => (ev i : ℂ))) i j at hi
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hi
        have hne : (ev i : ℂ) - ev j ≠ 0 :=
          sub_ne_zero.mpr (fun ez => he (Complex.ofReal_injective ez))
        have hz : G' i j = 0 := (mul_eq_zero.mp (show
            ((ev i : ℂ) - ev j) * G' i j = 0 by linear_combination hi)).resolve_left hne
        rw [hz, mul_zero, zero_mul]
    show Mdiag q * G = G * Mdiag q
    rw [show Mdiag q = B * Matrix.diagonal q * Bᴴ from rfl, ← hG', hP, hP, hNew]
  have hConst (q : M → ℂ) (hq : ∀ i j, ev i = ev j → q i = q j)
      (hrow : ∀ k i j : M, B k i ≠ 0 → B k j ≠ 0 → q i = q j) :
      ∃ c : ℂ, ∀ i, q i = c := by
    have hRow (k : M) : ∃ i, B k i ≠ 0 := by
      by_contra! hn
      have hh := congrFun (congrFun hB' k) k
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero (fun i _ => by rw [hn i, zero_mul])] at hh
      exact zero_ne_one hh
    choose i hi using hRow
    let q' (k : M) := q (i k)
    have hMult : B * Matrix.diagonal q = Matrix.diagonal q' * B := by
      ext k j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hk : B k j = 0
      · rw [hk, zero_mul, mul_zero]
      · rw [hrow k j (i k) hk (hi k), mul_comm]
    have hd : Mdiag q = Matrix.diagonal q' := by
      rw [show Mdiag q = B * Matrix.diagonal q * Bᴴ from rfl,
        hMult, Matrix.mul_assoc, hB', mul_one]
    have hCG := (hComm q hq).eq
    change Mdiag q * G = G * Mdiag q at hCG
    rw [hd, hG] at hCG
    obtain ⟨c, hc⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d γ hγ q' hCG
    have hcc : Matrix.diagonal q' = c • (1 : CMatrix M M) := by
      ext i j
      by_cases he : i = j <;> simp [he, hc]
    have he := congrArg (fun X : CMatrix M M => Bᴴ * X * B) (hd.trans hcc)
    have hf : Matrix.diagonal q = c • (1 : CMatrix M M) := by
      simpa only [Mdiag, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB, one_mul,
        mul_one, Matrix.mul_smul, Matrix.smul_mul] using he
    exact ⟨c, fun i => by
      have hb := congrFun (congrFun hf i) i
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] using hb⟩
  obtain ⟨k, i, j, hi, hj, hij⟩ : ∃ k i j : M, B k i ≠ 0 ∧ B k j ≠ 0 ∧ ev i ^ 2 ≠ ev j ^ 2 := by
    by_contra! hn
    obtain ⟨c, hc⟩ := hConst (fun i => (ev i : ℂ) * ev i) (fun i j h => by simp only [h])
      (fun k i j hi hj => by
        change (ev i : ℂ) * ev i = (ev j : ℂ) * ev j
        exact_mod_cast (show ev i * ev i = ev j * ev j by simpa only [sq] using hn k i j hi hj))
    apply hNS
    refine ⟨c, ?_⟩
    have hd : Matrix.diagonal (fun i => (ev i : ℂ) * ev i) = c • (1 : CMatrix M M) := by
      ext i j
      by_cases he : i = j <;> simp [he, hc]
    rw [show Mdiag (fun i => (ev i : ℂ) * ev i) =
      B * Matrix.diagonal (fun i => (ev i : ℂ) * ev i) * Bᴴ from rfl, hd,
      Matrix.mul_smul, mul_one, Matrix.smul_mul, hB'] at hSq
    have he := congrArg (fun X : CMatrix M M => Vᴴ * X * V) hSq
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul] using he
  obtain ⟨hA, σ, hσ, hs, hPhase⟩ := hCross k i j hi hj hij
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hIm : L.im ≠ 0 := by
    intro he
    have hRIm := hNonanti.resolve_left (not_not_intro he)
    rw [he, mul_zero, zero_mul] at hPhase
    exact (mul_ne_zero (mul_ne_zero (by linarith) hRIm) (by linarith)) hPhase.symm
  have hsUnique (τ : ℝ)
      (he : τ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re)) :
      τ = σ := by
    have heq : (τ - σ) * L.im * (1 - R.re) = 0 := by linear_combination he - hPhase
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by linarith))).resolve_right hIm)
  let q (i : M) : ℂ := if ev i = -σ then 1 else 0
  have hrow (k i j : M) (hi : B k i ≠ 0) (hj : B k j ≠ 0) : q i = q j := by
    have ho (i j : M) (hi : B k i ≠ 0) (hj : B k j ≠ 0)
        (hei : ev i = -σ) : ev j = -σ := by
      by_contra hj'
      by_cases hSq : ev i ^ 2 = ev j ^ 2
      · have he : ev j = σ := by
          have hEq : (ev j - σ) * (ev j + σ) = 0 := by
            rw [hei] at hSq
            nlinarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right
            (fun h => hj' (eq_neg_of_add_eq_zero_left h)))
        rcases hσ with rfl | rfl
        · have hei' : ev i = -1 := hei
          exact (ne_of_lt hA) (hExt k j i hj hi he hei')
        · have hei' : ev i = 1 := by simpa using hei
          exact (ne_of_lt hA) (hExt k i j hi hj hei' he)
      · obtain ⟨_, τ, _, hh, hτ⟩ := hCross k i j hi hj hSq
        have he : τ = σ := hsUnique τ hτ
        rw [he] at hh
        rcases hh with hz | hz
        · have hh : σ = 0 := by linarith
          exact hσne hh
        · rw [hei, hz] at hSq
          exact hSq (by ring)
    by_cases h1 : ev i = -σ
    · simp [q, h1, ho i j hi hj h1]
    · by_cases h2 : ev j = -σ
      · exact (h1 (ho j i hj hi h2)).elim
      · simp [q, h1, h2]
  obtain ⟨c, hc⟩ := hConst q (fun i j he => by simp only [q, he]) hrow
  obtain ⟨i, hi⟩ : ∃ i, ev i = σ := hs.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
  have hne : σ ≠ -σ := fun he => hσne (by linarith)
  have hc0 : c = 0 := by simpa [q, hi, hne] using (hc i).symm
  refine ⟨hA, σ, hσ, ⟨i, hi⟩, ?_, hPhase⟩
  intro j hj
  have he := hc j
  simp [q, hj, hc0] at he

/-- Projecting opposite diagonal signs removes the diagonal part of the
readout. Distinct spectral levels remove its graph part. -/
private theorem phase_population_projected_cross
    {M : Type} [Fintype M] [DecidableEq M]
    (G K T : CMatrix M M) (hTh : T.IsHermitian) (hTs : T * T = 1)
    (ev : M → ℝ)
    (hTS : Commute T (Matrix.diagonal fun i => (ev i : ℂ)))
    (hKS : Commute K (Matrix.diagonal fun i => (ev i : ℂ)))
    (hGS : Commute G (Matrix.diagonal fun i => (ev i : ℂ)))
    (hAnti : T * K + K * T = (2 : ℂ) • (Matrix.diagonal (fun i => (ev i : ℂ)) : CMatrix M M))
    (v u w : M → ℂ) (e : ℂ) (he : e = 1 ∨ e = -1) (hKv : K.mulVec v = e • v)
    (α β χ : ℂ) (E : CMatrix M M)
    (hE : E = α • ketBra v v + β • ketBra u u + χ • ketBra w w)
    (D : CMatrix M M) (hDT : Commute D T) (c : ℂ) (hL : E = D + c • G)
    (z : Qubit → ℝ → ℂ) (a : Qubit → ℂ)
    (hu : ∀ t i, (invSectorP T t).mulVec u i =
      z t (ev i) * (invSectorP T t).mulVec v i)
    (hw : ∀ t i, (invSectorP T t).mulVec w i =
      a t * (invSectorP T t).mulVec v i) :
    ∀ i j : M, v i ≠ 0 → v j ≠ 0 → ev i ≠ ev j →
      ∀ t s : Qubit, t ≠ s →
      (ev i ≠ 1 ∧ ev i ≠ -1 ∨ (ev i : ℂ) = e * betaSectorSign t) →
      (ev j ≠ 1 ∧ ev j ≠ -1 ∨ (ev j : ℂ) = e * betaSectorSign s) →
      α + β * (z t (ev i) * star (z s (ev j))) + χ * (a t * star (a s)) = 0 := by
  let S := Matrix.diagonal (fun i => (ev i : ℂ))
  let Q := invSectorP T
  have hOff {A : CMatrix M M} (hA : Commute A S) {i j : M} (hij : ev i ≠ ev j) :
      A i j = 0 := by
    have h := congrFun (congrFun hA.eq i) j
    change (A * S) i j = (S * A) i j at h
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact (mul_eq_zero.mp (show ((ev i : ℂ) - (ev j : ℂ)) * A i j = 0 by linear_combination -h)).resolve_left
      (sub_ne_zero.mpr (fun eq => hij (Complex.ofReal_injective eq)))
  have hQ (t : Qubit) : Commute (Q t) S := (commute_invSectorP_right hTS.symm t).symm
  have hSupport (m : M) (hm : v m ≠ 0) (t : Qubit) :
      (ev m ≠ 1 ∧ ev m ≠ -1 ∨ (ev m : ℂ) = e * betaSectorSign t) →
      ∃ i : M, ev i = ev m ∧ (Q t).mulVec v i ≠ 0 := by
    intro hSupportSign
    by_contra! hn
    let v0 (i : M) := if ev i = ev m then v i else 0
    have hv0 : v0 ≠ 0 := fun he => hm (by simpa [v0] using congrFun he m)
    have hMask {A : CMatrix M M} (hA : Commute A S) (i : M) :
        A.mulVec v0 i = if ev i = ev m then A.mulVec v i else 0 := by
      rw [Matrix.mulVec, dotProduct]
      by_cases hi : ev i = ev m
      · simp only [if_pos hi]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : ev j = ev m
        · simp [v0, hj]
        · simp [hOff hA (fun eq => hj (eq.symm.trans hi)), v0]
      · simp only [if_neg hi]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : ev j = ev m
        · simp [hOff hA (hj ▸ hi), v0]
        · simp [v0, hj]
    have hQz : (Q t).mulVec v0 = 0 := by
      funext i
      rw [hMask (hQ t)]
      by_cases hi : ev i = ev m <;> simp [hi, hn]
    have hTu : T.mulVec v0 = -(betaSectorSign t) • v0 := by
      have hsum : Q 0 + Q 1 = 1 := invSectorP_sum T
      have hdiff : Q 0 - Q 1 = T := invSectorP_sub_eq T
      have h := congrArg (fun A : CMatrix M M => A.mulVec v0) hsum
      have hD := congrArg (fun A : CMatrix M M => A.mulVec v0) hdiff
      simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h
      simp only [Matrix.sub_mulVec] at hD
      fin_cases t
      · change (Q 0).mulVec v0 = 0 at hQz
        rw [hQz, zero_add] at h
        rw [← hD, hQz, zero_sub, h]
        simp [betaSectorSign]
      · change (Q 1).mulVec v0 = 0 at hQz
        rw [hQz, add_zero] at h
        rw [← hD, hQz, sub_zero, h]
        simp [betaSectorSign]
    have hKu : K.mulVec v0 = e • v0 := by
      funext i
      rw [hMask hKS, congrFun hKv i]
      by_cases hi : ev i = ev m <;> simp [v0, hi]
    have hSu : S.mulVec v0 = (ev m : ℂ) • v0 := by
      funext i
      simp only [S, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : ev i = ev m <;> simp [v0, hi]

    have hAct := congrArg (fun A : CMatrix M M => A.mulVec v0) hAnti
    change (T * K + K * T).mulVec v0 = ((2 : ℂ) • S).mulVec v0 at hAct
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hKu, hTu,
      Matrix.mulVec_smul, smul_smul, hSu, ← add_smul] at hAct
    have hCoeff : e * -betaSectorSign t + -betaSectorSign t * e = (2 : ℂ) * (ev m : ℂ) :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hAct, sub_self])).resolve_right hv0)
    have hAlt : (ev m : ℂ) = -(e * betaSectorSign t) := by linear_combination -hCoeff / 2
    rcases hSupportSign with ⟨hn1, hn2⟩ | hTarget
    · have hRe := congrArg Complex.re hAlt
      fin_cases t <;> rcases he with rfl | rfl <;>
        norm_num [betaSectorSign, Complex.neg_re, Complex.mul_re] at hRe
      all_goals first | exact hn1 hRe | exact hn2 hRe
    · have hh : (2 : ℂ) * (e * betaSectorSign t) = 0 := by linear_combination hAlt - hTarget
      have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      have ht' : betaSectorSign t ≠ 0 := by fin_cases t <;> norm_num [betaSectorSign]
      exact (mul_ne_zero (by norm_num) (mul_ne_zero he' ht')) hh
  intro i j hi hj hij t s hne hit hjs
  obtain ⟨k, hk, hk0⟩ := hSupport i hi t hit
  obtain ⟨l, hl, hl0⟩ := hSupport j hj s hjs
  have hkl : ev k ≠ ev l := by rwa [hk, hl]
  have hD : Q t * D * Q s = 0 := by
    have hd : Q t * D = D * Q t := (commute_invSectorP_right hDT t).symm.eq
    have hOrth : Q t * Q s = 0 := invSectorP_orth T hTs _ _ hne
    rw [hd, Matrix.mul_assoc, hOrth, mul_zero]
  have hCross : (Q t * G * Q s) k l = 0 :=
    hOff (((hQ t).mul_left hGS).mul_left (hQ s)) hkl
  have hEq : (Q t * E * Q s) k l = 0 := by
    rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hD,
      zero_add, Matrix.smul_apply, hCross, smul_zero]
  have hQs : (Q s)ᴴ = Q s := (invSectorP_herm T hTh s).eq
  rw [hE] at hEq
  have hU (t : Qubit) (m : M) : (Q t).mulVec u m = z t (ev m) * (Q t).mulVec v m := hu t m
  have hW (t : Qubit) (m : M) : (Q t).mulVec w m = a t * (Q t).mulVec v m := hw t m
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_ketBra_left, ketBra_mul_herm_right (Q s) hQs, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, ketBra_apply_f, hU, hW, star_mul'] at hEq
  have hfactor :
      (α + β * (z t (ev k) * star (z s (ev l))) + χ * (a t * star (a s))) *
        ((Q t).mulVec v k * star ((Q s).mulVec v l)) = 0 := by linear_combination hEq
  have hh := (mul_eq_zero.mp hfactor).resolve_right (mul_ne_zero hk0 (star_ne_zero.mpr hl0))
  simpa only [hk, hl] using hh

private theorem phased_cross_at_extreme
    (x y : ℂ) (hy : y ≠ 0)
    (hdNorm : ∀ d : ℝ, d = 1 ∨ d = -1 →
      (x + y * (d : ℂ)) * star (x + y * (d : ℂ)) = 1)
    (L : ℂ) (hL : L = (x + y) * star (x - y))
    (R : ℂ) (hRn : R * star R = 1) (hR : R ≠ 1)
    (A B C : ℝ) (hABC : A + B + C = 1) (hB : 0 < B)
    (e σ t : ℝ) (he : e = 1 ∨ e = -1) (hσ : σ = 1 ∨ σ = -1)
    (ht : -1 ≤ t ∧ t ≤ 1) (htop : t ≠ -σ)
    (μ : ℂ) (hμ : μ = if e = 1 then star R else R)
    (z : ℝ → ℝ → ℂ)
    (hz : ∀ d l : ℝ, z d l = x + y * star μ * (d : ℂ) + (e : ℂ) * y * (1 - star μ) * (l : ℂ))
    (d : ℝ) (hD : d = e * σ)
    (hCross : (A : ℂ) + (B : ℂ) * (z d σ * star (z (-d) t)) +
      (C : ℂ) * ((x + y * (d : ℂ)) * star (x + y * ((-d : ℝ) : ℂ))) = 0) :
    A < 1/2 ∧ σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re) := by
  have hd : d = 1 ∨ d = -1 := by
    rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num [hD]
  have hσ2 : (σ : ℂ) * (σ : ℂ) = 1 := by rcases hσ with heq | heq <;> norm_num [heq]
  have he2 : (e : ℂ) * (e : ℂ) = 1 := by rcases he with heq | heq <;> norm_num [heq]
  let Ld := (x + y * (d : ℂ)) * star (x - y * (d : ℂ))
  have hLdn : Ld * star Ld = 1 := by
    have h1 := hdNorm d hd
    have h2 := hdNorm (-d) (by rcases hd with rfl | rfl <;> norm_num)
    push_cast at h2
    simp only [mul_neg, ← sub_eq_add_neg] at h2
    simp only [Ld, star_mul', star_star]
    linear_combination ((x - y * (d : ℂ)) * star (x - y * (d : ℂ))) * h1 + h2
  have hLd : Ld ≠ 1 := by
    intro h
    have hn := hdNorm d hd
    have heq : (x + y * (d : ℂ)) * (star (x + y * (d : ℂ)) - star (x - y * (d : ℂ))) = 0 := by
      change (x + y * (d : ℂ)) * star (x - y * (d : ℂ)) = 1 at h
      linear_combination hn - h
    have hne : x + y * (d : ℂ) ≠ 0 := by
      intro hh
      simp [hh] at hn
    have heq' := (mul_eq_zero.mp heq).resolve_left hne
    have heq'' := congrArg star (sub_eq_zero.mp heq')
    have hy' : (2 : ℂ) * y * (d : ℂ) = 0 := by
      simp only [star_star] at heq''
      linear_combination heq''
    have hDn : (d : ℂ) ≠ 0 := by rcases hd with heq | heq <;> norm_num [heq]
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hy) hDn) hy'
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  have hμn : μ * star μ = 1 := by
    rcases he with heq | heq
    · rw [hμ, heq, if_pos rfl, star_star, mul_comm]
      exact hRn
    · rw [hμ, heq, if_neg hneg]
      exact hRn
  have hμne : μ ≠ 1 := by
    rcases he with heq | heq
    · rw [hμ, heq, if_pos rfl]
      intro h
      exact hR (by simpa using congrArg star h)
    · rwa [hμ, heq, if_neg hneg]
  have hdC : (d : ℂ) = (e : ℂ) * (σ : ℂ) := by exact_mod_cast hD
  have hZd : z d σ = x + y * (d : ℂ) := by
    rw [hz, hdC]
    ring
  have hZt : z (-d) t = x - y * (d : ℂ) +
      y * (1 - star μ) * ((d : ℂ) + (e : ℂ) * (t : ℂ)) := by
    rw [hz, Complex.ofReal_neg]
    ring
  have hProduct : (x + y * (d : ℂ)) * star y * (d : ℂ) = (1 - Ld) / 2 := by
    have h := hdNorm d hd
    have hSd : star (d : ℂ) = (d : ℂ) := by simp
    simp only [Ld, star_add, star_sub, star_mul', hSd] at h ⊢
    linear_combination h / 2
  have hdt : ((d : ℂ) + (e : ℂ) * (t : ℂ)) =
      (d : ℂ) * (1 + (σ : ℂ) * (t : ℂ)) := by
    rw [hdC]
    linear_combination -(e : ℂ) * (t : ℂ) * hσ2
  have hCore : z d σ * star (z (-d) t) =
      Ld + ((1 + (σ : ℂ) * t) / 2) * (1 - Ld) * (1 - μ) := by
    rw [hZd, hZt, hdt]
    have hStar (a : ℝ) : star (a : ℂ) = (a : ℂ) := by simp
    rw [star_add]
    simp only [star_mul', star_add, star_sub, star_star, star_one, hStar]
    have hLd' : Ld = (x + y * (d : ℂ)) * (star x - star y * (d : ℂ)) := by
      simp [Ld, star_sub, star_mul']
    rw [hLd'] at hProduct ⊢
    linear_combination (1 + (σ : ℂ) * t) * (1 - μ) * hProduct
  have hCoeff : (A : ℂ) + (1 - (A : ℂ)) * Ld +
      ((B * ((1 + σ * t) / 2) : ℝ) : ℂ) * (1 - Ld) * (1 - μ) = 0 := by
    rw [hCore, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg] at hCross
    change (A : ℂ) + (B : ℂ) * (Ld + _) + (C : ℂ) * Ld = 0 at hCross
    have hh : (A : ℂ) + (B : ℂ) + (C : ℂ) = 1 := by exact_mod_cast hABC
    push_cast
    linear_combination hCross - Ld * hh
  have hpos : 0 < (1 + σ * t) / 2 := by
    rcases hσ with rfl | rfl
    · have hlt : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm htop)
      linarith
    · have hlt : t < 1 := lt_of_le_of_ne ht.2 (by simpa using htop)
      linarith
  obtain ⟨hA, _, him⟩ := mixed_beta_extreme_cross_eq A B hB _ hpos
    Ld μ hLdn hLd hμn hμne hCoeff
  have hLdCase : Ld = if d = 1 then L else star L := by
    rcases hd with heq | heq
    · simp [Ld, heq, hL, sub_eq_add_neg]
    · simp [Ld, heq, hL, star_mul', mul_comm, sub_eq_add_neg, hneg]
  have hLdRe : Ld.re = L.re := by
    rcases hd with heq | heq <;> simp [hLdCase, heq, hneg]
  have hLdIm : Ld.im = d * L.im := by
    rcases hd with heq | heq <;> simp [hLdCase, heq, hneg]
  have hμRe : μ.re = R.re := by
    rcases he with heq | heq <;> simp [hμ, heq, hneg]
  have hμIm : μ.im = -e * R.im := by
    rcases he with heq | heq <;> simp [hμ, heq, hneg]
  rw [hLdIm, hLdRe, hμIm, hμRe, hD] at him
  refine ⟨hA, ?_⟩
  rcases he with rfl | rfl
  · linear_combination him
  · linear_combination -him

private theorem phased_cross_classify
    (x y : ℂ) (hy : y ≠ 0) (hxy : y * star x = -(x * star y))
    (hdNorm : ∀ d : ℝ, d = 1 ∨ d = -1 →
      (x + y * (d : ℂ)) * star (x + y * (d : ℂ)) = 1)
    (L : ℂ) (hL : L = (x + y) * star (x - y))
    (R : ℂ) (hRn : R * star R = 1) (hR : R ≠ 1)
    (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hABC : A + B + C = 1)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (μ : ℂ) (hμ : μ = if e = 1 then star R else R)
    (z : ℝ → ℝ → ℂ)
    (hz : ∀ d l : ℝ, z d l = x + y * star μ * (d : ℂ) + (e : ℂ) * y * (1 - star μ) * (l : ℂ))
    (s t : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1) (hst : s ≠ t)
    (hCross : ∀ (l m : ℝ), (l = s ∧ m = t ∨ l = t ∧ m = s) →
      ∀ d : ℝ, d = 1 ∨ d = -1 →
      (l ≠ 1 ∧ l ≠ -1 ∨ l = e * d) → (m ≠ 1 ∧ m ≠ -1 ∨ m = e * -d) →
      (A : ℂ) + (B : ℂ) * (z d l * star (z (-d) m)) +
        (C : ℂ) * ((x + y * (d : ℂ)) * star (x + y * ((-d : ℝ) : ℂ))) = 0) :
    (s ^ 2 ≠ t ^ 2 →
      A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (s = σ ∨ t = σ) ∧
        σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re)) ∧
    (s = 1 → t = -1 → A = 1/2) := by
  have hEe : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hexact (d : ℝ) :
      z (e * d) d = x + y * (e * d : ℝ) := by
    rw [hz]
    push_cast
    ring
  have hNE : ¬ ((s ≠ 1 ∧ s ≠ -1) ∧ (t ≠ 1 ∧ t ≠ -1)) := by
    intro ⟨hs', ht'⟩
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    have hneg : (-1 : ℝ) ≠ 1 := by norm_num
    have hμn : μ * star μ = 1 := by
      rcases he with heq | heq
      · rw [hμ, heq, if_pos rfl, star_star, mul_comm]
        exact hRn
      · rw [hμ, heq, if_neg hneg]
        exact hRn
    have hμne : μ ≠ 1 := by
      rcases he with heq | heq
      · rw [hμ, heq, if_pos rfl]
        intro h
        exact hR (by simpa using congrArg star h)
      · rwa [hμ, heq, if_neg hneg]
    have h1 := hCross s t (Or.inl ⟨rfl,rfl⟩) 1 (Or.inl rfl) (Or.inl hs') (Or.inl ht')
    have h2 := hCross t s (Or.inr ⟨rfl,rfl⟩) 1 (Or.inl rfl) (Or.inl ht') (Or.inl hs')
    have hd : z 1 s * star (z (-1) t) = z 1 t * star (z (-1) s) := by
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show (B : ℂ) * ((z 1 s * star (z (-1) t)) - (z 1 t * star (z (-1) s))) = 0 by
          linear_combination h1 - h2)).resolve_left (Complex.ofReal_ne_zero.mpr hB.ne'))
    have hh := mixed_beta_cross_spectral_coefficients_ne x y μ hy hxy hμn hμne e s t he0 hst
    simp only [hz] at hd
    exact hh hd
  have hAt (l m : ℝ) (hm : -1 ≤ m ∧ m ≤ 1)
      (hor : l = s ∧ m = t ∨ l = t ∧ m = s)
      (hl : l = 1 ∨ l = -1) (hm' : m ≠ 1 ∧ m ≠ -1) :
      A < 1/2 ∧ l * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re) := by
    let d := e * l
    have hd : d = 1 ∨ d = -1 := by
      rcases he with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num [d]
    have hls : l = e * d := by dsimp only [d]; linear_combination -l * hEe
    have hn : m ≠ -l := by rcases hl with rfl | rfl <;> simpa using (show m ≠ _ from by
      first | exact hm'.2 | exact hm'.1)
    exact phased_cross_at_extreme x y hy hdNorm L hL R hRn hR A B C hABC hB e l m he hl hm hn
      μ hμ z hz d rfl (hCross l m hor d hd (Or.inr hls) (Or.inl hm'))
  constructor
  · intro hSq
    by_cases hse : s = 1 ∨ s = -1
    · have ht' : t ≠ 1 ∧ t ≠ -1 := by
        rcases hse with h | h <;> rw [h] at hSq <;> constructor <;>
          intro heq <;> rw [heq] at hSq <;> norm_num at hSq
      obtain ⟨ha, hp⟩ := hAt s t ht (Or.inl ⟨rfl,rfl⟩) hse ht'
      exact ⟨ha, s, hse, Or.inl rfl, hp⟩
    · have hs' : s ≠ 1 ∧ s ≠ -1 := by push_neg at hse; exact hse
      have hte : t = 1 ∨ t = -1 := by by_contra! hn; exact hNE ⟨hs',hn⟩
      obtain ⟨ha, hp⟩ := hAt t s hs (Or.inr ⟨rfl,rfl⟩) hte hs'
      exact ⟨ha, t, hte, Or.inr rfl, hp⟩
  · rintro rfl rfl
    have hh := hCross 1 (-1) (Or.inl ⟨rfl,rfl⟩) e he
      (Or.inr hEe.symm) (Or.inr (by rw [mul_neg, hEe]))
    have ha : z e 1 = x + y * (e : ℂ) := by
      simpa only [mul_one] using hexact 1
    have hb : z (-e) (-1) = x + y * ((-e : ℝ) : ℂ) := by
      simpa only [mul_neg, mul_one] using hexact (-1)
    let D := (x + y * (e : ℂ)) * star (x + y * ((-e : ℝ) : ℂ))
    rw [ha, hb] at hh
    change (A : ℂ) + (B : ℂ) * D + (C : ℂ) * D = 0 at hh
    have hS : (A : ℂ) + (B : ℂ) + (C : ℂ) = 1 := by exact_mod_cast hABC
    have hEq : (A : ℂ) = -((1 - (A : ℂ)) * D) := by linear_combination hh - D * hS
    have hDn : D * star D = 1 := by
      have h1 := hdNorm e he
      have h2 := hdNorm (-e) (by rcases he with rfl | rfl <;> norm_num)
      simp only [D, star_mul', star_star]
      linear_combination ((x + y * ((-e : ℝ) : ℂ)) * star (x + y * ((-e : ℝ) : ℂ))) * h1 + h2
    have hs : ‖D‖ ^ 2 = 1 := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at hDn
      exact_mod_cast hDn
    have hDnorm : ‖D‖ = 1 := by nlinarith [norm_nonneg D]
    have hnorm := congrArg norm hEq
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, norm_neg, norm_mul, hDnorm,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hA, abs_of_pos (by linarith)] at hnorm
    linarith

private theorem affine_unitary_beta_phases
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (K W : CMatrix M M) (hKh : Kᴴ = K) (hK : K * K = 1)
    (hNs : ∀ z : ℂ, K ≠ z • (1 : CMatrix M M))
    (hW : Wᴴ * W = 1)
    (a b : ℂ) (hb : b ≠ 0) (hEq : W = a • 1 + b • K) :
    (b * star a = -(a * star b)) ∧
    (∀ d : ℝ, d = 1 ∨ d = -1 →
      (a + b * (d : ℂ)) * star (a + b * (d : ℂ)) = 1) ∧
    let L := (a + b) * star (a - b)
    L * star L = 1 ∧ L ≠ 1 := by
  have hForm : (star a * a + star b * b) • (1 : CMatrix M M) +
      (star a * b + star b * a) • K = 1 := by
    rw [hEq] at hW
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hKh, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hK] at hW
    convert hW using 1
    module
  have hCross : star a * b + star b * a = 0 := by
    by_contra hc
    have hS : (star a * b + star b * a) • K =
        (1 - (star a * a + star b * b)) • (1 : CMatrix M M) := by
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
      exact hForm
    have h := congrArg (fun X : CMatrix M M => (star a * b + star b * a)⁻¹ • X) hS
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact hNs _ h
  have hMag : star a * a + star b * b = 1 := by
    rw [hCross, zero_smul, add_zero] at hForm
    let i : M := Classical.arbitrary M
    simpa using congrFun (congrFun hForm i) i
  have hd (d : ℝ) (hd : d = 1 ∨ d = -1) :
      (a + b * (d : ℂ)) * star (a + b * (d : ℂ)) = 1 := by
    rcases hd with rfl | rfl <;>
      simp only [star_add, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, star_neg] <;> first
      | linear_combination hMag + hCross
      | linear_combination hMag - hCross
  have hP := hd 1 (Or.inl rfl)
  have hM := hd (-1) (Or.inr rfl)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, ← sub_eq_add_neg] at hP hM
  refine ⟨by linear_combination hCross, hd, ?_, ?_⟩
  · simp only [star_mul', star_star]
    linear_combination ((a - b) * star (a - b)) * hP + hM
  · intro h
    have hn : a + b ≠ 0 := by intro he; simp [he] at hP
    have hz := (mul_eq_zero.mp (show (a + b) * (star (a + b) - star (a - b)) = 0 by
      linear_combination hP - h)).resolve_left hn
    have hq := congrArg star (sub_eq_zero.mp hz)
    simp only [star_star] at hq
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hb) (by linear_combination hq)

private theorem mixed_beta_phase_spectrum_of_population
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H G K V : CMatrix M M) (hConn : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal d + γ • H)
    (hG : Gᴴ = G) (hGs : G * G = 1) (hK : Kᴴ = K) (hKs : K * K = 1)
    (hV : Vᴴ * V = 1)
    (x y a b : ℂ) (hy : y ≠ 0) (hb : b ≠ 0)
    (W Q : CMatrix M M) (hW : Wᴴ * W = 1) (hQ : Qᴴ * Q = 1)
    (hW' : W = x • 1 + y • G) (hQ' : Q = a • 1 + b • K)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hConj : V * (Wᴴ * K * W) * Vᴴ = ε • G)
    (hDiagK : ∃ q, V * K * Vᴴ = Matrix.diagonal q)
    (hT : ∀ i j, i ≠ j → (Q * G * Qᴴ) i j = 0)
    (i j k : M) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hGij : G i j ≠ 0) (hGjk : G j k ≠ 0) (hGki : G k i ≠ 0)
    (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hABC : A + B + C = 1)
    (hPop : ∀ l : M, let v : M → ℂ := fun n => Vᴴ n l
      let t := (x • v + y • (Q * G * Qᴴ).mulVec v)
      InStrictB2L H ((A : ℂ) • ketBra v v +
        (B : ℂ) • ketBra (W.mulVec v) (W.mulVec v) + (C : ℂ) • ketBra t t))
    (L R : ℂ) (hL : L = (x + y) * star (x - y)) (hR : R = (a + b) * star (a - b))
    (hPhase : L.im ≠ 0 ∨ R.im ≠ 0) :
    let S := (1 / 2 : ℂ) • (G * K + K * G)
    A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∃ u : M → ℂ, u ≠ 0 ∧ S.mulVec u = (σ : ℂ) • u) ∧
      (∀ u : M → ℂ, S.mulVec u = (-(σ : ℂ)) • u → u = 0) ∧
      σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re) := by
  intro S
  let T := Q * G * Qᴴ
  have hVr := mul_eq_one_comm.mp hV
  have hWr := mul_eq_one_comm.mp hW
  have hQr := mul_eq_one_comm.mp hQ
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> norm_num [h]
  have hεn : ε ≠ 0 := by rcases hε with h | h <;> norm_num [h]
  have hGns (z : ℂ) : G ≠ z • 1 := fun eq => hGij (by rw [eq, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero])
  have hKns (z : ℂ) : K ≠ z • 1 := by
    intro hz
    have hf := hConj
    rw [hz] at hf
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW, hVr] at hf
    have h := congrArg (fun X : CMatrix M M => ε • X) hf
    simp only [smul_smul, hε2, one_smul] at h
    exact hGns _ h.symm
  obtain ⟨hxy, hWunit, hLunit, hLne⟩ :=
    affine_unitary_beta_phases G W hG hGs hGns hW x y hy hW'
  obtain ⟨hba, hQunit, hRunit, hRne⟩ :=
    affine_unitary_beta_phases K Q hK hKs hKns hQ a b hb hQ'
  change (x + y) * star (x - y) * star ((x + y) * star (x - y)) = 1 at hLunit
  change (x + y) * star (x - y) ≠ 1 at hLne
  change (a + b) * star (a - b) * star ((a + b) * star (a - b)) = 1 at hRunit
  change (a + b) * star (a - b) ≠ 1 at hRne
  rw [← hL] at hLunit hLne
  rw [← hR] at hRunit hRne
  have hKK (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hKs, one_mul]
  have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGs, one_mul]
  have hSG : Commute S G := by
    show S * G = G * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, hGG, hGs, mul_one, add_comm]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, hKK, hKs, mul_one, add_comm]
  have hWadj : Wᴴ = star x • 1 + star y • G := by
    rw [hW', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hG]
  have hQadj : Qᴴ = star a • 1 + star b • K := by
    rw [hQ', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hK]
  have hSW : Commute S W := (hW' ▸ ((Commute.one_right S).smul_right x).add_right (hSG.smul_right y))
  have hSW' : Commute S Wᴴ := (hWadj ▸ ((Commute.one_right S).smul_right (star x)).add_right (hSG.smul_right (star y)))
  have hSQ : Commute S Q := (hQ' ▸ ((Commute.one_right S).smul_right a).add_right (hSK.smul_right b))
  have hSQ' : Commute S Qᴴ := (hQadj ▸ ((Commute.one_right S).smul_right (star a)).add_right (hSK.smul_right (star b)))
  have hST : Commute S T := (hSQ.mul_right hSG).mul_right hSQ'
  have hKQ : Commute K Q :=
    hQ' ▸ ((Commute.one_right K).smul_right a).add_right ((Commute.refl K).smul_right b)
  have hKQ' : Commute K Qᴴ :=
    hQadj ▸ ((Commute.one_right K).smul_right (star a)).add_right ((Commute.refl K).smul_right (star b))
  have hS2 : (2 : ℂ) • S = G * K + K * G := by
    simp only [S, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  have hAnti : T * K + K * T = (2 : ℂ) • S := by
    calc
      _ = Q * (G * K + K * G) * Qᴴ := by
        have hk (Z : CMatrix M M) : K * (Q * Z) = Q * (K * Z) := by
          rw [← Matrix.mul_assoc, hKQ.eq, Matrix.mul_assoc]
        simp only [T, Matrix.mul_assoc, hk, hKQ'.symm.eq, Matrix.mul_add, Matrix.add_mul]
      _ = _ := by
        rw [← hS2, Matrix.mul_smul, Matrix.smul_mul, ← hSQ.eq, Matrix.mul_assoc S Q Qᴴ, hQr, mul_one]
  have hSh : S.IsHermitian := by
    show Sᴴ = S
    simp [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hG, hK, add_comm]
  have hTs : T * T = 1 := by
    simp only [T, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ, one_mul, hGG, hQr]
  have hTh : Tᴴ = T := by
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG, Matrix.mul_assoc]
  have hSG' : Commute (V * S * Vᴴ) G := by
    let X := Wᴴ * K * W
    have hSX : Commute S X := (hSW'.mul_right hSK).mul_right hSW
    have hf (Y Z : CMatrix M M) : (V * Y * Vᴴ) * (V * Z * Vᴴ) = V * (Y * Z) * Vᴴ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul]
    have hGX : G = ε • (V * X * Vᴴ) := by
      simp only [X, hConj, smul_smul, hε2, one_smul]
    show (V * S * Vᴴ) * G = G * (V * S * Vᴴ)
    rw [hGX, Matrix.mul_smul, Matrix.smul_mul, hf, hf, hSX.eq]
  have hNS : ¬ ∃ z : ℂ, S * S = z • (1 : CMatrix M M) := by
    intro ⟨z, hz⟩
    exact triangle_mixed_beta_scalar_anticommutator_square_false G K Q hGs hKs hK hQ hQr a b z hQ'
      (by linear_combination hba) hT hz i j k hij hjk hki hGij hGjk hGki
  let U : CMatrix M M := hSh.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (CMatrix M M) (star hSh.eigenvectorUnitary)
  let ev := hSh.eigenvalues
  let F := Matrix.diagonal (fun i => (ev i : ℂ))
  have hF : φ S = F := hSh.conjStarAlgAut_star_eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hSh.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  have hφ (X : CMatrix M M) : φ X = Uᴴ * X * U :=
    Unitary.conjStarAlgAut_star_apply hSh.eigenvectorUnitary X
  have hSpec : S = U * F * Uᴴ := by
    have hz := hSh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hz
    exact hz
  let f (v : M → ℂ) := Uᴴ.mulVec v
  have hf : Function.Injective f := by
    intro v w he
    have hz := congrArg U.mulVec he
    simpa only [f, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec] using hz
  have hfv (X : CMatrix M M) (v : M → ℂ) : f (X.mulVec v) = (φ X).mulVec (f v) := by
    rw [hφ]
    simp only [f, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU', mul_one]
  have hfs (t : ℂ) (v : M → ℂ) : f (t • v) = t • f v := Matrix.mulVec_smul _ _ _
  have hfa (v w : M → ℂ) : f (v + w) = f v + f w := Matrix.mulVec_add _ _ _
  have hKet (v w : M → ℂ) : φ (ketBra v w) = ketBra (f v) (f w) := by
    rw [hφ, mul_ketBra_left]
    ext i j
    simp only [ketBra_apply_f, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      f, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcomm {X Y : CMatrix M M} (h : Commute X Y) : Commute (φ X) (φ Y) := by
    change φ X * φ Y = φ Y * φ X
    rw [← map_mul, ← map_mul, h.eq]
  have hHerm {X : CMatrix M M} (h : Xᴴ = X) : (φ X)ᴴ = φ X := by
    change star (φ X) = φ X
    rw [← map_star, Matrix.star_eq_conjTranspose, h]
  have hTs' : φ T * φ T = 1 := by rw [← map_mul, hTs, map_one]
  have hKs' : φ K * φ K = 1 := by rw [← map_mul, hKs, map_one]
  have hT' : Commute (φ T) F := hF ▸ hcomm hST.symm
  have hK' : Commute (φ K) F := hF ▸ hcomm hSK.symm
  have hG'' : Commute (φ G) F := hF ▸ hcomm hSG.symm
  have hAnti' : φ T * φ K + φ K * φ T = (2 : ℂ) • F := by
    rw [← map_mul, ← map_mul, ← map_add, hAnti, map_smul, hF]
  have hev (i : M) : -1 ≤ ev i ∧ ev i ≤ 1 := by
    let P := φ T + φ K
    let N := φ T - φ K
    have hP : Pᴴ * P = (2 : ℂ) • (1 + F) := by
      simp only [P, Matrix.conjTranspose_add, hHerm hTh, hHerm hK, Matrix.mul_add,
        Matrix.add_mul, hTs', hKs', smul_add]
      have hh := hAnti'
      linear_combination (norm := module) hh
    have hN : Nᴴ * N = (2 : ℂ) • (1 - F) := by
      simp only [N, Matrix.conjTranspose_sub, hHerm hTh, hHerm hK, Matrix.mul_sub,
        Matrix.sub_mul, hTs', hKs', smul_sub]
      have hh := hAnti'
      linear_combination (norm := module) -hh
    have h1 := (Matrix.posSemidef_conjTranspose_mul_self P).diag_nonneg (i := i)
    have h2 := (Matrix.posSemidef_conjTranspose_mul_self N).diag_nonneg (i := i)
    rw [hP] at h1
    rw [hN] at h2
    have hr : (0 : ℝ) ≤ (2 * (1 + (ev i : ℂ))).re :=
      ((Complex.le_def.mp (by simpa only [F, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq] using h1)).1)
    have hr' : (0 : ℝ) ≤ (2 * (1 - (ev i : ℂ))).re :=
      ((Complex.le_def.mp (by simpa only [F, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq] using h2)).1)
    simp [Complex.mul_re, Complex.add_re] at hr
    simp [Complex.mul_re, Complex.sub_re] at hr'
    constructor <;> linarith
  obtain ⟨e, he⟩ := hDiagK
  have hESq : Matrix.diagonal e * Matrix.diagonal e = 1 := by
    rw [← he, Matrix.mul_assoc (V * K) Vᴴ (V * K * Vᴴ), Matrix.mul_assoc V K Vᴴ,
      ← Matrix.mul_assoc Vᴴ V (K * Vᴴ), hV, one_mul, Matrix.mul_assoc, hKK, hVr]
  have heSign (l : M) : e l = 1 ∨ e l = -1 := by
    have hz := congrFun (congrFun hESq l) l
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hz
    exact sq_eq_one_iff.mp (by rw [sq]; exact hz)
  have hKV : K * Vᴴ = Vᴴ * Matrix.diagonal e := by
    rw [← he, Matrix.mul_assoc V K Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV, one_mul]
  have hTd : T = Matrix.diagonal (fun i => T i i) := by
    ext i j
    by_cases he : i = j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ he]
      exact hT i j he
  have hRow (l i j : M) (hi : (V * U) l i ≠ 0) (hj : (V * U) l j ≠ 0) (hij : ev i ≠ ev j) :
      (ev i ^ 2 ≠ ev j ^ 2 →
        A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (ev i = σ ∨ ev j = σ) ∧
          σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re)) ∧
      (ev i = 1 → ev j = -1 → A = 1/2) := by
    let v : M → ℂ := fun n => Vᴴ n l
    let w := x • v + y • T.mulVec v
    have hKv : K.mulVec v = e l • v := by
      funext n
      change (K * Vᴴ) n l = e l * Vᴴ n l
      rw [hKV, Matrix.mul_diagonal, mul_comm]
    obtain ⟨η, hη, hηE⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ (η : ℂ) = e l := by
      rcases heSign l with eg | eg
      · exact ⟨1, Or.inl rfl, by simpa using eg.symm⟩
      · exact ⟨-1, Or.inr rfl, by simpa using eg.symm⟩
    have hη2 : (η : ℂ) * η = 1 := by rcases hη with h | h <;> norm_num [h]
    let μ := if η = 1 then star R else R
    have hμn : μ * star μ = 1 := by
      rcases hη with eq | eq
      · have hM : μ = star R := by simp [μ, eq]
        rw [hM, star_star, mul_comm, hRunit]
      · have hM : μ = R := by simp [μ, eq, show (-1 : ℝ) ≠ 1 by norm_num]
        rw [hM, hRunit]
    have hqInv : (a + b * (η : ℂ)) * star (a + b * (η : ℂ)) = 1 := hQunit η hη
    have hμForm : μ = (a - b * (η : ℂ)) * star (a + b * (η : ℂ)) := by
      rcases hη with eq | eq
      · simp [μ, eq, hR, star_mul', mul_comm]
      · simp [μ, eq, hR, sub_eq_add_neg, show (-1 : ℝ) ≠ 1 by norm_num]
    have hQv : Qᴴ.mulVec v = star (a + b * (η : ℂ)) • v := by
      rw [hQadj]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKv, ← hηE,
        smul_smul, ← add_smul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hKGv : K.mulVec (G.mulVec v) = (2 : ℂ) • S.mulVec v - (η : ℂ) • G.mulVec v := by
      have hz := congrArg (fun X : CMatrix M M => X.mulVec v) hS2
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hKv,
        Matrix.mulVec_smul, ← hηE] at hz
      exact eq_sub_of_add_eq' hz.symm
    have hTv : T.mulVec v = μ • G.mulVec v + ((η : ℂ) * (1 - μ)) • S.mulVec v := by
      change (Q * G * Qᴴ).mulVec v = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_smul, Matrix.mulVec_smul]
      conv_lhs =>
        rw [hQ', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKGv]
      simp only [smul_sub, smul_add, smul_smul, hμForm]
      have ha : (η : ℂ) * (1 - (a - b * (η : ℂ)) * star (a + b * (η : ℂ))) =
          2 * b * star (a + b * (η : ℂ)) := by
        linear_combination -(η : ℂ) * hqInv + (2 * b * star (a + b * (η : ℂ))) * hη2
      rw [ha]
      module
    have hGv : G.mulVec v = star μ • T.mulVec v + ((η : ℂ) * (1 - star μ)) • S.mulVec v := by
      rw [hTv, smul_add, smul_smul, smul_smul, mul_comm (star μ) μ, hμn, one_smul, add_assoc,
        ← add_smul]
      have heq : star μ * ((η : ℂ) * (1 - μ)) + (η : ℂ) * (1 - star μ) = 0 := by
        linear_combination -(η : ℂ) * hμn
      rw [heq, zero_smul, add_zero]
    have hRead := hPop l
    change InStrictB2L H ((A : ℂ) • ketBra v v + (B : ℂ) • ketBra (W.mulVec v) (W.mulVec v) +
      (C : ℂ) • ketBra w w) at hRead
    obtain ⟨δ, c, hEq⟩ := shadow_shifted_form H _ d γ hγ hRead
    let D := Matrix.diagonal δ
    have hD : Commute D T := by
      show D * T = T * D
      rw [hTd]
      simp only [D, Matrix.diagonal_mul_diagonal, mul_comm]
    let E := (A : ℂ) • ketBra v v + (B : ℂ) • ketBra (W.mulVec v) (W.mulVec v) + (C : ℂ) • ketBra w w
    have hE : φ E = (A : ℂ) • ketBra (f v) (f v) + (B : ℂ) • ketBra (f (W.mulVec v)) (f (W.mulVec v)) +
        (C : ℂ) • ketBra (f w) (f w) := by simp only [E, map_add, map_smul, hKet]
    have hED : φ E = φ D + c • φ G := by
      change E = D + c • (Matrix.diagonal d + γ • H) at hEq
      rw [hEq, ← hG', map_add, map_smul]
    have hKv' : (φ K).mulVec (f v) = (η : ℂ) • f v := by
      rw [← hfv, hKv, ← hηE, hfs]
    let z (d t : ℝ) := x + y * star μ * (d : ℂ) + (η : ℂ) * y * (1 - star μ) * (t : ℂ)
    have hP (t : Qubit) : Commute (invSectorP (φ T) t) F :=
      (commute_invSectorP_right hT'.symm t).symm
    have hRt (t : Qubit) : invSectorP (φ T) t * φ T = betaSectorSign t • invSectorP (φ T) t := by
      fin_cases t
      · simp [invSectorP, betaSectorSign, Matrix.add_mul, hTs', add_comm]
      · change invSectorP (φ T) 1 * φ T = (-1 : ℂ) • invSectorP (φ T) 1
        simp only [invSectorP, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hTs', neg_one_smul]
        module
    have hFv (t : Qubit) (m : M) : (invSectorP (φ T) t).mulVec (F.mulVec (f v)) m =
        (ev m : ℂ) * (invSectorP (φ T) t).mulVec (f v) m := by
      rw [Matrix.mulVec_mulVec, (hP t).eq, ← Matrix.mulVec_mulVec]
      simp only [F, Matrix.mulVec_diagonal]
    have hTt (t : Qubit) : (invSectorP (φ T) t).mulVec ((φ T).mulVec (f v)) =
        betaSectorSign t • (invSectorP (φ T) t).mulVec (f v) := by
      rw [Matrix.mulVec_mulVec, hRt, Matrix.smul_mulVec]
    have hP₁ (t : Qubit) (m : M) :
        (invSectorP (φ T) t).mulVec (f (W.mulVec v)) m =
          (x + y * star μ * betaSectorSign t + (η : ℂ) * y * (1 - star μ) * (ev m : ℂ)) *
            (invSectorP (φ T) t).mulVec (f v) m := by
      rw [hW', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hGv, hfa, hfs, hfs, hfa, hfs, hfs, hfv, hfv, hF]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hTt, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hFv]
      ring
    have hP₂ (t : Qubit) (m : M) : (invSectorP (φ T) t).mulVec (f w) m =
        (x + y * betaSectorSign t) * (invSectorP (φ T) t).mulVec (f v) m := by
      simp only [w, hfa, hfs, hfv, Matrix.mulVec_add, Matrix.mulVec_smul, hTt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hRaw := phase_population_projected_cross (φ G) (φ K) (φ T) (hHerm hTh) hTs' ev
      hT' hK' hG'' hAnti' (f v) (f (W.mulVec v)) (f w) (η : ℂ)
      (hη.imp (fun ez => by exact_mod_cast ez) (fun ez => by exact_mod_cast ez)) hKv'
      (A : ℂ) (B : ℂ) (C : ℂ) (φ E) hE (φ D) (hcomm hD) c hED (fun t l => x + y * star μ * betaSectorSign t + (η : ℂ) * y * (1 - star μ) * (l : ℂ))
      _ hP₁ hP₂
    have hEntry (i : M) : f v i = star ((V * U) l i) := by
      change (Uᴴ * Vᴴ) i l = _
      rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply]
    have hi' : f v i ≠ 0 := by rw [hEntry]; exact star_ne_zero.mpr hi
    have hj' : f v j ≠ 0 := by rw [hEntry]; exact star_ne_zero.mpr hj
    apply phased_cross_classify x y hy hxy hWunit L hL R hRunit hRne A B C hA hB hC hABC
      η hη μ rfl z (fun _ _ => rfl) (ev i) (ev j) (hev i) (hev j) hij
    have hCross (i j : M) (hi : f v i ≠ 0) (hj : f v j ≠ 0) (hne : ev i ≠ ev j)
        (d : ℝ) (hd : d = 1 ∨ d = -1)
        (hiS : ev i ≠ 1 ∧ ev i ≠ -1 ∨ ev i = η * d)
        (hjS : ev j ≠ 1 ∧ ev j ≠ -1 ∨ ev j = η * -d) :
        (A : ℂ) + (B : ℂ) * (z d (ev i) * star (z (-d) (ev j))) +
          (C : ℂ) * ((x + y * (d : ℂ)) * star (x + y * ((-d : ℝ) : ℂ))) = 0 := by
      have hCast (t : Qubit) (r : ℝ) (hr : betaSectorSign t = (r : ℂ))
          (m : M) (h : ev m ≠ 1 ∧ ev m ≠ -1 ∨ ev m = η * r) :
          ev m ≠ 1 ∧ ev m ≠ -1 ∨ (ev m : ℂ) = (η : ℂ) * betaSectorSign t := by
        rw [hr]
        exact h.imp id (fun e => by exact_mod_cast e)
      rcases hd with rfl | rfl
      · have h0 : betaSectorSign 0 = ((1 : ℝ) : ℂ) := by norm_num [betaSectorSign]
        have h1 : betaSectorSign 1 = Complex.ofReal (-(1 : ℝ)) := by norm_num [betaSectorSign]
        simpa only [h0, h1, z] using hRaw i j hi hj hne 0 1 (by decide)
          (hCast 0 1 h0 i hiS) (hCast 1 (-1) h1 j hjS)
      · have h0 : betaSectorSign 0 = Complex.ofReal (-(-1 : ℝ)) := by norm_num [betaSectorSign]
        have h1 : betaSectorSign 1 = ((-1 : ℝ) : ℂ) := by norm_num [betaSectorSign]
        simpa only [h0, h1, z] using hRaw i j hi hj hne 1 0 (by decide)
          (hCast 1 (-1) h1 i hiS) (hCast 0 (-(-1)) h0 j hjS)
    intro l m hlm d hd hl hm
    rcases hlm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hCross i j hi' hj' hij d hd hl hm
    · exact hCross j i hj' hi' hij.symm d hd hl hm
  obtain ⟨hHalf, σ, hσ, ⟨r, hr⟩, hAbsent, heq⟩ := phase_population_spectral_class H hConn d γ hγ
    G S V U hG' hV hU ev hSpec hSG' A L R (unit_phase_re_lt_one L hLunit hLne)
    (unit_phase_re_lt_one R hRunit hRne) hPhase hNS
    (fun l i j hi hj hneq => (hRow l i j hi hj (fun hz => hneq (by rw [hz]))).1 hneq)
    (fun l i j hi hj hs ht => (hRow l i j hi hj (by rw [hs, ht]; norm_num)).2 hs ht)
  refine ⟨hHalf, σ, hσ, ?_, ?_, heq⟩
  · let u := U.mulVec (Pi.single r 1)
    have hfU : f u = Pi.single r 1 := by simp only [u, f, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    refine ⟨u, ?_, ?_⟩
    · intro hz
      have hz' := congrFun (congrArg f hz) r
      simp [hfU, f] at hz'
    · apply hf
      rw [hfv, hF, hfs, hfU]
      funext m
      simp only [F, Matrix.mulVec_diagonal]
      by_cases hm : m = r
      · subst m; simp [hr]
      · simp [Pi.single_eq_of_ne hm]
  · intro u hu
    apply hf
    have hz := congrArg f hu
    rw [hfv, hF, hfs] at hz
    funext m
    have hm := congrFun hz m
    simp only [F, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hm
    have hnm : (ev m : ℂ) + σ ≠ 0 := by
      intro h
      apply hAbsent m
      exact_mod_cast eq_neg_of_add_eq_zero_left h
    have hm' : ((ev m : ℂ) + σ) * f u m = 0 := by linear_combination hm
    exact (mul_eq_zero.mp hm').resolve_left hnm |>.trans (by simp [f])

private structure RelativePhaseBetaBlocks {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) where
  row : Equiv.Perm Qubit
  col : Equiv.Perm Qubit
  V : CMatrix M M
  W : CMatrix M M
  Q : CMatrix M M
  K : CMatrix M M
  r : ℝ
  s : ℝ
  hr : 0 < r
  hs : 0 < s
  hrs : r * r + s * s = 1
  hV : Vᴴ * V = 1
  hW : Wᴴ * W = 1
  hQ : Qᴴ * Q = 1
  hKh : Kᴴ = K
  hKs : K * K = 1
  x : ℂ
  y : ℂ
  a : ℂ
  b : ℂ
  hy : y ≠ 0
  hb : b ≠ 0
  hW' : W = x • 1 + y • G
  hQ' : Q = a • 1 + b • K
  ε : ℂ
  hε : ε = 1 ∨ ε = -1
  hConj : V * (Wᴴ * K * W) * Vᴴ = ε • G
  hDiagK : ∃ q, V * K * Vᴴ = Matrix.diagonal q
  hT : ∀ i j, i ≠ j → (Q * G * Qᴴ) i j = 0
  h00 : gBlk g (row 0) (col 0) = (r : ℂ) • V
  h01 : gBlk g (row 0) (col 1) = (s : ℂ) • (V * Qᴴ)
  h10 : gBlk g (row 1) (col 0) = (s : ℂ) • (V * Wᴴ)
  h11 : gBlk g (row 1) (col 1) = (-(r : ℂ)) • (V * Wᴴ * Qᴴ)

private theorem RelativePhaseBetaBlocks.adjoint
    {M : Type} [Fintype M] [DecidableEq M]
    {G : CMatrix M M} (hG : Gᴴ = G) (hGs : G * G = 1)
    {g : CMatrix (Qubit × M) (Qubit × M)} (F : RelativePhaseBetaBlocks G g) :
    ∃ R : RelativePhaseBetaBlocks G gᴴ,
      R.x = -F.a ∧ R.y = -(F.ε * F.b) ∧ R.a = -F.x ∧ R.b = -F.y ∧
      R.K = F.V * G * F.Vᴴ := by
  let V := F.V
  let W := F.W
  let Q := F.Q
  let K := F.K
  let ε := F.ε
  let V' := -(Q * W * Vᴴ)
  let W' := -(V * Wᴴ * Q * W * Vᴴ)
  let Q' := -(V * W * Vᴴ)
  let K' := V * G * Vᴴ
  have hε2 : ε * ε = 1 := by rcases F.hε with h | h <;> norm_num [ε, h]
  have hεn : ε ≠ 0 := by rcases F.hε with h | h <;> norm_num [ε, h]
  have hVl : Vᴴ * V = 1 := F.hV
  have hWl : Wᴴ * W = 1 := F.hW
  have hQl : Qᴴ * Q = 1 := F.hQ
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
  have hQr : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQl
  have hWv (X : CMatrix M M) : W * (Wᴴ * X) = X := by rw [← Matrix.mul_assoc, hWr, one_mul]
  have hWv' (X : CMatrix M M) : Wᴴ * (W * X) = X := by rw [← Matrix.mul_assoc, hWl, one_mul]
  have hVv (X : CMatrix M M) : V * (Vᴴ * X) = X := by rw [← Matrix.mul_assoc, hVr, one_mul]
  have hVv' (X : CMatrix M M) : Vᴴ * (V * X) = X := by rw [← Matrix.mul_assoc, hVl, one_mul]
  have hQv (X : CMatrix M M) : Q * (Qᴴ * X) = X := by rw [← Matrix.mul_assoc, hQr, one_mul]
  have hQv' (X : CMatrix M M) : Qᴴ * (Q * X) = X := by rw [← Matrix.mul_assoc, hQl, one_mul]
  have hGW : Commute G W := by
    rw [show W = F.x • 1 + F.y • G from F.hW']
    exact ((Commute.one_right G).smul_right _).add_right ((Commute.refl G).smul_right _)
  have hWGW : W * G * Wᴴ = G := by rw [← hGW.eq, Matrix.mul_assoc, hWr, mul_one]
  have hWGW' : Wᴴ * G * W = G := by rw [Matrix.mul_assoc, hGW.eq, hWv']
  have hVC : Vᴴ * G * V = ε • (Wᴴ * K * W) := by
    have h := congrArg (fun X : CMatrix M M => ε • (Vᴴ * X * V)) F.hConj
    change ε • (Vᴴ * (V * (Wᴴ * K * W) * Vᴴ) * V) = ε • (Vᴴ * (ε • G) * V) at h
    simpa only [Matrix.mul_assoc, hVv', hVl, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hε2, one_smul] using h.symm
  have hV' : V'ᴴ * V' = 1 := by
    simp only [V', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc, hQv', hWv', hVr]
  have hW' : W'ᴴ * W' = 1 := by
    simp only [W', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc, hVv', hWv, hQv', hWv', hVr]
  have hQ' : Q'ᴴ * Q' = 1 := by
    simp only [Q', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc, hVv', hWv', hVr]
  have hK'h : K'ᴴ = K' := by simp only [K', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG, Matrix.mul_assoc]
  have hK's : K' * K' = 1 := by
    have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGs, one_mul]
    simp only [K', Matrix.mul_assoc, hVv', hGG, hVr]
  have hW'aff : W' = (-F.a) • 1 + (-(ε * F.b)) • G := by
    have hWQ : V * Wᴴ * Q * W * Vᴴ =
        F.a • (1 : CMatrix M M) + (ε * F.b) • G := by
      have hh : V * (Wᴴ * K * W) * Vᴴ = ε • G := F.hConj
      change _ = _
      rw [show Q = F.a • 1 + F.b • K from F.hQ']
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, Matrix.mul_assoc, hWv', hVr]
      have h := congrArg (fun X : CMatrix M M => F.b • X) hh
      simp only [Matrix.mul_assoc, smul_smul, mul_comm F.b ε] at h
      rw [h]
    simp only [W', hWQ, neg_add, neg_smul]
  have hQ'aff : Q' = (-F.x) • 1 + (-F.y) • K' := by
    simp only [Q', show W = F.x • 1 + F.y • G from F.hW', Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVr, K', neg_smul, neg_add]
  have hBlkV : V' * W'ᴴ = W * Vᴴ := by
    simp only [V', W', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, hVv', hWv, hQv]
  have hConj' : V' * (W'ᴴ * K' * W') * V'ᴴ = (1 : ℂ) • G := by
    have hh : W' * V'ᴴ = V * Wᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose hBlkV
    calc
      _ = (V' * W'ᴴ) * K' * (W' * V'ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hBlkV, hh, one_smul]
        simp only [K', Matrix.mul_assoc, hVv']
        simpa only [Matrix.mul_assoc] using hWGW
  have hDiagK' : V' * K' * V'ᴴ = Q * G * Qᴴ := by
    calc
      _ = Q * (W * G * Wᴴ) * Qᴴ := by
        simp only [V', K', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.mul_assoc, hVv']
      _ = _ := by rw [hWGW]
  have hT' : Q' * G * Q'ᴴ = ε • (V * K * Vᴴ) := by
    calc
      _ = V * W * (Vᴴ * G * V) * Wᴴ * Vᴴ := by
        simp only [Q', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = _ := by
        rw [hVC, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc, hWv, hWr, mul_one]
  have hV'Q' : V' * Q'ᴴ = Q * Vᴴ := by
    simp only [V', Q', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc, hVv', hWv]
  have hLast : V' * W'ᴴ * Q'ᴴ = -Vᴴ := by
    rw [hBlkV]
    simp only [Q', Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.mul_assoc, hVv', hWv]
  let τ : Equiv.Perm Qubit := Equiv.swap 0 1
  refine ⟨{
    row := τ.trans F.col,
    col := τ.trans F.row,
    V := V', W := W', Q := Q', K := K', r := F.r, s := F.s,
    hr := F.hr, hs := F.hs, hrs := F.hrs,
    hV := hV', hW := hW', hQ := hQ', hKh := hK'h, hKs := hK's,
    x := -F.a, y := -(ε * F.b), a := -F.x, b := -F.y,
    hy := neg_ne_zero.mpr (mul_ne_zero hεn F.hb), hb := neg_ne_zero.mpr F.hy,
    hW' := hW'aff, hQ' := hQ'aff, ε := 1, hε := Or.inl rfl, hConj := hConj',
    hDiagK := ⟨fun i => (Q * G * Qᴴ) i i, by
      rw [hDiagK']
      ext i j
      by_cases e : i = j
      · subst j; simp
      · rw [Matrix.diagonal_apply_ne _ e]
        exact F.hT i j e⟩,
    hT := by
      intro i j hij
      obtain ⟨t, ht⟩ := F.hDiagK
      rw [hT', show V * K * Vᴴ = Matrix.diagonal t from ht, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ hij, smul_zero],
    h00 := ?_, h01 := ?_, h10 := ?_, h11 := ?_}, rfl,rfl,rfl,rfl,rfl⟩
  · change gBlk gᴴ (F.col 1) (F.row 1) = _
    rw [gBlk_conjTranspose, F.h11]
    simp [V', V, W, Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · change gBlk gᴴ (F.col 1) (F.row 0) = (F.s : ℂ) • (V' * Q'ᴴ)
    rw [gBlk_conjTranspose, F.h01, hV'Q']
    simp [V, Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · change gBlk gᴴ (F.col 0) (F.row 1) = (F.s : ℂ) • (V' * W'ᴴ)
    rw [gBlk_conjTranspose, F.h10, hBlkV]
    simp [V, W, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · change gBlk gᴴ (F.col 0) (F.row 0) = (-(F.r : ℂ)) • (V' * W'ᴴ * Q'ᴴ)
    rw [gBlk_conjTranspose, F.h00, hLast]
    simp [V, Matrix.conjTranspose_smul]

private theorem RelativePhaseBetaBlocks.population
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (F : RelativePhaseBetaBlocks G g)
    (l : Qubit × B) :
    let v : (Qubit × B) → ℂ := fun n => F.Vᴴ n l
    let t := F.x • v + F.y • (F.Q * G * F.Qᴴ).mulVec v
    let r := F.r * F.r
    let s := F.s * F.s
    let p := q (F.col 0)
    let u := q (F.col 1)
    InStrictB2L H (((p * r + u * s : ℝ) : ℂ) • ketBra v v +
      ((p * s : ℝ) : ℂ) • ketBra (F.W.mulVec v) (F.W.mulVec v) +
      ((u * r : ℝ) : ℂ) • ketBra t t) := by
  intro v t r s p u
  let M := Qubit × B
  let V := F.V
  let K := F.K
  let Q := F.Q
  let W := F.W
  let T := Q * G * Qᴴ
  obtain ⟨e, he⟩ := F.hDiagK
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp F.hV
  have hKV : K * Vᴴ = Vᴴ * Matrix.diagonal e := by
    rw [← he, Matrix.mul_assoc V K Vᴴ, ← Matrix.mul_assoc Vᴴ V, F.hV, one_mul]
  have heSq : Matrix.diagonal e * Matrix.diagonal e = 1 := by
    rw [← he, Matrix.mul_assoc (V * K) Vᴴ (V * K * Vᴴ), Matrix.mul_assoc V K Vᴴ,
      ← Matrix.mul_assoc Vᴴ V (K * Vᴴ), F.hV, one_mul]
    have hk (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, F.hKs, one_mul]
    simp only [Matrix.mul_assoc, hk, hVV']
  have heS : e l = 1 ∨ e l = -1 := by
    have h := congrFun (congrFun heSq l) l
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
    exact sq_eq_one_iff.mp (by rw [sq]; exact h)
  have hKv : K.mulVec v = e l • v := by
    funext n
    change (K * Vᴴ) n l = e l * Vᴴ n l
    rw [hKV, Matrix.mul_diagonal, mul_comm]
  let f := F.a + F.b * e l
  have hQv : Q.mulVec v = f • v := by
    rw [show Q = F.a • 1 + F.b • K from F.hQ', Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hKv, smul_smul, ← add_smul]
  have hf : f * star f = 1 := by
    have hEq := congrArg (fun v : M → ℂ => Qᴴ.mulVec v) hQv
    have hQadj : Qᴴ = star F.a • 1 + star F.b • K := by
      rw [show Q = F.a • 1 + F.b • K from F.hQ', Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, F.hKh]
    have heStar : star (e l) = e l := by rcases heS with h | h <;> simp [h]
    have hQv' : Qᴴ.mulVec v = star f • v := by
      rw [hQadj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKv,
        smul_smul, ← add_smul]
      simp only [f, star_add, star_mul', heStar]
    have hQQ : Qᴴ * Q = 1 := F.hQ
    simp only [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, Matrix.mulVec_smul, hQv', smul_smul] at hEq
    have hvNe : v ≠ 0 := by
      intro hz
      have heq := congrFun (congrFun hVV' l) l
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero (fun i _ => by
        have h := congrFun hz i
        change Vᴴ i l = 0 at h
        rw [h, mul_zero])] at heq
      exact zero_ne_one heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (f * star f - 1) • v = 0 by
      rw [sub_smul, one_smul, ← hEq, sub_self])).resolve_right hvNe)
  have hQWv : Q.mulVec (W.mulVec v) = f • t := by
    have hQG : Q * G = T * Q := by
      rw [show T = Q * G * Qᴴ from rfl, Matrix.mul_assoc, Matrix.mul_assoc,
        show Qᴴ * Q = 1 from F.hQ, mul_one]
    rw [show W = F.x • 1 + F.y • G from F.hW',
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQG,
      ← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_smul]
    change _ = f • (F.x • v + F.y • T.mulVec v)
    module
  let col (X : CMatrix M M) (k : M) : M → ℂ := fun i => X i k
  have hMul (X Y : CMatrix M M) (k : M) : col (X * Y) k = X.mulVec (col Y k) := rfl
  have hSmul (z : ℂ) (X : CMatrix M M) (k : M) : col (z • X) k = z • col X k := rfl
  have hv : col Vᴴ l = v := rfl
  have h00 : (gBlk g (F.row 0) (F.col 0))ᴴ = (F.r : ℂ) • Vᴴ := by rw [F.h00, Matrix.conjTranspose_smul]; simp [V]
  have h01 : (gBlk g (F.row 0) (F.col 1))ᴴ = (F.s : ℂ) • (Q * Vᴴ) := by
    rw [F.h01, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [V, Q]
  have h10 : (gBlk g (F.row 1) (F.col 0))ᴴ = (F.s : ℂ) • (W * Vᴴ) := by
    rw [F.h10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [V, W]
  have h11 : (gBlk g (F.row 1) (F.col 1))ᴴ = (-(F.r : ℂ)) • (Q * (W * Vᴴ)) := by
    rw [F.h11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simp [V, W, Q]
  let E (b c : Qubit) := ketBra (col (gBlk g b c)ᴴ l) (col (gBlk g b c)ᴴ l)
  let P := compressedEffect ctx.ω.matrix (localLiftB g) l
  have hRead : P = ∑ b : Qubit, (q b : ℂ) • (E (F.row 0) b + E (F.row 1) b) := by
    rw [Fin.sum_univ_two]
    exact diagonal_marginal_pop_readout ctx q hMarg g F.row l
  rw [← Equiv.sum_comp F.col (fun b => (q b : ℂ) • (E (F.row 0) b + E (F.row 1) b)),
    Fin.sum_univ_two] at hRead
  have hStarR : star (F.r : ℂ) = (F.r : ℂ) := by simp
  have hStarS : star (F.s : ℂ) = (F.s : ℂ) := by simp
  have hE : P = (((p * r + u * s : ℝ) : ℂ) • ketBra v v +
      ((p * s : ℝ) : ℂ) • ketBra (F.W.mulVec v) (F.W.mulVec v) +
      ((u * r : ℝ) : ℂ) • ketBra t t) := by
    have hScale (a : ℂ) (v : M → ℂ) :
        ketBra (a • (f • v)) (a • (f • v)) = (a * star a) • ketBra v v := by
      rw [ketBra_pair_smul, ketBra_pair_smul, hf, one_smul]
    rw [hRead]
    simp only [E, h00, h01, h10, h11, hSmul, hMul, hv, hQv, hQWv]
    rw [hScale, hScale]
    simp only [ketBra_pair_smul, hStarR, hStarS, star_neg, neg_mul_neg]
    change _ = (((p * r + u * s : ℝ) : ℂ) • ketBra v v +
      ((p * s : ℝ) : ℂ) • ketBra (F.W.mulVec v) (F.W.mulVec v) +
      ((u * r : ℝ) : ℂ) • ketBra t t)
    dsimp only [p, u, r, s]
    push_cast
    module
  obtain ⟨δ, c, hL⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hg l
  rw [← hE]
  exact ⟨fun i => (δ i : ℂ), (c : ℂ), hL⟩

private theorem relative_phase_im_ne_zero (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : y * star x = -(x * star y)) :
    ((x + y) * star (x - y)).im ≠ 0 := by
  intro he
  have hreal : (y * star x).re = 0 := by
    have h := congrArg Complex.re hxy
    simp only [Complex.mul_re, Complex.neg_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h ⊢
    linear_combination h / 2
  have him : (y * star x).im = 0 := by
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im] at he ⊢
    linear_combination he / 2
  exact (mul_ne_zero hy (star_ne_zero.mpr hx)) (Complex.ext (by simpa using hreal) (by simpa using him))

/-- The relative phases exchange roles under adjoint. The projected
population equations in the two orientations then have incompatible weights. -/
private theorem ctx_relative_phase_mixed_beta_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal d + γ • H)
    (hG : Gᴴ = G) (hGs : G * G = 1)
    (i j k : Qubit × B) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hGij : G i j ≠ 0) (hGjk : G j k ≠ 0) (hGki : G k i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ) (hq : ∀ i, 0 < q i) (hqSum : ∑ i, q i = 1)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (F : RelativePhaseBetaBlocks G g)
    (hPhase : F.x ≠ 0 ∨ F.a ≠ 0) : False := by
  let M := Qubit × B
  have hNe : H ≠ 0 := by
    intro hn
    apply hGij
    rw [hG', hn, smul_zero, add_zero, Matrix.diagonal_apply_ne _ hij]
  have hGns (z : ℂ) : G ≠ z • 1 :=
    fun eq => hGij (by rw [eq, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero])
  have hSpec (g : CMatrix (Qubit × M) (Qubit × M)) (hg : localLiftB g ∈ ctx.G)
      (X : RelativePhaseBetaBlocks G g) :
      let A := q (X.col 0) * (X.r * X.r) + q (X.col 1) * (X.s * X.s)
      let L := (X.x + X.y) * star (X.x - X.y)
      let R := (X.a + X.b) * star (X.a - X.b)
      let S := (1 / 2 : ℂ) • (G * X.K + X.K * G)
      0 < A ∧ L.re < 1 ∧ R.re < 1 ∧
        ((L.im ≠ 0 ∨ R.im ≠ 0) →
          A < 1/2 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            (∃ u : M → ℂ, u ≠ 0 ∧ S.mulVec u = (σ : ℂ) • u) ∧
            (∀ u : M → ℂ, S.mulVec u = (-(σ : ℂ)) • u → u = 0) ∧
            σ * L.im * (1 - R.re) = -(1 - 2 * A) * R.im * (1 - L.re)) := by
    intro A L R S
    let B := q (X.col 0) * (X.s * X.s)
    let C := q (X.col 1) * (X.r * X.r)
    have hA : 0 < A := add_pos (mul_pos (hq _) (mul_pos X.hr X.hr)) (mul_pos (hq _) (mul_pos X.hs X.hs))
    have hB : 0 < B := mul_pos (hq _) (mul_pos X.hs X.hs)
    have hC : 0 ≤ C := mul_nonneg (hq _).le (mul_nonneg X.hr.le X.hr.le)
    have hQSum : q (X.col 0) + q (X.col 1) = 1 := by
      simpa only [Fin.sum_univ_two] using ((Equiv.sum_comp X.col q).trans hqSum)
    have hABC : A + B + C = 1 := by
      dsimp only [A, B, C]
      linear_combination (q (X.col 0) + q (X.col 1)) * X.hrs + hQSum
    have hKns (z : ℂ) : X.K ≠ z • 1 := by
      intro hz
      have h := X.hConj
      have hV := mul_eq_one_comm.mp X.hV
      have hε : X.ε * X.ε = 1 := by rcases X.hε with he | he <;> simp [he]
      rw [hz] at h
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, X.hW, hV] at h
      have h' := congrArg (fun A : CMatrix M M => X.ε • A) h
      simp only [smul_smul, hε, one_smul] at h'
      exact hGns _ h'.symm
    obtain ⟨_, _, hLn, hL1⟩ := affine_unitary_beta_phases G X.W hG hGs hGns X.hW X.x X.y X.hy X.hW'
    obtain ⟨_, _, hRn, hR1⟩ := affine_unitary_beta_phases X.K X.Q X.hKh X.hKs hKns X.hQ X.a X.b X.hb X.hQ'
    have hL := unit_phase_re_lt_one L hLn hL1
    have hR := unit_phase_re_lt_one R hRn hR1
    refine ⟨hA, hL, hR, ?_⟩
    intro hPhase
    exact mixed_beta_phase_spectrum_of_population H G X.K X.V hConn d γ hγ hG' hG hGs X.hKh X.hKs
      X.hV X.x X.y X.a X.b X.hy X.hb X.W X.Q X.hW X.hQ X.hW' X.hQ' X.ε X.hε X.hConj X.hDiagK
      X.hT i j k hij hjk hki hGij hGjk hGki A B C hA hB hC hABC
      (RelativePhaseBetaBlocks.population ctx H G hH hDiag hNe hKern q hMarg g hg X) L R rfl rfl hPhase
  let L := (F.x + F.y) * star (F.x - F.y)
  let R := (F.a + F.b) * star (F.a - F.b)
  have hI : L.im ≠ 0 ∨ R.im ≠ 0 := by
    have hn (z : ℂ) : F.K ≠ z • 1 := by
      intro hz
      have h := F.hConj
      have hV := mul_eq_one_comm.mp F.hV
      have hε : F.ε * F.ε = 1 := by rcases F.hε with he | he <;> simp [he]
      rw [hz] at h
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, F.hW, hV] at h
      have h' := congrArg (fun A : CMatrix M M => F.ε • A) h
      simp only [smul_smul, hε, one_smul] at h'
      exact hGns _ h'.symm
    rcases hPhase with hX | hA
    · exact Or.inl (relative_phase_im_ne_zero F.x F.y hX F.hy
        (affine_unitary_beta_phases G F.W hG hGs hGns F.hW F.x F.y F.hy F.hW').1)
    · exact Or.inr (relative_phase_im_ne_zero F.a F.b hA F.hb
        (affine_unitary_beta_phases F.K F.Q F.hKh F.hKs hn F.hQ F.a F.b F.hb F.hQ').1)
  obtain ⟨hA, hL, hR, hForw⟩ := hSpec g hg F
  obtain ⟨hHalf, σ, hσ, _, hAbsent, hEq⟩ := hForw hI
  obtain ⟨F', hx', hy', ha', hb', hK'⟩ := F.adjoint hG hGs
  have hg' : localLiftB gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  let L' := (F'.x + F'.y) * star (F'.x - F'.y)
  let R' := (F'.a + F'.b) * star (F'.a - F'.b)
  have hR' : R' = L := by
    dsimp only [R', L]
    rw [ha', hb']
    rw [← neg_add, show -F.x - (-F.y) = -(F.x - F.y) by ring, star_neg, neg_mul_neg]
  have hL' : L' = if F.ε = 1 then R else star R := by
    rcases F.hε with he | he
    · dsimp only [L', R]
      rw [hx', hy', he, one_mul, if_pos rfl, ← neg_add, show -F.a - (-F.b) = -(F.a - F.b) by ring,
        star_neg, neg_mul_neg]
    · have hn : (-1 : ℂ) ≠ 1 := by norm_num
      simp only [L', R, hx', hy', he, neg_one_mul, neg_neg, if_neg hn, star_mul', star_star]
      have h1 : -F.a + F.b = -(F.a - F.b) := by ring
      have h2 : -F.a - F.b = -(F.a + F.b) := by ring
      rw [h1, h2, star_neg, neg_mul_neg, mul_comm]
  have hI' : L'.im ≠ 0 ∨ R'.im ≠ 0 := by
    rw [hL', hR']
    rcases F.hε with he | he
    · simpa only [he, if_pos rfl, or_comm] using hI
    · rw [he, if_neg (by norm_num : (-1 : ℂ) ≠ 1)]
      rw [Complex.star_def, Complex.conj_im, neg_ne_zero, or_comm]
      exact hI
  obtain ⟨hA', _, _, hBack⟩ := hSpec gᴴ hg' F'
  obtain ⟨hHalf', σ', hσ', ⟨u, hu, heu⟩, _, hEq'⟩ := hBack hI'
  let S := (1 / 2 : ℂ) • (G * F.K + F.K * G)
  let S' := (1 / 2 : ℂ) • (G * F'.K + F'.K * G)
  have hε2 : F.ε * F.ε = 1 := by rcases F.hε with he | he <;> simp [he]
  have hVv (A : CMatrix M M) : F.Vᴴ * (F.V * A) = A := by
    rw [← Matrix.mul_assoc, F.hV, one_mul]
  have hWv (A : CMatrix M M) : F.Wᴴ * (F.W * A) = A := by
    rw [← Matrix.mul_assoc, F.hW, one_mul]
  have hWv' (A : CMatrix M M) : F.W * (F.Wᴴ * A) = A := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp F.hW, one_mul]
  have hVConj : F.Vᴴ * G * F.V = F.ε • (F.Wᴴ * F.K * F.W) := by
    have hh := congrArg (fun A : CMatrix M M => F.ε • (F.Vᴴ * A * F.V)) F.hConj
    change F.ε • (F.Vᴴ * (F.V * (F.Wᴴ * F.K * F.W) * F.Vᴴ) * F.V) =
      F.ε • (F.Vᴴ * (F.ε • G) * F.V) at hh
    simpa only [Matrix.mul_assoc, hVv, F.hV, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hε2, one_smul] using hh.symm
  have hGW : Commute G F.W := by
    rw [F.hW']
    exact ((Commute.one_right G).smul_right _).add_right ((Commute.refl G).smul_right _)
  have hTrans : F.W * (F.Vᴴ * S' * F.V) * F.Wᴴ = F.ε • S := by
    have hP : F.Vᴴ * (G * F'.K + F'.K * G) * F.V =
        (F.Vᴴ * G * F.V) * G + G * (F.Vᴴ * G * F.V) := by
      have hV1 : F.Vᴴ * F.V = 1 := F.hV
      simp only [hK', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hVv, hV1, mul_one]
    have hWG : F.W * (G * F.Wᴴ) = G := by
      rw [← Matrix.mul_assoc, ← hGW.eq, Matrix.mul_assoc, mul_eq_one_comm.mp F.hW, mul_one]
    have h1 : F.W * ((F.Wᴴ * F.K * F.W) * G) * F.Wᴴ = F.K * G := by
      simp only [Matrix.mul_assoc, hWv', hWG]
    have h2 : F.W * (G * (F.Wᴴ * F.K * F.W)) * F.Wᴴ = G * F.K := by
      rw [← Matrix.mul_assoc F.W G, ← hGW.eq]
      simp only [Matrix.mul_assoc, hWv', mul_eq_one_comm.mp F.hW, mul_one]
    rw [show S' = (1 / 2 : ℂ) • (G * F'.K + F'.K * G) from rfl,
      Matrix.mul_smul, Matrix.smul_mul, hP, hVConj]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, h1, h2, S]
    module
  let v := (F.W * F.Vᴴ).mulVec u
  have hv : v ≠ 0 := by
    intro hv
    have hh := congrArg (F.V * F.Wᴴ).mulVec hv
    simp only [v, Matrix.mulVec_mulVec, Matrix.mulVec_zero, Matrix.mul_assoc, hWv,
      mul_eq_one_comm.mp F.hV, Matrix.one_mulVec] at hh
    exact hu hh
  have hvS : S.mulVec v = (F.ε * (σ' : ℂ)) • v := by
    have hh := congrArg (fun A : CMatrix M M => A.mulVec v) hTrans
    change (F.W * (F.Vᴴ * S' * F.V) * F.Wᴴ).mulVec v = (F.ε • S).mulVec v at hh
    have huv : (F.V * F.Wᴴ).mulVec v = u := by
      simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, hWv,
        mul_eq_one_comm.mp F.hV, Matrix.one_mulVec]
    have hh' : (σ' : ℂ) • v = F.ε • S.mulVec v := by
      rw [Matrix.smul_mulVec] at hh
      have heq : F.W * (F.Vᴴ * S' * F.V) * F.Wᴴ =
          (F.W * F.Vᴴ) * (S' * (F.V * F.Wᴴ)) := by simp only [Matrix.mul_assoc]
      rw [heq, ← Matrix.mulVec_mulVec v (F.W * F.Vᴴ), ← Matrix.mulVec_mulVec v S',
        huv, heu, Matrix.mulVec_smul] at hh
      exact hh
    have h := congrArg (fun x : M → ℂ => F.ε • x) hh'
    simpa only [smul_smul, hε2, one_smul] using h.symm
  change ∀ u : M → ℂ, S.mulVec u = (-(σ : ℂ)) • u → u = 0 at hAbsent
  have hSigns : (σ : ℂ) = F.ε * (σ' : ℂ) := by
    rcases F.hε with he | he <;> rcases hσ' with hr' | hr' <;> rcases hσ with hr | hr <;>
      norm_num [he, hr', hr] at hvS ⊢
    all_goals exact (hv (hAbsent v (by simpa only [hr, Complex.ofReal_one, Complex.ofReal_neg, neg_neg, one_smul, neg_one_smul] using hvS))).elim
  have hEq'' : σ * R.im * (1 - L.re) =
      -(1 - 2 * (q (F'.col 0) * (F'.r * F'.r) + q (F'.col 1) * (F'.s * F'.s))) *
        L.im * (1 - R.re) := by
    change σ' * L'.im * (1 - R'.re) =
      -(1 - 2 * (q (F'.col 0) * (F'.r * F'.r) + q (F'.col 1) * (F'.s * F'.s))) *
        R'.im * (1 - L'.re) at hEq'
    rw [hL', hR'] at hEq'
    rcases F.hε with he | he
    · have hs : σ = σ' := by simpa only [he, one_mul, Complex.ofReal_inj] using hSigns
      rw [hs]
      simpa only [he, if_pos rfl, ite_true] using hEq'
    · have hs : σ = -σ' := by simpa only [he, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_inj] using hSigns
      rw [hs]
      rw [he, if_neg (by norm_num : (-1 : ℂ) ≠ 1), Complex.star_def, Complex.conj_re, Complex.conj_im] at hEq'
      linear_combination hEq'
  exact mixed_beta_opposite_phase_cross_false _ _ hA hA' hHalf L R hL hR hI σ
    (by rcases hσ with rfl | rfl <;> norm_num) hEq hEq''

open HeadlineShadowGQuantumB2Ge3Complete
open private beta_normalized_blocks from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

private theorem shifted_phase_blocks_of_mixed_transport
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (i j k : M) (hij : H i j ≠ 0) (hjk : H j k ≠ 0) (hki : H k i ≠ 0)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGs : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hAct : ¬ IsPassiveColSlice g 0) (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hRow : ∀ t, InStrictB2L H (gBlk g t 0 * (gBlk g t 1)ᴴ))
    (hMix : HasMixedBetaTransport (Matrix.diagonal d + γ • H) g F) :
    ∃ P : RelativePhaseBetaBlocks (Matrix.diagonal d + γ • H) g,
      P.col = Equiv.refl _ ∧ (P.x = 0 → F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0) := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨hDiagW, f, hD, a, b, hab, hN⟩ := hMix
  let row : Equiv.Perm Qubit := Equiv.swap 0 f
  have hrow0 : row 0 = f := by simp [row]
  have hrow1 : row 1 = 1 - f := by fin_cases f <;> decide
  let e : Equiv.Perm (Qubit × M) := Equiv.prodCongr row (Equiv.refl M)
  let g' := g.submatrix e (Equiv.refl (Qubit × M))
  have hgl : g'ᴴ * g' = 1 := by
    rw [show g' = g.submatrix e (Equiv.refl (Qubit × M)) from rfl, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e _, hg, Matrix.submatrix_one_equiv]
  have hBlk (r s : Qubit) : gBlk g' r s = gBlk g (row r) s := rfl
  let t := ‖F.u0p 0‖ ^ 2
  have hProd : 0 < t * (1 - t) := (beta_adj_grams_unitary_scaled G hG hGs g hg
    (mul_eq_one_comm.mp hg) F hIP hBeta).1
  have ht : 0 < t := by
    have hp : 0 ≤ t := sq_nonneg _
    by_contra! hn
    have he : t = 0 := le_antisymm hn hp
    simp [he] at hProd
  have ht' : 0 < 1 - t := pos_of_mul_pos_right hProd ht.le
  let p := if f = 0 then t else 1 - t
  have hp : 0 < p := by dsimp [p]; split_ifs <;> assumption
  have hp' : 0 < 1 - p := by dsimp [p]; split_ifs <;> linarith
  let r := Real.sqrt p
  let s := Real.sqrt (1 - p)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hs : 0 < s := Real.sqrt_pos.mpr hp'
  have hrr : r * r = p := Real.mul_self_sqrt hp.le
  have hss : s * s = 1 - p := Real.mul_self_sqrt hp'.le
  have hNorm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hA : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (t : ℂ) • 1 := by
    rw [(activeSliceFormGen_col_grams G hG hGs g F 0 0).1, hNorm, hNorm,
      ← hBeta, ← smul_add, invSectorP_sum]
  have hC : (gBlk g 1 0)ᴴ * gBlk g 1 0 = ((1 - t : ℝ) : ℂ) • 1 := by
    have h := gBlk_col_gram_sum g hg 0 0
    simp only [Fin.sum_univ_two, hA] at h
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
    exact h
  have hA' : (gBlk g' 0 0)ᴴ * gBlk g' 0 0 = ((r : ℂ) * r) • 1 := by
    rw [hBlk, hrow0, show (r : ℂ) * r = (p : ℂ) by exact_mod_cast hrr]
    fin_cases f
    · exact hA
    · exact hC
  obtain ⟨V, U, Q, hV, hU, hQ, ha, hb, hc, hd⟩ :=
    beta_normalized_blocks g' hgl r s hr.ne' hs.ne' (by linarith) hA'
  change gBlk g (row 0) 0 = _ at ha
  change gBlk g (row 0) 1 = _ at hb
  change gBlk g (row 1) 0 = _ at hc
  change gBlk g (row 1) 1 = _ at hd
  have hVr := mul_eq_one_comm.mp hV
  have hUr := mul_eq_one_comm.mp hU
  have hQr := mul_eq_one_comm.mp hQ
  let z : ℂ := (r : ℂ) * (s : ℂ)
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')
  have hCol0 : (gBlk g (row 0) 0)ᴴ * gBlk g (row 1) 0 = z • U := by
    rw [ha, hc]
    simp only [z, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_comm (r : ℂ) (s : ℂ)]
  have hCol1 : (gBlk g (row 0) 1)ᴴ * gBlk g (row 1) 1 = (-z) • (Q * U * Qᴴ) := by
    rw [hb, hd]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, z, neg_mul]
  have hRow0 : gBlk g (row 0) 0 * (gBlk g (row 0) 1)ᴴ = z • (V * Q * Vᴴ) := by
    rw [ha, hb]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, z, mul_comm (r : ℂ) (s : ℂ)]
  have hRow1 : gBlk g (row 1) 0 * (gBlk g (row 1) 1)ᴴ = (-z) • ((V * U) * Q * (V * U)ᴴ) := by
    rw [hc, hd]
    simp only [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, z, neg_mul]
  let ap := star (F.u0p (row 0)) * F.u0p (row 1)
  let am := star (F.u0m (row 0)) * F.u0m (row 1)
  let x₀ := (ap + am) / (2 * z)
  let y₀ := (ap - am) / (2 * z)
  have hUa : U = x₀ • 1 + y₀ • G := by
    have he : z • U = ap • invSectorP G 0 + am • invSectorP G 1 :=
      hCol0.symm.trans (activeSliceFormGen_col_grams G hG hGs g F (row 1) (row 0)).1
    have hf := congrArg (fun X : CMatrix M M => z⁻¹ • X) he
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hz, one_smul, invSectorP] at hf
    rw [hf, smul_add, smul_sub]
    dsimp only [x₀, y₀]
    module
  have hy : y₀ ≠ 0 := by
    intro h0
    have hd (i j : M) (hij : i ≠ j) :
        ((gBlk g (row 0) 0)ᴴ * gBlk g (row 1) 0) i j = 0 := by
      rw [hCol0, hUa, h0, zero_smul, add_zero, smul_smul, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_zero]
    have h (i j : M) (hij : i ≠ j) :
        ((gBlk g 0 0)ᴴ * gBlk g 1 0) i j = 0 := by
      rw [hrow0, hrow1] at hd
      fin_cases f
      · exact hd i j hij
      · have hh := congrArg star (hd j i hij.symm)
        simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, star_zero] using hh
    apply hAct
    intro r s i j hij
    fin_cases r <;> fin_cases s
    · change ((gBlk g 0 0)ᴴ * gBlk g 0 0) i j = 0
      rw [hA, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    · exact h i j hij
    · simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using congrArg star (h j i hij.symm)
    · change ((gBlk g 1 0)ᴴ * gBlk g 1 0) i j = 0
      rw [hC, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  let P := V * U
  have hP : Pᴴ * P = 1 := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, hU]
  have hPr : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  let X := P * Q * Pᴴ
  have hXunit : Xᴴ * X = 1 := by
    have hr (Z : CMatrix M M) : Pᴴ * (P * Z) = Z := by rw [← Matrix.mul_assoc, hP, one_mul]
    have hq (Z : CMatrix M M) : Qᴴ * (Q * Z) = Z := by rw [← Matrix.mul_assoc, hQ, one_mul]
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hr, hq, hPr]
  obtain ⟨δ, α, htX⟩ : InStrictB2L H X := by
    have h := hRow (row 1)
    rw [hRow1] at h
    exact (by simpa only [X, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hz), one_smul]
      using inStrictB2L_smul (-z)⁻¹ h)
  obtain ⟨xa, xb, hxb, hx⟩ : ∃ xa xb : ℂ, xb ≠ 0 ∧ X = xa • 1 + xb • G := by
    rcases nonbipartite_shifted_unitary_in_L_dichotomy H hH hDiag hConn i j k hij hjk hki d γ hγ
        hG hGs X hXunit δ α htX with ⟨_, hDX⟩ | ⟨hα, xa, he, _, _⟩
    · have he := hRow1
      rw [hrow1] at he
      rw [he, show (V * U) * Q * (V * U)ᴴ = X from rfl, hDX,
        Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab, smul_zero] at hN
      exact (hN rfl).elim
    · exact ⟨xa, α / γ, div_ne_zero hα hγ, by rw [add_comm]; exact he⟩
  let K := Pᴴ * G * P
  have hGh : Gᴴ = G := hG.eq
  have hK : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGh, Matrix.mul_assoc]
  have hKs : K * K = 1 := by
    have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGs, one_mul]
    simp only [K, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hPr, one_mul, hGG, hP]
  have hQa : Q = xa • 1 + xb • K := by
    have he := congrArg (fun X : CMatrix M M => Pᴴ * X * P) hx
    simpa only [X, K, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP, one_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one] using he
  have hVK : V * (U * K * Uᴴ) * Vᴴ = G := by
    have hOU (X : CMatrix M M) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hUr, one_mul]
    have hOV (X : CMatrix M M) : V * (Vᴴ * X) = X := by rw [← Matrix.mul_assoc, hVr, one_mul]
    simp only [K, P, Matrix.conjTranspose_mul, Matrix.mul_assoc, hOU, hOV, hUr, hVr, mul_one]
  have hDiagK : ∃ t, V * K * Vᴴ = Matrix.diagonal t := by
    refine ⟨fun i => (V * K * Vᴴ) i i, ?_⟩
    ext i j
    by_cases he : i = j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ he]
      have h := hD i j he
      have hh : V * Q * Vᴴ = xa • 1 + xb • (V * K * Vᴴ) := by
        simp only [hQa, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          mul_one, hVr]
      rw [← hrow0, hRow0, hh, Matrix.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero, zero_add,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz)).resolve_left hxb
  have hT (i j : M) (hij : i ≠ j) : (Q * G * Qᴴ) i j = 0 := by
    have hG' (k : Qubit) : (F.Wᴴ * invSectorP G k * F.W) i j = 0 := by
      have hW : (F.Wᴴ * G * F.W) i j = 0 := hDiagW i j hij
      fin_cases k <;>
        simp [invSectorP, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          F.hW_l, Matrix.one_apply_ne hij, hW]
    have hg' : ((gBlk g (row 0) 1)ᴴ * gBlk g (row 1) 1) i j = 0 := by
      rw [(activeSliceFormGen_col_grams G hG hGs g F (row 1) (row 0)).2]
      simp only [Matrix.add_apply, Matrix.smul_apply, hG', smul_zero, add_zero]
    have hh : Q * U * Qᴴ = x₀ • 1 + y₀ • (Q * G * Qᴴ) := by
      simp only [hUa, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, hQr]
    rw [hCol1, hh, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero, zero_add, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hg'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hg').resolve_left (neg_ne_zero.mpr hz))).resolve_left hy
  refine ⟨{
    row := row, col := Equiv.refl _, V := V, W := Uᴴ, Q := Q, K := K, r := r, s := s,
    hr := hr, hs := hs, hrs := by linarith,
    hV := hV, hW := by rw [Matrix.conjTranspose_conjTranspose, hUr],
    hQ := hQ, hKh := hK, hKs := hKs, x := star x₀, y := star y₀, a := xa, b := xb,
    hy := star_ne_zero.mpr hy, hb := hxb, hW' := by
      rw [hUa, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hG.eq],
    hQ' := hQa, ε := 1, hε := Or.inl rfl,
    hConj := by simpa only [Matrix.conjTranspose_conjTranspose, one_smul] using hVK,
    hDiagK := hDiagK, hT := hT, h00 := ha, h01 := hb,
    h10 := by simpa only [Matrix.conjTranspose_conjTranspose] using hc,
    h11 := by simpa only [Matrix.conjTranspose_conjTranspose] using hd}, rfl, ?_⟩
  intro h0
  change star x₀ = 0 at h0
  have he : ap + am = 0 := (div_eq_zero_iff.mp (star_eq_zero.mp h0)).resolve_right
    (mul_ne_zero (by norm_num) hz)
  have hSum : star (F.u0p 0) * F.u0p 1 + star (F.u0m 0) * F.u0m 1 = 0 := by
    dsimp only [ap,am] at he
    rw [hrow0,hrow1] at he
    fin_cases f
    · exact he
    · change star (F.u0p 1) * F.u0p 0 + star (F.u0m 1) * F.u0m 0 = 0 at he
      have he' := congrArg star he
      simpa only [star_add, star_mul', star_star, star_zero, mul_comm] using he'
  have hCross : (t : ℂ) * (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0) = 0 := by
    have hp' : star (F.u0p 0) * F.u0p 0 = (t : ℂ) := hNorm _
    have hm' : star (F.u0m 0) * F.u0m 0 = (t : ℂ) := (hNorm _).trans (by exact_mod_cast hBeta.symm)
    linear_combination (F.u0p 0 * F.u0m 0) * hSum - (F.u0p 1 * F.u0m 0) * hp' -
      (F.u0p 0 * F.u0m 1) * hm'
  exact (mul_eq_zero.mp hCross).resolve_left (Complex.ofReal_ne_zero.mpr ht.ne')


/-- Shifted beta pairs with both relative column phases nonantipodal
are incompatible with the exact shadow kernel. -/
theorem ctx_shifted_nonantipodal_beta_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hActA : ¬ IsPassiveColSlice g 0) (hActB : ¬ IsPassiveColSlice h 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (Q : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIPF : ‖vecIP F.u0p F.u0m‖ < 1)
    (hIPQ : ‖vecIP Q.u0p Q.u0m‖ < 1)
    (hBetaF : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hBetaQ : ‖Q.u0p 0‖ ^ 2 = ‖Q.u0m 0‖ ^ 2)
    (hAntiF : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0)
    (hAntiQ : Q.u0p 0 * Q.u0m 1 + Q.u0p 1 * Q.u0m 0 ≠ 0) :
    False := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨_, hMixed⟩ := ctx_shifted_beta_pair_forces_mixed_transport_of_nonantipodal ctx H hH hDiag hConn
    a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hKern w hw hω B0 B1 hIndep hω_r2
    p0 p1 hp0 hp1 hpSum hMargA g h hg hh hActA hActB F Q hIPF hIPQ hBetaF hBetaQ hAntiF hAntiQ
  obtain ⟨_, hIndepB, hωB, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A0 := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A1 := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  have hNe : H ≠ 0 := fun he => hab (by rw [he]; rfl)
  have hRows (t : Qubit) : InStrictB2L H (gBlk h t 0 * (gBlk h t 1)ᴴ) := by
    have he := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hωB h hh 1 0
    fin_cases t
    · exact he.1
    · exact he.2
  obtain ⟨Z, _, hPhase⟩ := shifted_phase_blocks_of_mixed_transport H hH hDiag hConn a b c hab hbc hca d γ hγ
    hG hGsq h (localLiftB_unitary_left h (ctx.hG_unit _ hh).1) Q hActB hIPQ hBetaQ hRows hMixed
  let q (t : Qubit) := if t = 0 then w (0, 0) + w (1, 0) else w (0, 1) + w (1, 1)
  have hq (i : Qubit) : 0 < q i := by
    fin_cases i
    · exact hq0
    · exact hq1
  have hqT : ∑ i, q i = 1 := by simpa only [Fin.sum_univ_two] using hqSum
  have hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c =
      if b = c then (q b : ℂ) else 0 := by
    intro b c
    by_cases he : b = c
    · subst c
      rw [hMargB, if_pos rfl, if_pos rfl]
      by_cases hb : b = 0 <;> simp [q,hb]
    · rw [hMargB, if_neg he, if_neg he]
  have hEdge (i j : Qubit × B) (he : H i j ≠ 0) : i ≠ j ∧ G i j ≠ 0 := by
    have hij : i ≠ j := fun heq => he (heq ▸ hDiag j)
    exact ⟨hij, by simpa only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
      zero_add, Matrix.smul_apply, smul_eq_mul] using mul_ne_zero hγ he⟩
  obtain ⟨hab', hGab⟩ := hEdge a b hab
  obtain ⟨hbc', hGbc⟩ := hEdge b c hbc
  obtain ⟨hca', hGca⟩ := hEdge c a hca
  exact ctx_relative_phase_mixed_beta_false ctx H G hH hDiag hConn d γ hγ rfl hG.eq hGsq
    a b c hab' hbc' hca' hGab hGbc hGca hKern q hq hqT hMarg h hh Z
    (Or.inl (fun he => hAntiQ (hPhase he)))

private theorem RelativePhaseBetaBlocks.toInvolutions
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {G : CMatrix M M} (hG : Gᴴ = G) (hGs : G * G = 1)
    {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : RelativePhaseBetaBlocks G g) (hcol : F.col = Equiv.refl _)
    (hx : F.x = 0) (ha : F.a = 0) :
    Nonempty (MixedBetaInvolutionBlocks G g) := by
  have hW : F.W = F.y • G := by rw [F.hW', hx, zero_smul, zero_add]
  have hQ : F.Q = F.b • F.K := by rw [F.hQ', ha, zero_smul, zero_add]
  have hy : star F.y * F.y = 1 := by
    have h := F.hW
    rw [hW] at h
    simp only [Matrix.conjTranspose_smul, hG, Matrix.smul_mul, Matrix.mul_smul,
      hGs, smul_smul] at h
    let i : M := Classical.arbitrary M
    simpa [mul_comm] using congrFun (congrFun h i) i
  have hb : star F.b * F.b = 1 := by
    have h := F.hQ
    rw [hQ] at h
    simp only [Matrix.conjTranspose_smul, F.hKh, Matrix.smul_mul, Matrix.mul_smul,
      F.hKs, smul_smul] at h
    let i : M := Classical.arbitrary M
    simpa [mul_comm] using congrFun (congrFun h i) i
  have hwA : F.Wᴴ = star F.y • G := by rw [hW, Matrix.conjTranspose_smul, hG]
  have hqA : F.Qᴴ = star F.b • F.K := by rw [hQ, Matrix.conjTranspose_smul, F.hKh]
  have hVv (X : CMatrix M M) : F.Vᴴ * (F.V * X) = X := by rw [← Matrix.mul_assoc, F.hV, one_mul]
  have hConj : F.Vᴴ * G * F.V = F.ε • (G * F.K * G) := by
    have hε : F.ε * F.ε = 1 := by rcases F.hε with h | h <;> norm_num [h]
    have he := congrArg (fun X : CMatrix M M => F.ε • (F.Vᴴ * X * F.V)) F.hConj
    change F.ε • (F.Vᴴ * (F.V * (F.Wᴴ * F.K * F.W) * F.Vᴴ) * F.V) =
      F.ε • (F.Vᴴ * (F.ε • G) * F.V) at he
    simp only [Matrix.mul_assoc, hVv, F.hV, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hε, one_smul] at he
    have hK : F.Wᴴ * F.K * F.W = G * F.K * G := by
      rw [hwA, hW, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hy, one_smul]
    simpa only [← Matrix.mul_assoc, hK] using he.symm
  have hT (i j : M) (hne : i ≠ j) : (F.K * G * F.K) i j = 0 := by
    have h := F.hT i j hne
    rwa [hqA, hQ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm F.b (star F.b), hb, one_smul] at h
  have hStarR : star (F.r : ℂ) = (F.r : ℂ) := by simp
  have hStarS : star (F.s : ℂ) = (F.s : ℂ) := by simp
  refine ⟨{
    row := F.row, V := F.V, K := F.K, r := F.r, s := F.s, ε := F.ε,
    hr := F.hr.ne', hs := F.hs.ne', hε := by rcases F.hε with h | h <;> norm_num [h],
    hV := F.hV, hK := F.hKh, hKsq := F.hKs, hDdiag := F.hDiagK,
    hTdiag := ⟨fun i => (F.K * G * F.K) i i, by
      ext i j
      by_cases he : i = j
      · subst j; simp
      · rw [Matrix.diagonal_apply_ne _ he]; exact hT i j he⟩, hConj := hConj,
    c00 := F.r, c10 := (F.s : ℂ) * star F.y, c01 := (F.s : ℂ) * star F.b,
    c11 := -((F.r : ℂ) * star F.y * star F.b),
    hn00 := by rw [hStarR], hn10 := ?_, hn01 := ?_, hn11 := ?_, hCross := ?_,
    h00 := by simpa only [hcol, Equiv.refl_apply] using F.h00,
    h10 := ?_, h01 := ?_, h11 := ?_}⟩
  · simp only [star_mul', hStarS, star_star]
    linear_combination ((F.s : ℂ) * F.s) * hy
  · simp only [star_mul', hStarS, star_star]
    linear_combination ((F.s : ℂ) * F.s) * hb
  · simp only [star_neg, star_mul', hStarR, star_star, neg_mul_neg]
    linear_combination ((F.r : ℂ) * F.r * (star F.y * F.y)) * hb + ((F.r : ℂ) * F.r) * hy
  · simp only [star_mul', hStarS, hStarR, star_star]
    linear_combination -((F.r : ℂ) * F.s * star F.y) * hb
  · have h := F.h10
    rwa [hcol, Equiv.refl_apply, hwA, Matrix.mul_smul, smul_smul] at h
  · have h := F.h01
    rwa [hcol, Equiv.refl_apply, hqA, Matrix.mul_smul, smul_smul] at h
  · have h := F.h11
    simp only [hcol, Equiv.refl_apply, hwA, hqA, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
    convert h using 2
    ring

private theorem ctx_shifted_mixed_transport_has_involution_blocks_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ) (hq : ∀ i, 0 < q i) (hqSum : ∑ i, q i = 1)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (hAct : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hRow : ∀ t, InStrictB2L H (gBlk g t 0 * (gBlk g t 1)ᴴ))
    (hMix : HasMixedBetaTransport (Matrix.diagonal d + γ • H) g F) :
    Nonempty (MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) g) := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨Z, hcol, _⟩ := shifted_phase_blocks_of_mixed_transport H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq g (localLiftB_unitary_left g (ctx.hG_unit _ hg).1) F hAct hIP hBeta hRow hMix
  have hEdge (i j : Qubit × B) (he : H i j ≠ 0) : i ≠ j ∧ G i j ≠ 0 := by
    have hij : i ≠ j := fun heq => he (heq ▸ hDiag j)
    exact ⟨hij, by simpa only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
      zero_add, Matrix.smul_apply, smul_eq_mul] using mul_ne_zero hγ he⟩
  obtain ⟨hab', hGab⟩ := hEdge a b hab
  obtain ⟨hbc', hGbc⟩ := hEdge b c hbc
  obtain ⟨hca', hGca⟩ := hEdge c a hca
  have hZero : Z.x = 0 ∧ Z.a = 0 := by
    by_contra hn
    push_neg at hn
    exact ctx_relative_phase_mixed_beta_false ctx H G hH hDiag hConn d γ hγ rfl hG.eq hGsq
      a b c hab' hbc' hca' hGab hGbc hGca hKern q hq hqSum hMarg g hg Z
      (Classical.em _ |>.elim (fun h => Or.inr (hn h)) Or.inl)
  exact Z.toInvolutions hG.eq hGsq hcol hZero.1 hZero.2


/-- Two mixed-transport beta gates on the same shifted triangle axis
are impossible for a diagonal Type-I preparation. -/
theorem ctx_shifted_mixed_transport_beta_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hActA : ¬ IsPassiveColSlice g 0) (hActB : ¬ IsPassiveColSlice h 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (Q : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIPF : ‖vecIP F.u0p F.u0m‖ < 1)
    (hIPQ : ‖vecIP Q.u0p Q.u0m‖ < 1)
    (hBetaF : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hBetaQ : ‖Q.u0p 0‖ ^ 2 = ‖Q.u0m 0‖ ^ 2)
    (hMixA : HasMixedBetaTransport (Matrix.diagonal d + γ • H) g F)
    (hMixB : HasMixedBetaTransport (Matrix.diagonal d + γ • H) h Q) :
    False := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨hDet, hIndepB, hωB, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A0 := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A1 := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  have hNe : H ≠ 0 := fun he => hab (by rw [he]; rfl)
  have hRows (t : Qubit) : InStrictB2L H (gBlk h t 0 * (gBlk h t 1)ᴴ) := by
    have he := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hωB h hh 1 0
    fin_cases t
    · exact he.1
    · exact he.2
  have hRowsA (t : Qubit) : InStrictB2L H (gBlk g t 0 * (gBlk g t 1)ᴴ) := by
    have he := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    fin_cases t
    · exact he.1
    · exact he.2
  let q (t : Qubit) := if t = 0 then w (0, 0) + w (1, 0) else w (0, 1) + w (1, 1)
  have hq (i : Qubit) : 0 < q i := by
    fin_cases i
    · exact hq0
    · exact hq1
  have hqT : ∑ i, q i = 1 := by simpa only [Fin.sum_univ_two] using hqSum
  have hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c =
      if b = c then (q b : ℂ) else 0 := by
    intro b c
    by_cases he : b = c
    · subst c
      rw [hMargB, if_pos rfl, if_pos rfl]
      by_cases hb : b = 0 <;> simp [q,hb]
    · rw [hMargB, if_neg he, if_neg he]
  let p (t : Qubit) := if t = 0 then p0 else p1
  have hp (i : Qubit) : 0 < p i := by
    fin_cases i
    · exact hp0
    · exact hp1
  have hpT : ∑ i, p i = 1 := by simpa only [Fin.sum_univ_two] using hpSum
  have hMargS : ∀ a c : Qubit, matterMarginalB ctx.swap.ω.matrix a c =
      if a = c then (p a : ℂ) else 0 := by
    intro a c
    change matterMarginalA ctx.ω.matrix a c = _
    by_cases he : a = c
    · subst c
      rw [hMargA, if_pos rfl, if_pos rfl]
      by_cases ha : a = 0 <;> simp [p, ha]
    · rw [hMargA, if_neg he, if_neg he]
  have hgS : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  obtain ⟨Z⟩ := ctx_shifted_mixed_transport_has_involution_blocks_B ctx H hH hDiag hConn a b c
    hab hbc hca d γ hγ hG hGsq hKern q hq hqT hMarg h hh hActB Q hIPQ hBetaQ hRows hMixB
  obtain ⟨Y⟩ := ctx_shifted_mixed_transport_has_involution_blocks_B ctx.swap H hH hDiag hConn a b c
    hab hbc hca d γ hγ hG hGsq (swap_strict_kernel ctx H hKern) p hp hpT hMargS g hgS
    hActA F hIPF hBetaF hRowsA hMixA
  have hac : a ≠ c := fun he => hca (he ▸ hDiag c)
  have hbc' : b ≠ c := fun he => hbc (he ▸ hDiag c)
  have hcb := (graphAdj_symm H hH ⟨hbc', hbc⟩).2
  exact ctx_mixed_beta_involution_pair_false ctx H hH hDiag hConn a b c hac hab hcb
    d γ hγ hG.eq hGsq hKern w hω hw hDet g h hg hh Y Z

open private mixed_beta_readouts mixed_beta_cross_trace_relation shadow_commutant_affine from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

private theorem ctx_shifted_signed_beta_against_involution_blocks_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (i j k : Qubit × B) (hik : i ≠ k) (hij : H i j ≠ 0) (hkj : H k j ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H)ᴴ = Matrix.diagonal d + γ • H)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hw : ∀ p, 0 ≤ w p) (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hAct : ¬ IsPassiveColSlice g 0)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (σ : ℝ) (hSig : F.Wᴴ * (Matrix.diagonal d + γ • H) * F.W =
      (σ : ℂ) • (Matrix.diagonal d + γ • H))
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h) :
    False := by
  let M := Qubit × B
  let G := Matrix.diagonal d + γ • H
  let K := Q.K
  let T := K * G * K
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  have hNe : H ≠ 0 := fun e => hij (by rw [e]; rfl)
  have hij' : i ≠ j := fun e => hij (e ▸ hDiag j)
  have hGij : G i j ≠ 0 := by
    simpa only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij', zero_add, Matrix.smul_apply,
      smul_eq_mul] using mul_ne_zero hγ hij
  obtain ⟨t, ht⟩ := Q.hTdiag
  change T = Matrix.diagonal t at ht
  have hTne : G ≠ T := by
    intro he
    exact hGij (by rw [he, ht, Matrix.diagonal_apply_ne _ hij'])

  let ap := star (F.u0p 0) * F.u0p 1
  let am := star (F.u0m 0) * F.u0m 1
  let α := (ap + am) / 2
  let η := (ap - am) / 2
  have hCols (ap am : ℂ) :
      ap • invSectorP G 0 + am • invSectorP G 1 =
        ((ap + am) / 2) • (1 : CMatrix M M) + ((ap - am) / 2) • G := by
    simp only [invSectorP, smul_add, smul_sub, smul_smul]
    module
  have h0 : (gBlk g 0 0)ᴴ * gBlk g 1 0 = α • 1 + η • G :=
    (activeSliceFormGen_col_grams G (show G.IsHermitian from hG) hGsq g F 1 0).1.trans (hCols ap am)
  have h1 : (gBlk g 0 1)ᴴ * gBlk g 1 1 = (-α) • 1 - (η * (σ : ℂ)) • G := by
    have h := (activeSliceFormGen_col_grams G (show G.IsHermitian from hG) hGsq g F 1 0).2
    simp [orthQubitVec] at h
    have he : (gBlk g 0 1)ᴴ * gBlk g 1 1 =
        F.Wᴴ * ((-ap) • invSectorP G 0 + (-am) • invSectorP G 1) * F.W := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ap, am,
        mul_comm (star (F.u0p 0)), mul_comm (star (F.u0m 0))]
      simpa only [neg_smul] using h
    have hSig' : F.Wᴴ * G * F.W = (σ : ℂ) • G := hSig
    simp only [he, hCols, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_one, F.hW_l, hSig', smul_smul, α, η]
    module
  have hη : η ≠ 0 := by
    intro hz
    have hNorm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (‖F.u0p 0‖ ^ 2 : ℝ) • (1 : CMatrix M M) := by
      rw [(activeSliceFormGen_col_grams G (show G.IsHermitian from hG) hGsq g F 0 0).1, hNorm, hNorm, ← hBeta, ← smul_add, invSectorP_sum]
      rfl
    have h11 := gBlk_col_gram_sum g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) 0 0
    simp only [Fin.sum_univ_two, ite_true, h00] at h11
    have hD (i j : M) (hne : i ≠ j) : ((gBlk g 1 0)ᴴ * gBlk g 1 0) i j = 0 := by
      rw [eq_sub_of_add_eq' h11, Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, sub_self]
    have hC (i j : M) (hne : i ≠ j) : ((gBlk g 0 0)ᴴ * gBlk g 1 0) i j = 0 := by
      rw [h0, hz, zero_smul, add_zero, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
    apply hAct
    intro r s i j hne
    fin_cases r <;> fin_cases s
    · change ((gBlk g 0 0)ᴴ * gBlk g 0 0) i j = 0
      rw [h00, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
    · exact hC i j hne
    · simpa only [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using congrArg star (hC j i hne.symm)
    · exact hD i j hne
  let x (b : Qubit) := (w (0, b) : ℂ) - (σ : ℂ) * (w (1, b) : ℂ)
  let y (b : Qubit) := -(α / η) * ((w (0, b) : ℂ) - (w (1, b) : ℂ))
  have hSource (b : Qubit) :
      (w (0, b) : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 1 0) +
        (w (1, b) : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 1 1) =
        η • (x b • G - y b • (1 : CMatrix M M)) := by
    rw [h0, h1]
    have he : η * (α / η) = α := by field_simp
    simp only [x, y, smul_add, smul_sub, smul_smul, mul_neg, ← mul_assoc, he]
    module
  have hKD : Commute K (Q.Vᴴ * (1 : CMatrix M M) * Q.V) := by
    rw [mul_one, Q.hV]
    exact Commute.one_right _
  obtain ⟨hP, _, _⟩ := mixed_beta_readouts ctx H G hDiag hNe hKern w hω hG hGsq g h hg hh
    Q 1 0 1 x y η hη hSource hKD
  have hGL : InStrictB2L H G := ⟨d, γ, rfl⟩
  have hTL : InStrictB2L H T := ⟨t, 0, by rw [zero_smul, add_zero, ht]⟩
  let P := (Q.ε * x 0) • (G * K) - (Q.ε * x 1) • (T * K)
  have hPL : InStrictB2L H P := by
    have he := inStrictB2L_add (inStrictB2L_add
      (inStrictB2L_smul (y 0) hGL) (inStrictB2L_smul (-y 1) hTL)) hP
    convert he using 1
    simp only [P, mul_one, Q.hV, one_mul, neg_smul]
    abel
  have hRel := mixed_beta_cross_trace_relation H G K (1 : CMatrix M M)
    d γ hγ rfl Q.hKsq (Commute.one_right _) t ht (x 0) (x 1) 0 0 Q.ε (by
      simpa only [zero_smul, sub_zero, add_zero] using hPL)
  have hGherm : Gᴴ = G := hG
  have hKherm : Kᴴ = K := Q.hK
  have hTh : Tᴴ = T := by simp only [T, Matrix.conjTranspose_mul, hGherm, hKherm, Matrix.mul_assoc]
  have hε : Q.ε ≠ 0 := by
    have he := Q.hε
    intro h
    simp [h] at he
  have hTrace : Matrix.trace ((G - T) * (G - T)) ≠ 0 := by
    intro h
    have he : (G - T)ᴴ = G - T := by rw [Matrix.conjTranspose_sub, hGherm, hTh]
    exact hTne (sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (he.symm ▸ h)))
  have hx : x 1 = -(x 0) := by
    change Q.ε * (x 0 + x 1) * Matrix.trace ((G - T) * (G - T)) +
      (0 + 0) * Matrix.trace ((G - T) * (G - T) * (K * 1)) = 0 at hRel
    simp only [add_zero, zero_mul] at hRel
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp ((mul_eq_zero.mp hRel).resolve_right hTrace)).resolve_left hε)
  have hxne : x 0 ≠ 0 := by
    intro h
    have h' : x 1 = 0 := by rw [hx, h, neg_zero]
    have h0 := sub_eq_zero.mp h
    have h1 := sub_eq_zero.mp h'
    have e0 : (w (0, 0) : ℂ) = (σ : ℂ) * (w (1, 0) : ℂ) := h0
    have e1 : (w (0, 1) : ℂ) = (σ : ℂ) * (w (1, 1) : ℂ) := h1
    apply hDet
    have hd : (w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ) = 0 := by
      rw [e0, e1]
      ring
    exact_mod_cast hd
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, show K * K = 1 from Q.hKsq, mul_one]
  have hSL : InStrictB2L H S := by
    have he : P = (2 * Q.ε * x 0) • S := by
      rw [show P = (Q.ε * x 0) • (G * K) - (Q.ε * x 1) • (T * K) from rfl,
        hx, hTK]
      dsimp only [S]
      module
    rw [he] at hPL
    have hn : 2 * Q.ε * x 0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hε) hxne
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using inStrictB2L_smul (2 * Q.ε * x 0)⁻¹ hPL
  have hSG : Commute S G := by
    show S * G = G * S
    have hGG : G * G = 1 := hGsq
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc K G G, hGG, mul_one, add_comm, Matrix.mul_assoc G K G]
    rw [← Matrix.mul_assoc G G K, hGG, one_mul, add_comm K]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc G K K, ← Matrix.mul_assoc K K G, show K * K = 1 from Q.hKsq,
      one_mul, mul_one, add_comm, Matrix.mul_assoc K G K]
  obtain ⟨u, v, huv⟩ := shadow_commutant_affine H hConn d γ hγ S hSL hSG

  have hv : v = 0 := by
    have hsk := hSK.eq
    change S * K = K * S at hsk
    have hForm : S = u • 1 + v • G := huv
    simp only [hForm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one] at hsk
    have hE := add_left_cancel hsk
    by_contra hn
    have hz : v • (G * K - K * G) = 0 := by rw [smul_sub, hE, sub_self]
    have he := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hn)
    have he' := congrArg (fun X : CMatrix M M => X * K) he
    have hKK : K * K = 1 := Q.hKsq
    have hG' : G = T := by simpa only [Matrix.mul_assoc G K K, hKK, mul_one, T] using he'
    exact hTne hG'
  have hu : S = u • (1 : CMatrix M M) := by rw [huv, hv, zero_smul, add_zero]
  let q (b : Qubit) := w (0, b) + w (1, b)
  have hq0 : 0 < q 0 := by
    by_contra! hn
    have e0 : w (0, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
    have e1 : w (1, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
    exact hDet (by rw [e0, e1]; simp)
  have hq1 : 0 ≤ q 1 := add_nonneg (hw (0, 1)) (hw (1, 1))
  have hMarg (b c : Qubit) : matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0 := by
    by_cases he : b = c <;> simp [hω, matterMarginalB, Fin.sum_univ_two, he, q]
  exact scalar_beta_product_population_path_false ctx H G hH hDiag i j k hik hij hkj d γ hγ rfl
    hG hGsq hKern q hq0 hq1 hMarg h hh Q u hu


/-- No two active beta gates on the same shifted triangle axis can occupy
opposite sites of a diagonal Type-I strict shadow context. -/
theorem ctx_shifted_beta_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hActA : ¬ IsPassiveColSlice g 0) (hActB : ¬ IsPassiveColSlice h 0)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (Q : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIPF : ‖vecIP F.u0p F.u0m‖ < 1)
    (hIPQ : ‖vecIP Q.u0p Q.u0m‖ < 1)
    (hBetaF : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hBetaQ : ‖Q.u0p 0‖ ^ 2 = ‖Q.u0m 0‖ ^ 2)
    : False := by
  let G := Matrix.diagonal d + γ • H
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  have hCard := triangle_card_ge_three H hDiag a b c hab hbc hca
  obtain ⟨hDet, hIndepB, hωB, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A0 := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A1 := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  let q (t : Qubit) := if t = 0 then w (0, 0) + w (1, 0) else w (0, 1) + w (1, 1)
  let p (t : Qubit) := if t = 0 then p0 else p1
  have hGA := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
  have hGB := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hωB h hh 1 0).2
  have hCA := shifted_beta_transport_cases H hDiag hConn a b c hab hbc hca d γ hγ hG hGsq g
    (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) F hIPF hBetaF hGA
    (ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_A ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern B0 B1 hIndep hω_r2 g hg hActA F hIPF hBetaF)
    (fun hAnti h0 h1 => ctx_connected_beta_both_row_diagonal_antipodal_false_A ctx
      hCard H hDiag hConn a b hab d γ hγ hG hGsq hH hKern g hg F hIPF hBetaF hAnti h0 h1
      p0 p1 hp0 hp1 hpSum hMargA)
  have hCB := shifted_beta_transport_cases H hDiag hConn a b c hab hbc hca d γ hγ hG hGsq h
    (localLiftB_unitary_left h (ctx.hG_unit _ hh).1) Q hIPQ hBetaQ hGB
    (ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_B ctx H hH hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq hKern A0 A1 hIndepB hωB h hh hActB Q hIPQ hBetaQ)
    (fun hAnti h0 h1 => ctx_connected_beta_both_row_diagonal_antipodal_false_B ctx
      hCard H hDiag hConn a b hab d γ hγ hG hGsq hH hKern h hh Q hIPQ hBetaQ hAnti h0 h1
      (q 0) (q 1) hq0 hq1 hqSum hMargB)
  have hSigned {u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
      (F : ActiveSliceFormGen G u)
      (hs : F.Wᴴ * G * F.W = G ∨ F.Wᴴ * G * F.W = -G) :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G * F.W = (σ : ℂ) • G := by
    rcases hs with hs | hs
    · exact ⟨1, Or.inl rfl, by simpa only [Complex.ofReal_one, one_smul] using hs⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hs⟩
  have hCasesA : (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G * F.W = (σ : ℂ) • G) ∨
      HasMixedBetaTransport G g F := by
    rcases hCA with he | he | hm
    · exact Or.inl (hSigned F (Or.inl he))
    · exact Or.inl (hSigned F (Or.inr he))
    · exact Or.inr hm
  have hCasesB : (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Q.Wᴴ * G * Q.W = (σ : ℂ) • G) ∨
      HasMixedBetaTransport G h Q := by
    rcases hCB with he | he | hm
    · exact Or.inl (hSigned Q (Or.inl he))
    · exact Or.inl (hSigned Q (Or.inr he))
    · exact Or.inr hm
  have ha' : a ≠ c := fun he => hca (he ▸ hDiag c)
  have hbc' : b ≠ c := fun he => hbc (he ▸ hDiag c)
  have hcb := (graphAdj_symm H hH ⟨hbc', hbc⟩).2
  have hgS : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  have hhS : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rwa [localLiftA_swap]
  have hNormB : HasMixedBetaTransport G h Q → Nonempty (MixedBetaInvolutionBlocks G h) := by
    intro hMix
    have hq (i : Qubit) : 0 < q i := by fin_cases i <;> assumption
    have hqT : ∑ i, q i = 1 := by simpa only [Fin.sum_univ_two] using hqSum
    have hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c =
        if b = c then (q b : ℂ) else 0 := by
      intro b c
      by_cases he : b = c
      · subst c
        rw [hMargB, if_pos rfl, if_pos rfl]
        by_cases hb : b = 0 <;> simp [q,hb]
      · rw [hMargB, if_neg he, if_neg he]
    have hRows (t : Qubit) : InStrictB2L H (gBlk h t 0 * (gBlk h t 1)ᴴ) := by
      have he := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hωB h hh 1 0
      fin_cases t
      · exact he.1
      · exact he.2
    exact ctx_shifted_mixed_transport_has_involution_blocks_B ctx H hH hDiag hConn a b c
      hab hbc hca d γ hγ hG hGsq hKern q hq hqT hMarg h hh hActB Q hIPQ hBetaQ hRows hMix
  have hNormA : HasMixedBetaTransport G g F → Nonempty (MixedBetaInvolutionBlocks G g) := by
    intro hMix
    have hp (i : Qubit) : 0 < p i := by fin_cases i <;> assumption
    have hpT : ∑ i, p i = 1 := by simpa only [Fin.sum_univ_two] using hpSum
    have hMarg : ∀ a c : Qubit, matterMarginalB ctx.swap.ω.matrix a c =
        if a = c then (p a : ℂ) else 0 := by
      intro a c
      change matterMarginalA ctx.ω.matrix a c = _
      by_cases he : a = c
      · subst c
        rw [hMargA, if_pos rfl, if_pos rfl]
        by_cases ha : a = 0 <;> simp [p,ha]
      · rw [hMargA, if_neg he, if_neg he]
    have hRows (t : Qubit) : InStrictB2L H (gBlk g t 0 * (gBlk g t 1)ᴴ) := by
      have he := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
      fin_cases t
      · exact he.1
      · exact he.2
    exact ctx_shifted_mixed_transport_has_involution_blocks_B ctx.swap H hH hDiag hConn a b c
      hab hbc hca d γ hγ hG hGsq (swap_strict_kernel ctx H hKern) p hp hpT hMarg g hgS
      hActA F hIPF hBetaF hRows hMix
  rcases hCasesA with ⟨σ, hσ, hSign⟩ | hMixA <;> rcases hCasesB with ⟨τ, hτ, hSignB⟩ | hMixB
  · have hF : F.Wᴴ * G * F.W = G ∨ F.Wᴴ * G * F.W = -G := by
      rcases hσ with rfl | rfl
      · exact Or.inl (by simpa only [Complex.ofReal_one, one_smul] using hSign)
      · exact Or.inr (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hSign)
    exact ctx_shifted_betaA_false_of_signed_partner ctx H hH hDiag hConn a b c hab hbc hca
      d γ hγ hG hGsq hTrPp hTrPm hShift hKern w hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum
      hMargA g h hg hh F Q hIPF hIPQ hBetaF τ hτ hSignB
      (hF.imp id Or.inl)
  · obtain ⟨Z⟩ := hNormB hMixB
    exact ctx_shifted_signed_beta_against_involution_blocks_false ctx H hH hDiag hConn a b c
      ha' hab hcb d γ hγ hG.eq hGsq hKern w hω hw hDet g h hg hh F hActA hBetaF σ hSign Z
  · obtain ⟨Y⟩ := hNormA hMixA
    let w' : Path → ℝ := fun p => w (p.2,p.1)
    have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      change ctx.ω.matrix (b,a) (d,c) = _
      rw [hω]
      simp [w', Matrix.diagonal_apply, and_comm]
    have hDet' : w' (0,0) * w' (1,1) - w' (0,1) * w' (1,0) ≠ 0 := by
      simpa only [w', mul_comm (w (1,0)) (w (0,1))] using hDet
    exact ctx_shifted_signed_beta_against_involution_blocks_false ctx.swap H hH hDiag hConn a b c
      ha' hab hcb d γ hγ hG.eq hGsq (swap_strict_kernel ctx H hKern) w' hω' (fun p => hw _) hDet'
      h g hhS hgS Q hActB hBetaQ τ hSignB Y
  · obtain ⟨Y⟩ := hNormA hMixA
    obtain ⟨Z⟩ := hNormB hMixB
    exact ctx_mixed_beta_involution_pair_false ctx H hH hDiag hConn a b c ha' hab hcb
      d γ hγ hG.eq hGsq hKern w hω hw hDet g h hg hh Y Z

private theorem shifted_alpha_A_of_no_beta
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hActive : ¬ IsPassiveColSlice g 0)
    (hNoBeta : ∀ F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g,
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g := by
  let G := Matrix.diagonal d + γ • H
  have hNe : H ≠ 0 := fun he => hab (by rw [he]; rfl)
  have hl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hr := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hSquare : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hg
  have hGram0 (r s : Qubit) := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern
    B0 B1 hIndep hω_r2 g hg s r).1
  have hGram1 (r s : Qubit) := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern
    B0 B1 hIndep hω_r2 g hg s r).2
  have hAdj00 := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern
    B0 B1 hIndep hω_r2 g hg 0 0).1
  obtain ⟨hRow0, hRow1⟩ := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern
    B0 B1 hIndep hω_r2 g hg 1 0
  have hSq00 := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern
    B0 B1 hIndep hω_r2 (g * g) hSquare 0 0).1
  have hPop (k : Qubit × B) :
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
           ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
           ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
    obtain ⟨he, hPop⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern
      p0 p1 hMargA g hg k
    rwa [← he]
  obtain ⟨F, hV, hW0, hW1, hp, hm⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
    hTrPp hTrPm g hl hr hGram0 hGram1 hAdj00 hRow0 hRow1 hSq00 p0 p1 hp0 hp1 hpSum hPop hActive hNoBeta
  refine ⟨hActive, F, activeSliceFormGen_ip_lt_one_of_not_passive G hG hGsq g hActive F,
    hp, hm, hV, ?_⟩
  intro i
  fin_cases i
  · exact hW0
  · exact hW1

/-- Both sites having an active gate suffices for an all-word PPT return
on the shifted triangle Type-I regime. -/
theorem ctx_nonbipartite_shifted_involution_ppt_of_both_active
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActiveA : ∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0)
    (hActiveB : ∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨g, hg, hActA⟩ := hActiveA
  obtain ⟨h, hh, hActB⟩ := hActiveB
  apply ctx_nonbipartite_shifted_involution_ppt_of_one_alpha ctx H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq hTrPp hTrPm hShift hKern w hw hω B0 B1 hIndep hω_r2
    p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
  by_cases hBeta : ∃ F : ActiveSliceFormGen G h, ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2
  · obtain ⟨Q, hBetaQ⟩ := hBeta
    left
    refine ⟨g, hg, shifted_alpha_A_of_no_beta ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
      hTrPp hTrPm hKern B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hg hActA ?_⟩
    intro F hBetaF
    exact ctx_shifted_beta_pair_false ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
      hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g h hg hh hActA hActB F Q
      (activeSliceFormGen_ip_lt_one_of_not_passive G hG hGsq g hActA F)
      (activeSliceFormGen_ip_lt_one_of_not_passive G hG hGsq h hActB Q) hBetaF hBetaQ
  · right
    refine ⟨h, hh, ?_⟩
    obtain ⟨_, hIndepB, hωB, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
      r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
    have hhS : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rwa [localLiftA_swap]
    exact shifted_alpha_A_of_no_beta ctx.swap H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
      hTrPp hTrPm (swap_strict_kernel ctx H hKern) _ _ hIndepB
      (fun a1 b1 a2 b2 => hωB b1 a1 b2 a2) _ _ hq0 hq1 hqSum hMargB
      h hhS hActB (fun F he => hBeta ⟨F, he⟩)

/-- Native GIE exclusion when both sites have active witnesses in the
shifted triangle Type-I regime. -/
theorem ctx_nonbipartite_shifted_involution_not_gie_of_both_active
    (m : ConcreteSemantics.Model)
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d + γ • H) 1)).re)
    (hShift : ∃ i : Qubit × B, d i ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (hActiveA : ∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0)
    (hActiveB : ∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_ppt_of_both_active ctx H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq hTrPp hTrPm hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum
    hMargA word hMem ρM.matrix ρM.positive hActiveA hActiveB

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing
