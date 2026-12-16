import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

open FrozenCarrier Semantics
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Unconditional
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

private theorem swap_strict_kernel
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) :
    ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := by
  intro X
  change InQuantumShadowKernel (swapPathMatrix ctx.ω.matrix) (swapWholeMatrix ctx.T) X ↔ _
  rw [← hKern X]
  have hInner : swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix ctx.T)ᴴ =
      swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
    rfl
  have hPop (k : Qubit × B) :
      Matrix.trace (compressedEffect (swapPathMatrix ctx.ω.matrix) (swapWholeMatrix ctx.T) k * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix ctx.T k * X) := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hInner]
    exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
      (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, k) (q, k))
  simp only [InQuantumShadowKernel, hPop]

private theorem strictB2L_of_real {M : Type*} [DecidableEq M]
    {H X : CMatrix M M} (h : InStrictB2LReal H X) : InStrictB2L H X := by
  obtain ⟨d, z, hz⟩ := h
  exact ⟨fun i => (d i : ℂ), (z : ℂ), hz⟩

private theorem shifted_alpha_B_forces_alpha_A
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
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAlpha : IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h)
    (hActive : ¬ IsPassiveColSlice g 0) :
    IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g := by
  let G := Matrix.diagonal d + γ • H
  rcases hAlpha with ⟨hActOpp, Fopp, hIPopp, hOppP, hOppM, hOppV, hOppW⟩
  have hW : Fopp.Wᴴ * G * Fopp.W = (↑(1 : ℝ) : ℂ) • G := by
    have hComm : Fopp.Wᴴ * G = G * Fopp.Wᴴ := by
      rw [← invSectorP_sub_eq G, Matrix.mul_sub, Matrix.sub_mul, hOppW 0, hOppW 1]
    rw [hComm, Matrix.mul_assoc, Fopp.hW_l, Matrix.mul_one, Complex.ofReal_one, one_smul]
  have hNe : H ≠ 0 := fun he => hab (by rw [he]; rfl)
  have hl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hr := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hSquare : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hg
  obtain ⟨hDet, _, _, _, _, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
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
  have hNoBeta (F : ActiveSliceFormGen G g) : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 := by
    intro hBeta
    have hIP := activeSliceFormGen_ip_lt_one_of_not_passive G hG hGsq g hActive F
    apply nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false
      ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm hKern w hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA
      g h hg hh F hIP hBeta Fopp hIPopp 1 (Or.inl rfl) hW
    rintro ⟨hHalf, _, hAnti⟩
    have hPopL (k : Qubit × B) := strictB2L_of_real (hPop k)
    rcases nonbipartite_shifted_beta_forces_symW_or_diagW H hDiag hConn
      a b c hab hbc hca d γ hγ hG hGsq g F hIP hBeta (hGram1 0 1) with hPlus | hMinus | hDiagW
    · exact beta_antipodal_c_half_symW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
        hTrPp hTrPm hShift g hl hr F hIP hBeta hHalf hAnti hPlus hRow0 p0 p1 hp0 hp1 hpSum hPopL
    · exact beta_antipodal_c_half_negSymW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
        hTrPp hTrPm hShift g hl hr F hIP hBeta hHalf hAnti hMinus hRow0 p0 p1 hp0 hp1 hpSum hPopL
    · have hNoDiag := ctx_nonbipartite_activeB_alpha_betaA_diagW_no_diagonal_row
        ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hKern w hω hDet h g hh hg
        ⟨hActOpp, Fopp, hIPopp, hOppP, hOppM, hOppV, hOppW⟩ hActive F hIP hBeta hDiagW
      have hND0 : ∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0 := by
        by_contra! h
        exact hNoDiag 0 h
      have hND1 : ∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0 := by
        by_contra! h
        exact hNoDiag 1 h
      exact ctx_nonbipartite_shifted_beta_diagW_two_nondiag_false_A ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
        hKern B0 B1 hIndep hω_r2 g hg hActive F hIP hBeta hDiagW hND0 hND1
  obtain ⟨F, hV, hW0, hW1, hp, hm⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
    hTrPp hTrPm g hl hr hGram0 hGram1 hAdj00 hRow0 hRow1 hSq00 p0 p1 hp0 hp1 hpSum hPop hActive hNoBeta
  refine ⟨hActive, F, activeSliceFormGen_ip_lt_one_of_not_passive G hG hGsq g hActive F,
    hp, hm, hV, ?_⟩
  intro i
  fin_cases i
  · exact hW0
  · exact hW1

private theorem shifted_alpha_A_forces_alpha_B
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
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAlpha : IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g)
    (hActive : ¬ IsPassiveColSlice h 0) :
    IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h := by
  obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let w' : Path → ℝ := fun p => w (p.2, p.1)
  have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change ctx.ω.matrix (q, p) (s, r) = _
    rw [hω]
    simp [w', Matrix.diagonal_apply, and_comm]
  let A0 := Matrix.diagonal (fun a : Qubit => (w (a, 0) : ℂ))
  let A1 := Matrix.diagonal (fun a : Qubit => (w (a, 1) : ℂ))
  have hω_r2' (a₁ b₁ a₂ b₂ : Qubit) :
      ctx.swap.ω.matrix (a₁, b₁) (a₂, b₂) =
        if a₁ = a₂ then (if a₁ = 0 then A0 b₁ b₂ else A1 b₁ b₂) else 0 :=
    hω_r2B b₁ a₁ b₂ a₂
  have hMargA' (a₁ a₂ : Qubit) :
      matterMarginalA ctx.swap.ω.matrix a₁ a₂ =
        if a₁ = a₂ then
          (if a₁ = 0 then (↑(w (0, 0) + w (1, 0)) : ℂ) else ↑(w (0, 1) + w (1, 1))) else 0 :=
    hMargB a₁ a₂
  exact shifted_alpha_B_forces_alpha_A ctx.swap H hH hDiag hConn a b c hab hbc hca
    d γ hγ hG hGsq hTrPp hTrPm hShift (swap_strict_kernel ctx H hKern) w' (fun p => hw (p.2, p.1))
    hω' A0 A1 hIndepB hω_r2' _ _ hq0 hq1 hqSum hMargA' h g hh hg hAlpha hActive

/-- A shifted alpha witness on either site suffices for the all-word PPT
return. An active opposite site supplies a second alpha; an all-passive
opposite site supplies a separability closure. -/
theorem ctx_nonbipartite_shifted_involution_ppt_of_one_alpha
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
    (hAlpha :
      (∃ g, localLiftA g ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨hDet, _, _, _, _, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  rcases hAlpha with ⟨g, hg, hAlphaA⟩ | ⟨h, hh, hAlphaB⟩
  · by_cases hPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
    · obtain ⟨_, F, hIP, hp, hm, hV, hW⟩ := hAlphaA
      exact isPSDProductSum_ppt (oneSitePassiveSepClosureB_sep ctx w hw hω word hMem ρM hρM
        (ctx_nonbipartite_activeA_alpha_allPassiveB_sep_closure ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
          hKern w hω hDet g hg F hIP hp hm hV hW hPassB))
    · push_neg at hPassB
      obtain ⟨h, hh, hActive⟩ := hPassB
      exact ctx_nonbipartite_shifted_involution_ppt_of_two_alpha ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
        hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM g h hg hh hAlphaA
        (shifted_alpha_A_forces_alpha_B ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
          hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA g h hg hh hAlphaA hActive)
  · by_cases hPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
    · obtain ⟨_, F, hIP, hp, hm, hV, hW⟩ := hAlphaB
      exact isPSDProductSum_ppt (oneSitePassiveSepClosureA_sep ctx w hw hω word hMem ρM hρM
        (ctx_nonbipartite_activeB_alpha_allPassiveA_sep_closure ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq
          hKern w hω hDet h hh F hIP hp hm hV hW hPassA))
    · push_neg at hPassA
      obtain ⟨g, hg, hActive⟩ := hPassA
      exact ctx_nonbipartite_shifted_involution_ppt_of_two_alpha ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
        hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM g h hg hh
        (shifted_alpha_B_forces_alpha_A ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
          hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g h hg hh hAlphaB hActive) hAlphaB

/-- Native GIE exclusion on the shifted domain with an alpha witness. -/
theorem ctx_nonbipartite_shifted_involution_not_gie_of_one_alpha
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
    (hAlpha :
      (∃ g, localLiftA g ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) h)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_ppt_of_one_alpha ctx H hH hDiag hConn a b c hab hbc hca d γ hγ hG hGsq hTrPp hTrPm
    hShift hKern w hw hω B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM.matrix ρM.positive hAlpha

private def betaControlV (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (6 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 1
    | 0, 2 => -t
    | 0, 3 => t
    | 1, 0 => 1
    | 1, 1 => 5
    | 1, 2 => t
    | 1, 3 => -t
    | 2, 0 => t
    | 2, 1 => -t
    | 2, 2 => 5
    | 2, 3 => 1
    | 3, 0 => -t
    | 3, 1 => t
    | 3, 2 => 1
    | _, _ => 5)

private def betaControlG (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (81 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 80
    | 0, 2 => 4*t
    | 0, 3 => -4*t
    | 1, 0 => 80
    | 1, 1 => 1
    | 1, 2 => -4*t
    | 1, 3 => 4*t
    | 2, 0 => 4*t
    | 2, 1 => -4*t
    | 2, 2 => -1
    | 2, 3 => -80
    | 3, 0 => -4*t
    | 3, 1 => 4*t
    | 3, 2 => -80
    | _, _ => -1)

private def betaControlF (t : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  (54 : ℂ)⁻¹ • Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 49
    | 0, 2 => -7*t
    | 0, 3 => 7*t
    | 1, 0 => 49
    | 1, 1 => 5
    | 1, 2 => 7*t
    | 1, 3 => -7*t
    | 2, 0 => -7*t
    | 2, 1 => 7*t
    | 2, 2 => -5
    | 2, 3 => -49
    | 3, 0 => 7*t
    | 3, 1 => -7*t
    | 3, 2 => -49
    | _, _ => -5)

private def betaControlT : CMatrix (Fin 4) (Fin 4) :=
  Matrix.diagonal fun i => if i.val < 2 then 1 else -1

private def betaEdgeDefect (t : ℂ) (X : CMatrix (Fin 4) (Fin 4)) : ℂ :=
  X 0 2 * betaControlG t 0 1 - X 0 1 * betaControlG t 0 2

set_option maxHeartbeats 2200000 in
private theorem betaControl_defects (t : ℂ) (ht : t ^ 2 = 5) (htStar : star t = t) :
    let F := betaControlF t
    let V := betaControlV t
    let G := betaControlG t
    let T := betaControlT
    betaEdgeDefect t (Fᴴ * (-G) * F) = t * (20 / 81) ∧
    betaEdgeDefect t (V * (-G) * Vᴴ) = t * (20 / 81) ∧
    betaEdgeDefect t (Fᴴ * T * F) = t * (140 / 729) ∧
    betaEdgeDefect t (V * T * Vᴴ) = t * (140 / 729) := by
  intro F V G T
  have hStar : (starRingEnd ℂ) t = t := htStar
  have hFG (j : Fin 4) : (Fᴴ * (-G)) 0 j =
      (match j.val with | 0 => -5 / 6 | 1 => -1 / 6 | 2 => t / 6 | _ => -t / 6) := by
    fin_cases j <;>
      norm_num [F, G, betaControlF, betaControlG, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, hStar, Complex.star_def, map_ofNat, Fin.val_eq_val] <;>
      ring_nf <;> norm_num [ht]
  have hVG (j : Fin 4) : (V * (-G)) 0 j =
      (match j.val with | 0 => -5 / 54 | 1 => -49 / 54 | 2 => 7 * t / 54 | _ => -7 * t / 54) := by
    fin_cases j <;>
      norm_num [V, G, betaControlV, betaControlG, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_four, Fin.val_eq_val] <;> ring_nf <;> norm_num [ht]
  have hFT (j : Fin 4) : (Fᴴ * T) 0 j =
      (match j.val with | 0 => 5 / 54 | 1 => 49 / 54 | 2 => 7 * t / 54 | _ => -7 * t / 54) := by
    fin_cases j <;>
      norm_num [F, T, betaControlF, betaControlT, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, hStar, Complex.star_def, map_ofNat, Fin.val_eq_val] <;> ring
  have hVT (j : Fin 4) : (V * T) 0 j =
      (match j.val with | 0 => 5 / 6 | 1 => 1 / 6 | 2 => t / 6 | _ => -t / 6) := by
    fin_cases j <;> norm_num [V, T, betaControlV, betaControlT, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Fin.val_eq_val] <;> ring
  have ht3 : t ^ 3 = t * 5 := by rw [pow_succ, ht, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [betaEdgeDefect, Matrix.mul_apply, Fin.sum_univ_four, hFG, hVG, hFT, hVT] <;>
    norm_num [F, V, betaControlG, betaControlF, betaControlV, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, hStar, Complex.star_def, map_ofNat, Fin.val_eq_val] <;>
    ring_nf <;> rw [ht3] <;> ring

private theorem betaEdgeDefect_add (t : ℂ) (X Y : CMatrix (Fin 4) (Fin 4)) :
    betaEdgeDefect t (X + Y) = betaEdgeDefect t X + betaEdgeDefect t Y := by
  simp only [betaEdgeDefect, Matrix.add_apply]
  ring

private theorem betaEdgeDefect_smul (t z : ℂ) (X : CMatrix (Fin 4) (Fin 4)) :
    betaEdgeDefect t (z • X) = z * betaEdgeDefect t X := by
  simp only [betaEdgeDefect, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The two-site matter entry at output row `(1,0)` and column `(0,0)`
rejects the frozen mixed-beta control paired with itself. It also rejects
any pair with these two input cross Grams and normalized output blocks. -/
theorem ctx_shifted_mixed_beta_control_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (e : Fin 4 ≃ (Qubit × B))
    (t c scale : ℂ) (ht : t ^ 2 = 5) (htStar : star t = t) (hc : c ≠ 0) (hscale : scale ≠ 0)
    (s r : ℝ) (hs : s ≠ 0) (hr : r ≠ 0)
    (hEdges : ∀ i j : Fin 4, i ≠ j → H (e i) (e j) = scale * betaControlG t i j)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hCross0 : ((gBlk g 0 0)ᴴ * gBlk g 1 0).submatrix e e = c • (-betaControlG t))
    (hCross1 : ((gBlk g 0 1)ᴴ * gBlk g 1 1).submatrix e e = c • betaControlT)
    (hRow00 : (gBlk h 0 0).submatrix e e = (s : ℂ) • betaControlF t)
    (hRow01 : (gBlk h 0 1).submatrix e e = (r : ℂ) • (betaControlV t)ᴴ) :
    False := by
  have hNe : H ≠ 0 := by
    intro he
    have hh := hEdges 0 1 (by decide)
    simp [he, betaControlG, hscale] at hh
  have hTotal : w (0, 0) + w (0, 1) + (w (1, 0) + w (1, 1)) = 1 := by
    have h := ctx.ω.trace_one
    rw [hω] at h
    exact_mod_cast (show (↑(w (0, 0) + w (0, 1) + (w (1, 0) + w (1, 1))) : ℂ) = 1 by
      simpa only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ofReal_add] using h)
  have hTne : t ≠ 0 := by
    intro he
    norm_num [he] at ht
  let R := (gBlk h 0 0)ᴴ *
      ((w (0, 0) : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 1 0) +
        (w (1, 0) : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 1 1)) * gBlk h 0 0 +
    (gBlk h 0 1)ᴴ *
      ((w (0, 1) : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 1 0) +
        (w (1, 1) : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 1 1)) * gBlk h 0 1
  obtain ⟨d, z, hR⟩ : InStrictB2L H R :=
    twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh 1 0 0 0
  have hRd (j : Fin 4) (hj : (0 : Fin 4) ≠ j) :
      R.submatrix e e 0 j = z * (scale * betaControlG t 0 j) := by
    rw [Matrix.submatrix_apply, hR, Matrix.add_apply, Matrix.diagonal_apply_ne _ (e.injective.ne hj),
      zero_add, Matrix.smul_apply, smul_eq_mul, hEdges 0 j hj]
  have hZero : betaEdgeDefect t (R.submatrix e e) = 0 := by
    unfold betaEdgeDefect
    rw [hRd 2 (by decide), hRd 1 (by decide)]
    ring
  have hSubStar (X : CMatrix (Qubit × B) (Qubit × B)) :
      Xᴴ.submatrix e e = (X.submatrix e e)ᴴ := rfl
  have hAdd (X Y : CMatrix (Qubit × B) (Qubit × B)) :
      (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := rfl
  have hSmul (v : ℂ) (X : CMatrix (Qubit × B) (Qubit × B)) :
      (v • X).submatrix e e = v • X.submatrix e e := rfl
  have hMul (X Y : CMatrix (Qubit × B) (Qubit × B)) :
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
    (Matrix.submatrix_mul_equiv X Y e e e).symm
  rw [hMul, hSubStar] at hCross0 hCross1
  have hSub : R.submatrix e e =
      ((s : ℂ) • betaControlF t)ᴴ *
        ((w (0, 0) : ℂ) • (c • (-betaControlG t)) + (w (1, 0) : ℂ) • (c • betaControlT)) *
        ((s : ℂ) • betaControlF t) +
      ((r : ℂ) • (betaControlV t)ᴴ)ᴴ *
        ((w (0, 1) : ℂ) • (c • (-betaControlG t)) + (w (1, 1) : ℂ) • (c • betaControlT)) *
        ((r : ℂ) • (betaControlV t)ᴴ) := by
    unfold R
    simp only [hAdd, hSmul, hMul, hSubStar, hRow00, hRow01, hCross0, hCross1]
  obtain ⟨hF0, hV0, hF1, hV1⟩ := betaControl_defects t ht htStar
  let u : ℝ := s ^ 2 * ((20 / 81 : ℝ) * w (0, 0) + (140 / 729 : ℝ) * w (1, 0)) +
    r ^ 2 * ((20 / 81 : ℝ) * w (0, 1) + (140 / 729 : ℝ) * w (1, 1))
  have hRead : betaEdgeDefect t (R.submatrix e e) = c * t * (u : ℂ) := by
    rw [hSub]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, betaEdgeDefect_add, betaEdgeDefect_smul,
      hF0, hV0, hF1, hV1]
    dsimp only [u]
    push_cast
    ring
  have hu : 0 < u := by
    have hS : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    have hR : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have h00 := hw (0, 0)
    have h01 := hw (0, 1)
    have h10 := hw (1, 0)
    have h11 := hw (1, 1)
    dsimp [u]
    by_cases he : 0 < w (0, 0) + w (1, 0)
    · exact add_pos_of_pos_of_nonneg (mul_pos hS (by linarith))
        (mul_nonneg hR.le (by linarith))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hS.le (by linarith))
        (mul_pos hR (by linarith))
  rw [hRead] at hZero
  exact (mul_ne_zero (mul_ne_zero hc hTne) (Complex.ofReal_ne_zero.mpr hu.ne')) hZero


/-- Two-site separability for a diagonal preparation when the second gate
is passive on every occupied input column. The first gate is arbitrary. -/
theorem twoSite_diag_second_passive_sep
    {M : Type} [Fintype M] [DecidableEq M]
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (g h : CMatrix (Qubit × M) (Qubit × M))
    (hPass : ∀ a b, w (a, b) ≠ 0 → IsPassiveColSlice h b)
    (X : CMatrix M M) (hX : X.PosSemidef) :
    IsPSDProductSum (partialTraceRight ((localLiftB h * localLiftA g) *
      (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ X) * (localLiftB h * localLiftA g)ᴴ)) := by
  let A (a : Qubit) (m : M) : CMatrix Qubit M := fun r i => gBlk g r a m i
  let B (b : Qubit) (m : M) : CMatrix Qubit M := fun r i => gBlk h r b i m
  refine ⟨Qubit × Qubit × M, inferInstance,
    fun p => (w (p.1, p.2.1) : ℂ) • (A p.1 p.2.2 * X * (A p.1 p.2.2)ᴴ),
    fun p => B p.2.1 p.2.2 * (B p.2.1 p.2.2)ᴴ, ?_, ?_, ?_⟩
  · rintro ⟨a, b, m⟩
    simpa only [Complex.real_smul] using (hX.mul_mul_conjTranspose_same (A a m)).smul (hw (a, b))
  · rintro ⟨_, b, m⟩
    exact Matrix.posSemidef_self_mul_conjTranspose (B b m)
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [partialTraceRight_localLiftB_mul_localLiftA_diag_entry]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases he : w (a, b) = 0
  · simp [he]
  let D := (gBlk h b₂ b)ᴴ * gBlk h b₁ b
  have hd : D = Matrix.diagonal (fun m => D m m) := by
    ext i j
    by_cases eq : i = j
    · subst j
      exact (Matrix.diagonal_apply_eq _ i).symm
    · rw [Matrix.diagonal_apply_ne _ eq]
      exact hPass a b he b₂ b₁ i j eq
  have hA (m : M) :
      (gBlk g a₁ a * X * (gBlk g a₂ a)ᴴ) m m = (A a m * X * (A a m)ᴴ) a₁ a₂ := by
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hB (m : M) : D m m = (B b m * (B b m)ᴴ) b₁ b₂ := by
    simp only [D, B, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hCycle :
      Matrix.trace ((gBlk g a₂ a)ᴴ * D * gBlk g a₁ a * X) =
        Matrix.trace (D * (gBlk g a₁ a * X * (gBlk g a₂ a)ᴴ)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hCycle]
  conv_lhs =>
    rw [hd]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hA, hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- A large component and the strict kernel law force PPT for a two-site
word ending at B on a pure computational-basis preparation. -/
theorem ctx_strictB2_r1_pure_twoSite_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (r : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r})
    (a₀ b₀ : Qubit)
    (hω : ctx.ω.matrix = Matrix.diagonal
      (fun p : Path => if p = (a₀, b₀) then (1 : ℂ) else 0))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : X.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight ((localLiftB h * localLiftA g) *
      (ctx.ω.matrix ⊗ₖ X) * (localLiftB h * localLiftA g)ᴴ))).PosSemidef := by
  let ψ : Qubit → ℂ := fun b => if b = b₀ then 1 else 0
  let τ : CMatrix Qubit Qubit := Matrix.diagonal (fun a => if a = a₀ then 1 else 0)
  have hψ : ∑ b : Qubit, star (ψ b) * ψ b = 1 := by simp [ψ]
  have hτ : Matrix.trace τ = 1 := by simp [τ]
  have hωS (b₁ a₁ b₂ a₂ : Qubit) :
      ctx.swap.ω.matrix (b₁, a₁) (b₂, a₂) = ψ b₁ * star (ψ b₂) * τ a₁ a₂ := by
    change ctx.ω.matrix (a₁, b₁) (a₂, b₂) = _
    rw [hω]
    by_cases e₁ : b₁ = b₀ <;> by_cases e₂ : b₂ = b₀ <;>
      by_cases f₁ : a₁ = a₀ <;> by_cases f₂ : a₂ = a₀ <;>
      simp_all [ψ, τ, Matrix.diagonal_apply, Prod.mk.injEq] <;> grind
  have hKernS := swap_strict_kernel ctx H hKern
  have hPass : IsPassiveColSlice h b₀ := by
    intro u v i j hij
    have hp := ctx_pure_slice_connected_ge3_gram_diag ctx.swap H hH hDiag hNe hKernS r hCard
      ψ hψ τ hτ hωS h hh u v i j hij
    simpa [ψ] using hp
  let w : Path → ℝ := fun p => if p = (a₀, b₀) then 1 else 0
  rw [hω, show (fun p : Path => if p = (a₀, b₀) then (1 : ℂ) else 0) = fun p => ↑(w p) by
    funext p
    split_ifs <;> simp_all [w]]
  apply isPSDProductSum_ppt (twoSite_diag_second_passive_sep w (fun p => by
    by_cases hp : p = (a₀, b₀) <;> simp [w, hp]) g h ?_ X hX)
  intro a b hNonzero
  have hEq : (a, b) = (a₀, b₀) := by
    by_contra he
    exact hNonzero (if_neg he)
  have hb : b = b₀ := congrArg Prod.snd hEq
  rwa [hb]


/-- Normalized mixed beta blocks with involutions on both mediator axes.
The diagonal row is labeled first. Neither the axis nor the blocks are
required to be real. -/
structure MixedBetaInvolutionBlocks {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) where
  row : Equiv.Perm Qubit
  V : CMatrix M M
  K : CMatrix M M
  r : ℝ
  s : ℝ
  ε : ℂ
  hr : r ≠ 0
  hs : s ≠ 0
  hε : ε * ε = 1
  hV : Vᴴ * V = 1
  hK : Kᴴ = K
  hKsq : K * K = 1
  hDdiag : ∃ d, V * K * Vᴴ = Matrix.diagonal d
  hTdiag : ∃ t, K * G * K = Matrix.diagonal t
  hConj : Vᴴ * G * V = ε • (G * K * G)
  c00 : ℂ
  c10 : ℂ
  c01 : ℂ
  c11 : ℂ
  hn00 : star c00 * c00 = (r : ℂ) * (r : ℂ)
  hn10 : star c10 * c10 = (s : ℂ) * (s : ℂ)
  hn01 : star c01 * c01 = (s : ℂ) * (s : ℂ)
  hn11 : star c11 * c11 = (r : ℂ) * (r : ℂ)
  hCross : star c01 * c11 = -(star c00 * c10)
  h00 : gBlk g (row 0) 0 = c00 • V
  h10 : gBlk g (row 1) 0 = c10 • (V * G)
  h01 : gBlk g (row 0) 1 = c01 • (V * K)
  h11 : gBlk g (row 1) 1 = c11 • (V * G * K)

/-- The mixed beta block equations follow from scalar block norms, two
diagonal cross Grams, and antipodal cross Grams on the active row and
column. The row permutation labels the diagonal row first. -/
theorem mixed_beta_involution_blocks_of_cross_grams
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (G : CMatrix M M) (hG : Gᴴ = G) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgu : gᴴ * g = 1)
    (row : Equiv.Perm Qubit) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h00 : (gBlk g (row 0) 0)ᴴ * gBlk g (row 0) 0 = ((r : ℂ) * (r : ℂ)) • 1)
    (h10 : (gBlk g (row 1) 0)ᴴ * gBlk g (row 1) 0 = ((s : ℂ) * (s : ℂ)) • 1)
    (h01 : (gBlk g (row 0) 1)ᴴ * gBlk g (row 0) 1 = ((s : ℂ) * (s : ℂ)) • 1)
    (h11 : (gBlk g (row 1) 1)ᴴ * gBlk g (row 1) 1 = ((r : ℂ) * (r : ℂ)) • 1)
    (z u : ℂ) (hz : z ≠ 0) (hu : u ≠ 0)
    (hActCol : (gBlk g (row 0) 0)ᴴ * gBlk g (row 1) 0 = z • G)
    (hActRow : gBlk g (row 1) 0 * (gBlk g (row 1) 1)ᴴ = u • G)
    (hPassCol : ∀ i j, i ≠ j → ((gBlk g (row 0) 1)ᴴ * gBlk g (row 1) 1) i j = 0)
    (hPassRow : ∀ i j, i ≠ j → (gBlk g (row 0) 0 * (gBlk g (row 0) 1)ᴴ) i j = 0) :
    Nonempty (MixedBetaInvolutionBlocks G g) := by
  let A := gBlk g (row 0) 0
  let B := gBlk g (row 0) 1
  let C := gBlk g (row 1) 0
  let E := gBlk g (row 1) 1
  let ρ : ℂ := r
  let α := z / ρ
  let ξ := star (u / α)
  let χ := -(star α * ξ / ρ)
  let V := ρ⁻¹ • A
  let K := G * (Vᴴ * G * V) * G
  have hr' : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hα : α ≠ 0 := div_ne_zero hz hr'
  have hξ : ξ ≠ 0 := star_ne_zero.mpr (div_ne_zero hu hα)
  have hχ : χ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (star_ne_zero.mpr hα) hξ) hr')
  have hρ : star ρ = ρ := by simp [ρ]
  have hA : A = ρ • V := by simp only [V, smul_smul, mul_inv_cancel₀ hr', one_smul]
  have hAV : Aᴴ = ρ • Vᴴ := by
    simpa only [Matrix.conjTranspose_smul, hρ] using congrArg Matrix.conjTranspose hA
  have hVl : Vᴴ * V = 1 := by
    change Aᴴ * A = (ρ * ρ) • 1 at h00
    simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, hρ, h00]
    have h : ρ⁻¹ * (ρ⁻¹ * (ρ * ρ)) = 1 := by field_simp
    rw [h, one_smul]
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hKh : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG, Matrix.mul_assoc]
  have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGsq, one_mul]
  have hVV (X : CMatrix M M) : Vᴴ * (V * X) = X := by rw [← Matrix.mul_assoc, hVl, one_mul]
  have hVV' (X : CMatrix M M) : V * (Vᴴ * X) = X := by rw [← Matrix.mul_assoc, hVr, one_mul]
  have hK2 : K * K = 1 := by
    simp only [K, Matrix.mul_assoc, hGG, hVV, hVV', hGsq]
  have hConj : Vᴴ * G * V = G * K * G := by
    simp only [K, Matrix.mul_assoc, hGG, hGsq, mul_one]
  have hVGK : V * G * K = G * V * G := by
    simp only [K, Matrix.mul_assoc, hGG, hVV']
  have hC : C = α • (V * G) := by
    change Aᴴ * C = z • G at hActCol
    rw [hAV, Matrix.smul_mul] at hActCol
    have he := congrArg (fun X : CMatrix M M => V * (ρ⁻¹ • X)) hActCol
    simpa only [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr', one_smul, hVV',
      α, div_eq_mul_inv, mul_comm] using he
  have hE : E = ξ • (V * G * K) := by
    change C * Eᴴ = u • G at hActRow
    rw [hC, Matrix.smul_mul] at hActRow
    have he := congrArg (fun X : CMatrix M M => (G * Vᴴ) * (α⁻¹ • X)) hActRow
    have hh : Eᴴ = (u / α) • (G * Vᴴ * G) := by
      simpa only [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul,
        Matrix.mul_assoc, hVV, hGG, div_eq_mul_inv, mul_comm] using he
    have he := congrArg Matrix.conjTranspose hh
    rw [hVGK]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hG, Matrix.mul_assoc, ξ] using he
  have hCB : Aᴴ * B + Cᴴ * E = 0 := by
    have he := gBlk_col_gram_sum g hgu 0 1
    simpa only [← Equiv.sum_comp row (fun a => (gBlk g a 0)ᴴ * gBlk g a 1),
      Fin.sum_univ_two, Fin.zero_ne_one, ite_false, A, B, C, E] using he
  have hB : B = χ • (V * K) := by
    have he : Cᴴ * E = (star α * ξ) • K := by
      rw [hC, hE]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hG, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hVV, hGG, mul_comm]
    have hh := hCB
    rw [he, hAV, Matrix.smul_mul] at hh
    have hZ := congrArg (fun X : CMatrix M M => V * (ρ⁻¹ • X)) (eq_neg_of_add_eq_zero_left hh)
    simpa only [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr', one_smul, hVV',
      χ, div_eq_mul_inv, mul_comm, mul_neg, smul_neg, neg_smul] using hZ
  have hNorm (X U : CMatrix M M) (coef sq : ℂ) (hX : X = coef • U)
      (hU : Uᴴ * U = 1) (hSq : Xᴴ * X = sq • 1) :
      star coef * coef = sq := by
    rw [hX, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU] at hSq
    let m := Classical.arbitrary M
    have he := congrFun (congrFun hSq m) m
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he
  have hVu (U : CMatrix M M) (hU : Uᴴ * U = 1) : (V * U)ᴴ * (V * U) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hVV, hU]
  have hGK : (G * K)ᴴ * (G * K) = 1 := by
    simp only [Matrix.conjTranspose_mul, hG, hKh, Matrix.mul_assoc, hGG, hK2]
  have hVGKunit : (V * G * K)ᴴ * (V * G * K) = 1 := by
    rw [Matrix.mul_assoc]
    exact hVu _ hGK
  have hNξ : star ξ * ξ = ρ * ρ := hNorm E _ _ _ hE hVGKunit h11
  have hCross : star χ * ξ = -(star ρ * α) := by
    change star (-(star α * ξ / ρ)) * ξ = -(star ρ * α)
    rw [star_neg, star_div₀, star_mul', star_star, hρ]
    calc
      _ = -(α * (star ξ * ξ) / ρ) := by ring
      _ = _ := by rw [hNξ]; field_simp
  have hDg : ∃ d, V * K * Vᴴ = Matrix.diagonal d := by
    let X := V * K * Vᴴ
    refine ⟨fun i => X i i, ?_⟩
    have hAB : A * Bᴴ = (ρ * star χ) • X := by
      calc
        _ = (ρ • V) * (star χ • (K * Vᴴ)) := by
          apply congrArg₂ (· * ·) hA
          simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKh] using
            congrArg Matrix.conjTranspose hB
        _ = _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [X, Matrix.mul_assoc]
    ext i j
    by_cases he : i = j
    · subst j; simp [X]
    · rw [Matrix.diagonal_apply_ne _ he]
      have hp := hPassRow i j he
      change (A * Bᴴ) i j = 0 at hp
      rw [hAB, Matrix.smul_apply, smul_eq_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hr' (star_ne_zero.mpr hχ))
  have hTg : ∃ t, K * G * K = Matrix.diagonal t := by
    let X := K * G * K
    refine ⟨fun i => X i i, ?_⟩
    have hBE : Bᴴ * E = (star χ * ξ) • X := by
      rw [hB, hE]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKh, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hVV, X, mul_comm]
    ext i j
    by_cases he : i = j
    · subst j; simp [X]
    · rw [Matrix.diagonal_apply_ne _ he]
      have hp := hPassCol i j he
      change (Bᴴ * E) i j = 0 at hp
      rw [hBE, Matrix.smul_apply, smul_eq_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (star_ne_zero.mpr hχ) hξ)
  have hGunit : Gᴴ * G = 1 := by rw [hG, hGsq]
  have hKunit : Kᴴ * K = 1 := by rw [hKh, hK2]
  exact ⟨⟨row, V, K, r, s, 1, hr, hs, one_mul _, hVl, hKh, hK2, hDg, hTg,
    by simpa only [one_smul] using hConj, ρ, α, χ, ξ, by rw [hρ],
    hNorm C _ _ _ hC (hVu _ hGunit) h10, hNorm B _ _ _ hB (hVu _ hKunit) h01,
    hNξ, hCross, hA, hC, hB, hE⟩⟩

private def MixedBetaInvolutionBlocks.crossWeight
    {M : Type} [Fintype M] [DecidableEq M]
    {G : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : MixedBetaInvolutionBlocks G g) : ℂ := star F.c00 * F.c10

private theorem MixedBetaInvolutionBlocks.c00_ne
    {M : Type} [Fintype M] [DecidableEq M]
    {G : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : MixedBetaInvolutionBlocks G g) : F.c00 ≠ 0 := by
  intro h
  have he := F.hn00
  rw [h, mul_zero] at he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr F.hr) (Complex.ofReal_ne_zero.mpr F.hr)) he.symm

private theorem MixedBetaInvolutionBlocks.crossWeight_ne
    {M : Type} [Fintype M] [DecidableEq M]
    {G : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : MixedBetaInvolutionBlocks G g) : F.crossWeight ≠ 0 := by
  have hs : F.c10 ≠ 0 := by
    intro h
    have he := F.hn10
    rw [h, mul_zero] at he
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr F.hs) (Complex.ofReal_ne_zero.mpr F.hs)) he.symm
  exact mul_ne_zero (star_ne_zero.mpr F.c00_ne) hs

/-- Block equations for an active real mixed beta in a real mediator gauge.
The permutation labels its diagonal row first. -/
structure SymmetricMixedBetaBlocks {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) where
  row : Equiv.Perm Qubit
  V : CMatrix M M
  K : CMatrix M M
  r : ℝ
  s : ℝ
  ε : ℂ
  hr : r ≠ 0
  hs : s ≠ 0
  hε : ε * ε = 1
  hV : Vᴴ * V = 1
  hVreal : Vᴴ = Vᵀ
  hK : Kᴴ = K
  hKsym : Kᵀ = K
  hKsq : K * K = 1
  hDdiag : ∃ d, V * K * Vᴴ = Matrix.diagonal d
  hTdiag : ∃ t, K * G * K = Matrix.diagonal t
  hConj : Vᴴ * G * V = ε • (G * K * G)
  h00 : gBlk g (row 0) 0 = (r : ℂ) • V
  h10 : gBlk g (row 1) 0 = (s : ℂ) • (V * G)
  h01 : gBlk g (row 0) 1 = (s : ℂ) • (V * K)
  h11 : gBlk g (row 1) 1 = (-(r : ℂ)) • (V * G * K)

private def SymmetricMixedBetaBlocks.toInvolution
    {M : Type} [Fintype M] [DecidableEq M]
    {G : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (F : SymmetricMixedBetaBlocks G g) : MixedBetaInvolutionBlocks G g :=
  ⟨F.row, F.V, F.K, F.r, F.s, F.ε, F.hr, F.hs, F.hε, F.hV, F.hK, F.hKsq,
    F.hDdiag, F.hTdiag, F.hConj, F.r, F.s, F.s, -(F.r : ℂ),
    by simp, by simp, by simp, by simp, by simp [mul_comm], F.h00, F.h10, F.h01, F.h11⟩

private theorem symmetric_of_inStrictB2L {M : Type} [DecidableEq M]
    {H X : CMatrix M M} (hH : Hᵀ = H) (hX : InStrictB2L H X) :
    Xᵀ = X := by
  obtain ⟨d, z, rfl⟩ := hX
  have hd : (Matrix.diagonal d)ᵀ = Matrix.diagonal d := by
    ext i j
    by_cases e : i = j <;> simp [e, Ne.symm]
  rw [Matrix.transpose_add, hd, Matrix.transpose_smul, hH]

private theorem mixed_beta_cross_commutators {M : Type} [Fintype M] [DecidableEq M]
    (G K D : CMatrix M M) (hG : Gᵀ = G) (hK : Kᵀ = K) (hD : Dᵀ = D)
    (hKsq : K * K = 1) (hKD : Commute K D)
    (a b c d ε : ℂ)
    (hSym : let T := K * G * K
      let P := (ε * a) • (G * K) - (ε * b) • (T * K) - c • (D * G) + d • (D * T)
      Pᵀ = P) :
    let T := K * G * K
    Commute (G - T) ((ε * (a + b)) • K + (c + d) • D) ∧
      Commute (G + T) ((ε * (a - b)) • K + (c - d) • D) := by
  let T := K * G * K
  have hTs : Tᵀ = T := by simp only [T, Matrix.transpose_mul, hG, hK, Matrix.mul_assoc]
  let Z := (ε * a) • (G * K - K * G) - (ε * b) • (T * K - K * T) +
    c • (G * D - D * G) - d • (T * D - D * T)
  have hZ : Z = 0 := by
    have hp := sub_eq_zero.mpr hSym.symm
    change ((ε * a) • (G * K) - (ε * b) • (T * K) - c • (D * G) + d • (D * T)) -
      ((ε * a) • (G * K) - (ε * b) • (T * K) - c • (D * G) + d • (D * T))ᵀ = 0 at hp
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, hG, hK, hD, hTs] at hp
    convert hp using 1
    dsimp only [Z]
    module
  have hKconj (A : CMatrix M M) (s : ℂ) :
      K * (s • A) * K = s • (K * A * K) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hConjZ : K * Z * K =
      (ε * a) • (T * K - K * T) - (ε * b) • (G * K - K * G) +
        c • (T * D - D * T) - d • (G * D - D * G) := by
    have hC (A B : CMatrix M M) :
        K * (A * B) * K = (K * A * K) * (K * B * K) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc K K, hKsq, one_mul]
    have hKTK : K * T * K = G := by
      have hKK (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hKsq, one_mul]
      simp only [T, Matrix.mul_assoc, hKK, hKsq, mul_one]
    have hKDK : K * D * K = D := by rw [hKD.eq, Matrix.mul_assoc, hKsq, mul_one]
    have hKKK : K * K * K = K := by rw [hKsq, one_mul]
    simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      hKconj, hC, hKTK, hKDK, hKKK]
    rfl
  have hComb (sgn : ℂ) :
      Z + sgn • (K * Z * K) = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
  constructor
  · apply sub_eq_zero.mp
    have he := hComb (-1)
    rw [hConjZ] at he
    convert he using 1
    simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    module
  · apply sub_eq_zero.mp
    have he := hComb 1
    rw [hConjZ] at he
    convert he using 1
    simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    module

/-- When a nonzero matrix reverses a sign involution and commutes with a
weighted sum of two commuting sign involutions, the weights have equal
squares and the weighted sum kills the matrix. -/
private theorem balance_of_commuting_two_signs {M : Type} [Fintype M] [DecidableEq M]
    (A K D : CMatrix M M) (hA : A ≠ 0)
    (hKsq : K * K = 1) (hDsq : D * D = 1)
    (hKD : Commute K D) (hKA : K * A = -(A * K))
    (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hL : Commute A (p • K + q • D)) :
    p * p = q * q ∧ (p • K + q • D) * A = 0 := by
  let L := p • K + q • D
  let U := K * D
  let J := p • (1 : CMatrix M M) + q • U
  have hU : U * U = 1 := by
    rw [show U * U = K * (D * K) * D by simp only [U, Matrix.mul_assoc],
      ← hKD.eq]
    calc
      K * (K * D) * D = (K * K) * (D * D) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hKsq, hDsq, one_mul]
  have hLsq : L * L = (p * p + q * q) • (1 : CMatrix M M) + (2 * p * q) • U := by
    simp only [L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hKsq, hDsq, ← hKD.eq, U]
    module
  have hAU : Commute A U := by
    have he := (hL.mul_right hL).eq
    change A * (L * L) = (L * L) * A at he
    rw [hLsq] at he
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at he
    have he' := add_left_cancel he
    apply sub_eq_zero.mp
    have hz : (2 * p * q) • (A * U - U * A) = 0 := by rw [smul_sub, he', sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq)
  have hAJ : Commute A J := by
    show A * J = J * A
    simp only [J, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hAU.eq]
  have hJK : J * K = L := by
    have he : U * K = D := by
      change K * D * K = D
      rw [hKD.eq, Matrix.mul_assoc, hKsq, mul_one]
    simp only [J, L, Matrix.add_mul, Matrix.smul_mul, one_mul, he]
  have hLA : L * A = 0 := by
    have hAL : A * L = L * A := hL.eq
    have hNeg : L * A = -(A * L) := by
      rw [← hJK, Matrix.mul_assoc, hKA, Matrix.mul_neg, ← Matrix.mul_assoc, ← hAJ.eq,
        Matrix.mul_assoc]
    have hz : (2 : ℂ) • (L * A) = 0 := by
      calc
        _ = L * A + A * L := by rw [hAL, two_smul]
        _ = 0 := by rw [hNeg, neg_add_cancel]
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hJA : J * A = 0 := by
    have he := congrArg (fun X : CMatrix M M => X * K) hLA
    change (L * A) * K = 0 * K at he
    rw [← hJK] at he
    rwa [Matrix.mul_assoc J K A, hKA, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.mul_assoc A K K, hKsq, mul_one, zero_mul, neg_eq_zero] at he
  let J' := p • (1 : CMatrix M M) - q • U
  have hJJ : J' * J = (p * p - q * q) • (1 : CMatrix M M) := by
    simp only [J', J, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, one_mul, hU]
    module
  have hh : (p * p - q * q) • A = 0 := by
    simpa only [← Matrix.mul_assoc, hJJ, Matrix.smul_mul, one_mul] using
      (show J' * (J * A) = 0 by rw [hJA, Matrix.mul_zero])
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hA), hLA⟩

private theorem mixed_beta_readouts
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hG : Gᴴ = G) (hGsq : G * G = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : MixedBetaInvolutionBlocks G h)
    (Tg : CMatrix (Qubit × B) (Qubit × B))
    (a₀ a₁ : Qubit) (x y : Qubit → ℂ) (η : ℂ) (hη : η ≠ 0)
    (hSource : ∀ j : Qubit,
      (w (0, j) : ℂ) • ((gBlk g a₀ 0)ᴴ * gBlk g a₁ 0) +
        (w (1, j) : ℂ) • ((gBlk g a₀ 1)ᴴ * gBlk g a₁ 1) =
          η • (x j • G - y j • Tg))
    (hKD : Commute F.K (F.Vᴴ * Tg * F.V)) :
    let K := F.K
    let T := K * G * K
    let D := F.Vᴴ * Tg * F.V
    let r := (F.r : ℂ) * (F.r : ℂ)
    let s := (F.s : ℂ) * (F.s : ℂ)
    InStrictB2L H ((F.ε * x 0) • (G * K) - (F.ε * x 1) • (T * K) -
      y 0 • (D * G) + y 1 • (D * T)) ∧
    InStrictB2L H (r • ((F.ε * x 0) • (G * K * G) - y 0 • D) +
      s • ((F.ε * x 1) • (T * K * T) - y 1 • D)) ∧
    InStrictB2L H (s • ((F.ε * x 0) • K - y 0 • (G * D * G)) +
      r • ((F.ε * x 1) • K - y 1 • (T * D * T))) := by
  dsimp only
  let K := F.K
  let T := K * G * K
  let D := F.Vᴴ * Tg * F.V
  let X (i : Qubit) := x i • G - y i • Tg
  have hB (i : Qubit) :
      F.Vᴴ * X i * F.V = (F.ε * x i) • (G * K * G) - y i • D := by
    dsimp [X, D, K]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, F.hConj,
      smul_smul, mul_comm (x i)]
  have hUnscale (z : ℂ) (hz : z ≠ 0) {X : CMatrix (Qubit × B) (Qubit × B)}
      (hX : InStrictB2L H (z • X)) : InStrictB2L H X := by
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using inStrictB2L_smul z⁻¹ hX
  have hTKT : K * (G * K * G) * K = T * K * T := by
    have hKK (X : CMatrix (Qubit × B) (Qubit × B)) : K * (K * X) = X := by
      rw [← Matrix.mul_assoc, F.hKsq, one_mul]
    simp only [T, Matrix.mul_assoc, hKK]
  have hKDK : K * D * K = D := by rw [hKD.eq, Matrix.mul_assoc, F.hKsq, mul_one]
  have hPull (i : Qubit) :
      K * (F.Vᴴ * X i * F.V) * K = (F.ε * x i) • (T * K * T) - y i • D := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hTKT, hKDK]
  have hFlip (i : Qubit) :
      G * (F.Vᴴ * X i * F.V) * G = (F.ε * x i) • K - y i • (G * D * G) := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc G G, hGsq, one_mul, mul_one]
  have hCrossEq :
      (F.Vᴴ * X 0 * F.V) * G - K * (F.Vᴴ * X 1 * F.V) * G * K =
        (F.ε * x 0) • (G * K) - (F.ε * x 1) • (T * K) - y 0 • (D * G) + y 1 • (D * T) := by
    rw [hB, hB]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hGsq, mul_one]
    have hDG : K * (D * (G * K)) = D * (K * (G * K)) := by
      rw [← Matrix.mul_assoc K D, hKD.eq, Matrix.mul_assoc]
    rw [hDG]
    dsimp only [T]
    simp only [Matrix.mul_assoc]
    module
  have hM (b b' : Qubit) := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern
    w hω g h hg hh a₁ a₀ b b'
  have hCross := hM (F.row 1) (F.row 0)
  rw [hSource 0, hSource 1, F.h00, F.h10, F.h01, F.h11] at hCross
  constructor
  · apply hUnscale (η * F.crossWeight) (mul_ne_zero hη F.crossWeight_ne)
    convert hCross using 1
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, F.hK,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← hCrossEq, smul_sub]
    simp only [Matrix.mul_assoc, MixedBetaInvolutionBlocks.crossWeight]
    have h := F.hCross
    linear_combination (norm := module) (-η * h) • (K * (F.Vᴴ * (X 1 * (F.V * (G * K)))))
  constructor
  · have hRow := hM (F.row 0) (F.row 0)
    rw [hSource 0, hSource 1, F.h00, F.h01] at hRow
    apply hUnscale η hη
    convert hRow using 1
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, F.hK,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← hB, ← hPull, smul_add]
    simp only [smul_smul, Matrix.mul_assoc]
    have h00 := F.hn00
    have h01 := F.hn01
    linear_combination (norm := module)
      ((-η * h00) • (F.Vᴴ * (X 0 * F.V))) +
        ((-η * h01) • (K * (F.Vᴴ * (X 1 * (F.V * K)))))
  · have hRow := hM (F.row 1) (F.row 1)
    rw [hSource 0, hSource 1, F.h10, F.h11] at hRow
    apply hUnscale η hη
    convert hRow using 1
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, F.hK, hG,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← hFlip, smul_add]
    have he : K * (G * (F.Vᴴ * X 1 * F.V) * G) * K =
        (F.ε * x 1) • K - y 1 • (T * D * T) := by
      rw [hFlip, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, F.hKsq, one_mul]
      have htmp : T * D * T = K * (G * D * G) * K := by
        have hKDK (X : CMatrix (Qubit × B) (Qubit × B)) : K * (D * (K * X)) = D * X := by
          rw [← Matrix.mul_assoc K D, hKD.eq, Matrix.mul_assoc, ← Matrix.mul_assoc K K,
            F.hKsq, one_mul]
        simp only [T, Matrix.mul_assoc, hKDK]
      rw [htmp]
    rw [← he]
    simp only [smul_smul, Matrix.mul_assoc]
    have h10 := F.hn10
    have h11 := F.hn11
    linear_combination (norm := module)
      ((-η * h10) • (G * (F.Vᴴ * (X 0 * (F.V * G))))) +
        ((-η * h11) • (K * (G * (F.Vᴴ * (X 1 * (F.V * (G * K)))))))

private theorem mixed_beta_column_grams
    {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : MixedBetaInvolutionBlocks G g) :
    let z := F.crossWeight
    (gBlk g (F.row 0) 0)ᴴ * gBlk g (F.row 1) 0 = z • G ∧
      (gBlk g (F.row 0) 1)ᴴ * gBlk g (F.row 1) 1 = (-z) • (F.K * G * F.K) := by
  dsimp only
  constructor
  · rw [F.h00, F.h10]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc F.Vᴴ F.V, F.hV, one_mul, MixedBetaInvolutionBlocks.crossWeight]
    rw [mul_comm]
  · rw [F.h01, F.h11]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, F.hK,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc F.Vᴴ F.V, F.hV, one_mul]
    rw [mul_comm, F.hCross]
    rfl

private theorem mixed_beta_diagonal_transport
    {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : Gᴴ = G) (hGsq : G * G = 1)
    (g h : CMatrix (Qubit × M) (Qubit × M))
    (F : MixedBetaInvolutionBlocks G g) (Q : MixedBetaInvolutionBlocks G h) :
    let Tg := F.K * G * F.K
    let D := Q.Vᴴ * Tg * Q.V
    Dᴴ = D ∧ D * D = 1 ∧ Commute Q.K D := by
  let Tg := F.K * G * F.K
  let D := Q.Vᴴ * Tg * Q.V
  have hVr : Q.V * Q.Vᴴ = 1 := mul_eq_one_comm.mp Q.hV
  obtain ⟨t, ht⟩ := F.hTdiag
  change Tg = Matrix.diagonal t at ht
  obtain ⟨d, hd⟩ := Q.hDdiag
  have hTgsq : Tg * Tg = 1 := by
    have hKK (A : CMatrix M M) : F.K * (F.K * A) = A := by rw [← Matrix.mul_assoc, F.hKsq, one_mul]
    have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hGsq, one_mul]
    simp only [Tg, Matrix.mul_assoc, hKK, hGG, F.hKsq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      F.hK, hG, Matrix.mul_assoc]
  · have hVV (A : CMatrix M M) : Q.V * (Q.Vᴴ * A) = A := by rw [← Matrix.mul_assoc, hVr, one_mul]
    calc
      D * D = Q.Vᴴ * (Tg * (Q.V * (Q.Vᴴ * (Tg * Q.V)))) := by
        simp only [D, Matrix.mul_assoc]
      _ = 1 := by rw [hVV, ← Matrix.mul_assoc Tg Tg, hTgsq, one_mul, Q.hV]
  · have hC : (Q.V * Q.K * Q.Vᴴ) * Tg = Tg * (Q.V * Q.K * Q.Vᴴ) := by
      rw [hd, ht, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    have he := congrArg (fun A : CMatrix M M => Q.Vᴴ * A * Q.V) hC
    have hVV (A : CMatrix M M) : Q.V * (Q.Vᴴ * A) = A := by rw [← Matrix.mul_assoc, hVr, one_mul]
    have hVV' (A : CMatrix M M) : Q.Vᴴ * (Q.V * A) = A := by rw [← Matrix.mul_assoc, Q.hV, one_mul]
    change Q.K * D = D * Q.K
    simpa only [D, Matrix.mul_assoc, hVV, hVV', Q.hV, mul_one] using he

private theorem symmetric_mixed_beta_marginal_balance
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : Hᵀ = H)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hp : 0 < w (0, 0) + w (0, 1)) (hq : 0 < w (1, 0) + w (1, 1))
    (hG : Gᴴ = G) (hGsym : Gᵀ = G) (hGsq : G * G = 1)
    (hGoff : ∃ i j, i ≠ j ∧ G i j ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : SymmetricMixedBetaBlocks G g) (Q : SymmetricMixedBetaBlocks G h) :
    w (0, 0) + w (0, 1) = w (1, 0) + w (1, 1) ∧
    let T := Q.K * G * Q.K
    let D := Q.Vᴴ * (F.K * G * F.K) * Q.V
    (Q.ε • Q.K + D) * (G - T) = 0 ∧
      Commute (G - T) (Q.ε • Q.K + D) ∧
      Commute (G + T) (((Q.ε * ((w (0, 0) : ℂ) - (w (0, 1) : ℂ))) • Q.K) +
        ((w (1, 0) : ℂ) - (w (1, 1) : ℂ)) • D) := by
  let Tg := F.K * G * F.K
  let Th := Q.K * G * Q.K
  let D := Q.Vᴴ * Tg * Q.V
  let c := (F.r : ℂ) * (F.s : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr F.hr) (Complex.ofReal_ne_zero.mpr F.hs)
  obtain ⟨h0, h1⟩ := mixed_beta_column_grams G g F.toInvolution
  obtain ⟨_, hDsq, hKD⟩ := mixed_beta_diagonal_transport G hG hGsq g h F.toInvolution Q.toInvolution
  have hDsym : Dᵀ = D := by
    obtain ⟨t, ht⟩ := F.hTdiag
    change Tg = Matrix.diagonal t at ht
    have hTsym : Tgᵀ = Tg := by
      rw [ht]
      ext i j
      by_cases he : i = j <;> simp [he, Ne.symm]
    have hVsym : (Q.Vᴴ)ᵀ = Q.V := by rw [Q.hVreal, Matrix.transpose_transpose]
    change (Q.Vᴴ * Tg * Q.V)ᵀ = Q.Vᴴ * Tg * Q.V
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hTsym, hVsym, ← Q.hVreal]
    simp only [Matrix.mul_assoc]
  simp only [MixedBetaInvolutionBlocks.crossWeight, SymmetricMixedBetaBlocks.toInvolution,
    Complex.star_def, Complex.conj_ofReal] at h0 h1
  have hForm (j : Qubit) :
      (w (0, j) : ℂ) • ((gBlk g (F.row 0) 0)ᴴ * gBlk g (F.row 1) 0) +
        (w (1, j) : ℂ) • ((gBlk g (F.row 0) 1)ᴴ * gBlk g (F.row 1) 1) =
          c • ((w (0, j) : ℂ) • G - (w (1, j) : ℂ) • Tg) := by
    rw [h0, h1]
    change (w (0, j) : ℂ) • (c • G) + (w (1, j) : ℂ) • ((-c) • Tg) = _
    module
  obtain ⟨hP, _, _⟩ := mixed_beta_readouts ctx H G hDiag hNe hKern w hω hG hGsq
    g h hg hh Q.toInvolution Tg (F.row 0) (F.row 1) (fun j => w (0, j)) (fun j => w (1, j)) c hc hForm hKD
  have hComm := (mixed_beta_cross_commutators G Q.K D hGsym Q.hKsym hDsym Q.hKsq hKD
    (w (0, 0) : ℂ) (w (0, 1) : ℂ) (w (1, 0) : ℂ) (w (1, 1) : ℂ) Q.ε
    (symmetric_of_inStrictB2L hH hP))
  have hT : G - Th ≠ 0 := by
    rintro hz
    obtain ⟨i, j, hij, hGij⟩ := hGoff
    obtain ⟨f, hf⟩ := Q.hTdiag
    change Th = Matrix.diagonal f at hf
    rw [sub_eq_zero.mp hz, hf, Matrix.diagonal_apply_ne _ hij] at hGij
    exact hGij rfl
  have hKT : Q.K * (G - Th) = -((G - Th) * Q.K) := by
    have h1 : G * Q.K = Q.K * Th := by
      rw [show Th = Q.K * G * Q.K from rfl, ← Matrix.mul_assoc Q.K (Q.K * G),
        ← Matrix.mul_assoc Q.K Q.K, Q.hKsq, one_mul]
    have h2 : Th * Q.K = Q.K * G := by rw [show Th = Q.K * G * Q.K from rfl, Matrix.mul_assoc, Q.hKsq, mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← h1, ← h2, neg_sub]
  let p := w (0, 0) + w (0, 1)
  let q := w (1, 0) + w (1, 1)
  have hε : Q.ε ≠ 0 := by
    intro he
    have h := Q.hε
    simp [he] at h
  obtain ⟨he, hZero⟩ :=
    balance_of_commuting_two_signs (G - Th) Q.K D hT Q.hKsq hDsq hKD hKT
      (Q.ε * (p : ℂ)) (q : ℂ)
      (mul_ne_zero hε (Complex.ofReal_ne_zero.mpr hp.ne')) (Complex.ofReal_ne_zero.mpr hq.ne')
      (by simpa only [p, q, Complex.ofReal_add] using hComm.1)
  have he' : (p : ℂ) * (p : ℂ) = (q : ℂ) * (q : ℂ) := by
    rwa [show Q.ε * (p : ℂ) * (Q.ε * (p : ℂ)) = (Q.ε * Q.ε) * ((p : ℂ) * (p : ℂ)) by ring,
      Q.hε, one_mul] at he
  have heR : p * p = q * q := by exact_mod_cast he'
  have hbal : p = q := by nlinarith

  have hEq : (Q.ε * (p : ℂ)) • Q.K + (q : ℂ) • D = (p : ℂ) • (Q.ε • Q.K + D) := by
    rw [← hbal, smul_add, smul_smul, mul_comm (p : ℂ)]
  have hc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [hEq, Matrix.smul_mul] at hZero
  refine ⟨hbal, (smul_eq_zero.mp hZero).resolve_left hc, ?_, hComm.2⟩
  have h : (G - Th) * ((Q.ε * (p : ℂ)) • Q.K + (q : ℂ) • D) =
      ((Q.ε * (p : ℂ)) • Q.K + (q : ℂ) • D) * (G - Th) := by
    simpa only [p, q, Complex.ofReal_add] using hComm.1.eq
  rw [hEq, Matrix.mul_smul, Matrix.smul_mul] at h
  apply sub_eq_zero.mp
  have hz : (p : ℂ) • ((G - Th) * (Q.ε • Q.K + D) - (Q.ε • Q.K + D) * (G - Th)) = 0 := by
    rw [smul_sub, h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left hc

/-- Either order of a real mixed-beta pair forces balance in the first
site's marginal. Both orders are admitted by the same group law. -/
theorem ctx_symmetric_mixed_beta_pair_forces_balanced_marginals
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : Hᵀ = H)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hp : ∀ i : Qubit, 0 < w (i, 0) + w (i, 1))
    (hq : ∀ j : Qubit, 0 < w (0, j) + w (1, j))
    (hG : Gᴴ = G) (hGsym : Gᵀ = G) (hGsq : G * G = 1)
    (hGoff : ∃ i j, i ≠ j ∧ G i j ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : SymmetricMixedBetaBlocks G g) (Q : SymmetricMixedBetaBlocks G h) :
    w (0, 0) + w (0, 1) = w (1, 0) + w (1, 1) ∧
      w (0, 0) + w (1, 0) = w (0, 1) + w (1, 1) := by
  refine ⟨(symmetric_mixed_beta_marginal_balance ctx H G hH hDiag hNe
    hKern w hω (hp 0) (hp 1) hG hGsym hGsq hGoff g h hg hh F Q).1, ?_⟩
  let w' : Path → ℝ := fun p => w (p.2, p.1)
  have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change ctx.ω.matrix (q, p) (s, r) = _
    rw [hω]
    simp [w', Matrix.diagonal_apply, and_comm]
  exact (symmetric_mixed_beta_marginal_balance ctx.swap H G hH hDiag hNe
    (swap_strict_kernel ctx H hKern) w' hω' (hq 0) (hq 1)
    hG hGsym hGsq hGoff h g hh hg Q F).1

private theorem shadow_commutant_affine
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (Y : CMatrix M M)
    (hY : InStrictB2L H Y) (hC : Commute Y (Matrix.diagonal d + γ • H)) :
    ∃ u v : ℂ, Y = u • 1 + v • (Matrix.diagonal d + γ • H) := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨δ, z, h⟩ := hY
  let s := z / γ
  have hs : s * γ = z := div_mul_cancel₀ _ hγ
  let dv := fun i => δ i - s * d i
  have hEq : Y = Matrix.diagonal dv + s • G := by
    rw [h]
    ext i j
    by_cases he : i = j
    · subst j
      simp only [dv, G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      linear_combination -(H i i) * hs
    · simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ he, zero_add]
      linear_combination -(H i j) * hs
  have hComm : Matrix.diagonal dv * G = G * Matrix.diagonal dv := by
    have he := hC.eq
    change Y * G = G * Y at he
    rw [hEq, Matrix.add_mul (Matrix.diagonal dv) (s • G) G,
      Matrix.mul_add G (Matrix.diagonal dv) (s • G), Matrix.smul_mul, Matrix.mul_smul] at he
    exact add_right_cancel he
  obtain ⟨u, hu⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d γ hγ dv hComm
  refine ⟨u, s, ?_⟩
  have hDiag : Matrix.diagonal dv = u • (1 : CMatrix M M) := by
    ext i j
    by_cases he : i = j <;> simp [he, hu]
  rw [hEq, hDiag]

private theorem involution_difference_trace
    {M : Type} [Fintype M] [DecidableEq M]
    (G T : CMatrix M M) (hG : G * G = 1) (hT : T * T = 1)
    (hGh : Gᴴ = G) (hTh : Tᴴ = T) (hA : G - T ≠ 0) :
    Matrix.trace (G * (G - T)) ≠ 0 := by
  intro he
  have hAh : (G - T)ᴴ = G - T := by rw [Matrix.conjTranspose_sub, hGh, hTh]
  have hEq : Matrix.trace ((G - T)ᴴ * (G - T)) = 2 * Matrix.trace (G * (G - T)) := by
    rw [hAh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hG, hT, Matrix.trace_sub,
      Matrix.trace_mul_comm T G]
    ring
  rw [he, mul_zero] at hEq
  exact hA (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hEq)

private theorem diagonal_trace_product_zero
    {M : Type} [Fintype M] [DecidableEq M]
    (f : M → ℂ) (X : CMatrix M M) (hX : ∀ i, X i i = 0) :
    Matrix.trace (Matrix.diagonal f * X) = 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, hX]

private theorem shadow_trace_product_zero
    {M : Type} [Fintype M] [DecidableEq M]
    {H P X : CMatrix M M} (hP : InStrictB2L H P)
    (hDiag : ∀ i, X i i = 0) (hTrace : Matrix.trace (H * X) = 0) :
    Matrix.trace (P * X) = 0 := by
  obtain ⟨f, z, rfl⟩ := hP
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    diagonal_trace_product_zero f X hDiag, hTrace, smul_zero, add_zero]

private theorem involution_sign_real (ε : ℂ) (hε : ε * ε = 1) :
    star ε = ε := by
  have h : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  rcases mul_eq_zero.mp h with he | he
  · rw [sub_eq_zero.mp he, star_one]
  · rw [eq_neg_of_add_eq_zero_left he, star_neg, star_one]

set_option maxHeartbeats 700000 in
private theorem mixed_beta_cross_trace_relation
    {M : Type} [Fintype M] [DecidableEq M]
    (H G K D : CMatrix M M)
    (f : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal f + γ • H)
    (hKsq : K * K = 1) (hKD : Commute K D)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (a b c d ε : ℂ)
    (hP : let T := K * G * K
      InStrictB2L H ((ε * a) • (G * K) - (ε * b) • (T * K) -
        c • (D * G) + d • (D * T))) :
    let T := K * G * K
    let A := G - T
    ε * (a + b) * Matrix.trace (A * A) + (c + d) * Matrix.trace (A * A * (K * D)) = 0 := by
  let T := K * G * K
  let A := G - T
  let X := A * K
  let P := (ε * a) • (G * K) - (ε * b) • (T * K) -
    c • (D * G) + d • (D * T)
  have hKT : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hKsq, one_mul]
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, hKsq, mul_one]
  have hKAK : K * A * K = -A := by
    change K * (G - T) * K = -(G - T)
    rw [Matrix.mul_sub, Matrix.sub_mul, hKT, Matrix.mul_assoc G K K, hKsq, mul_one, neg_sub]
  have hX : X = K * T - T * K := by simp only [X, A, Matrix.sub_mul, hKT]
  have hXd (i : M) : X i i = 0 := by
    rw [hX, show T = Matrix.diagonal t from ht, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (K i i), sub_self]
  have hXG : Matrix.trace (G * X) = 0 := by
    rw [hX, hKT, hTK, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc G G K,
      Matrix.trace_mul_cycle' G K G, Matrix.mul_assoc G G K, sub_self]
  have hXH : Matrix.trace (H * X) = 0 := by
    rw [hG', Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      diagonal_trace_product_zero f X hXd, zero_add] at hXG
    exact (mul_eq_zero.mp hXG).resolve_left hγ
  have hTrP : Matrix.trace (P * X) = 0 := shadow_trace_product_zero hP hXd hXH
  have hGt : Matrix.trace (T * A) = -Matrix.trace (G * A) := by
    calc
      Matrix.trace (T * A) = Matrix.trace (K * (G * (K * A))) := by simp only [T, Matrix.mul_assoc]
      _ = Matrix.trace ((G * (K * A)) * K) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (G * (K * A * K)) := by simp only [Matrix.mul_assoc]
      _ = -Matrix.trace (G * A) := by rw [hKAK, Matrix.mul_neg, Matrix.trace_neg]
  have hGa : Matrix.trace (A * A) = 2 * Matrix.trace (G * A) := by
    change Matrix.trace ((G - T) * A) = _
    rw [Matrix.sub_mul, Matrix.trace_sub, hGt]
    ring
  have hC : Matrix.trace (D * T * X) = -Matrix.trace (D * G * X) := by
    change Matrix.trace (D * (K * G * K) * (A * K)) = _
    have he : D * (K * G * K) * (A * K) = (D * K * G) * (K * A * K) := by
      simp only [Matrix.mul_assoc]
    rw [he, hKAK, Matrix.mul_neg, Matrix.trace_neg]
    congr 1
    calc
      _ = Matrix.trace (K * (D * G * A)) := by
        rw [← hKD.eq]
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((D * G * A) * K) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [X, Matrix.mul_assoc]
  have hPart : Matrix.trace (D * G * X) - Matrix.trace (D * T * X) =
      Matrix.trace (A * A * (K * D)) := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    change Matrix.trace (D * A * (A * K)) = _
    calc
      _ = Matrix.trace (D * (A * A * K)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A * A * K) * D) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hC] at hPart
  have hDG : Matrix.trace (D * G * X) = Matrix.trace (A * A * (K * D)) / 2 := by
    linear_combination hPart / 2
  have hDT : Matrix.trace (D * T * X) = -Matrix.trace (A * A * (K * D)) / 2 := by
    rw [hC, hDG]
    ring
  have hGKa : Matrix.trace (G * K * X) = -Matrix.trace (G * A) := by
    rw [show G * K * X = G * (K * A * K) by simp only [X, Matrix.mul_assoc],
      hKAK, Matrix.mul_neg, Matrix.trace_neg]
  have hTKa : Matrix.trace (T * K * X) = Matrix.trace (G * A) := by
    rw [show T * K * X = T * (K * A * K) by simp only [X, Matrix.mul_assoc],
      hKAK, Matrix.mul_neg, Matrix.trace_neg, hGt, neg_neg]
  show ε * (a + b) * Matrix.trace (A * A) +
      (c + d) * Matrix.trace (A * A * (K * D)) = 0
  simp only [P, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, hGKa, hTKa, hDG, hDT] at hTrP
  linear_combination -2 * hTrP + ε * (a + b) * hGa

set_option maxHeartbeats 700000 in
/-- The cross-matter probe pairs with the diagonal commutator. The resulting
trace has a sign and its equality case is a matrix identity. -/
private theorem mixed_beta_cross_trace_bound
    {M : Type} [Fintype M] [DecidableEq M]
    (H G K D : CMatrix M M)
    (f : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal f + γ • H)
    (hG : Gᴴ = G) (hK : Kᴴ = K) (hD : Dᴴ = D)
    (hKsq : K * K = 1) (hDsq : D * D = 1) (hKD : Commute K D)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (hA : G - K * G * K ≠ 0)
    (a b c d : ℝ) (hq : 0 < c + d)
    (ε : ℂ) (hε : ε * ε = 1)
    (hP : let T := K * G * K
      InStrictB2L H ((ε * (a : ℂ)) • (G * K) - (ε * (b : ℂ)) • (T * K) -
        (c : ℂ) • (D * G) + (d : ℂ) • (D * T))) :
    a + b ≤ c + d ∧ (a + b = c + d → (ε • K + D) * (G - K * G * K) = 0) := by
  let T := K * G * K
  let A := G - T
  let E := ε • K + D
  have hTh : Tᴴ = T := by simp only [T, Matrix.conjTranspose_mul, hG, hK, Matrix.mul_assoc]
  have hAh : Aᴴ = A := by rw [Matrix.conjTranspose_sub, hG, hTh]
  have hRel := mixed_beta_cross_trace_relation H G K D f γ hγ hG' hKsq hKD t ht a b c d ε hP
  change ε * ((a : ℂ) + b) * Matrix.trace (A * A) +
    ((c : ℂ) + d) * Matrix.trace (A * A * (K * D)) = 0 at hRel
  have hEh : Eᴴ = E := by simp only [E, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    involution_sign_real ε hε, hK, hD]
  have hEq : E * E = (2 : ℂ) • (1 + ε • (K * D)) := by
    calc
      E * E = (ε * ε) • (1 : CMatrix M M) + 1 + (2 * ε) • (K * D) := by
        simp only [E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hKsq, hDsq, ← hKD.eq]
        module
      _ = _ := by rw [hε]; module
  have hTrace : Matrix.trace ((E * A)ᴴ * (E * A)) =
      2 * (Matrix.trace (A * A) + ε * Matrix.trace (A * A * (K * D))) := by
    rw [Matrix.conjTranspose_mul, hAh, hEh, Matrix.mul_assoc A E (E * A),
      ← Matrix.mul_assoc E E A, hEq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, one_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hc : Matrix.trace (A * (K * D * A)) = Matrix.trace (A * A * (K * D)) := by
      rw [Matrix.trace_mul_cycle' A (K * D) A, ← Matrix.mul_assoc]
    rw [hc]
  have hFit : ((c : ℂ) + d) * Matrix.trace ((E * A)ᴴ * (E * A)) =
      2 * (((c : ℂ) + d) - ((a : ℂ) + b)) * Matrix.trace (A * A) := by
    rw [hTrace]
    linear_combination (2 * ε) * hRel - (2 * ((a : ℂ) + b) * Matrix.trace (A * A)) * hε
  have hTrN : 0 ≤ (Matrix.trace ((E * A)ᴴ * (E * A))).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (E * A)).trace_nonneg).1
  have hPos : 0 < (Matrix.trace (A * A)).re := by
    have hn : 0 ≤ Matrix.trace (A * A) := by
      simpa only [hAh] using (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    have he : Matrix.trace (A * A) ≠ 0 := by
      intro h
      apply hA
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (hAh.symm ▸ h)
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hn
    exact lt_of_le_of_ne hr fun hz => he (Complex.ext hz.symm hi.symm)
  have hFitR := congrArg Complex.re hFit
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.re_ofReal_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul] at hFitR
  refine ⟨?_, ?_⟩
  · by_contra! hp
    have hNeg : 2 * (c + d - (a + b)) * (Matrix.trace (A * A)).re < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hPos
    have hNonneg := mul_nonneg hq.le hTrN
    linarith
  · intro h
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hh : (a : ℂ) + b = (c : ℂ) + d := by exact_mod_cast h
    rw [hh, sub_self, mul_zero, zero_mul] at hFit
    exact (mul_eq_zero.mp hFit).resolve_left (by exact_mod_cast hq.ne')

private theorem balanced_beta_transport_commutes
    {M : Type} [Fintype M] [DecidableEq M]
    (H G T E : CMatrix M M) (hH : H.IsHermitian)
    (f : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal f + γ • H)
    (hG : Gᴴ = G) (hE : Eᴴ = E)
    (t : M → ℂ) (ht : T = Matrix.diagonal t)
    (hEG : E * G = E * T) (hGE : G * E = T * E)
    (hL : InStrictB2L H (E * G)) :
    Commute E G := by
  let X := E * G - G * E
  have hXt : X = E * T - T * E := by
    change E * G - G * E = _
    rw [hEG, hGE]
  have hXd (i : M) : X i i = 0 := by
    rw [hXt, ht, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_comm (E i i), sub_self]
  have hXG : Matrix.trace (G * X) = 0 := by
    dsimp only [X]
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc G G E,
      Matrix.trace_mul_cycle' G E G, Matrix.mul_assoc G G E, sub_self]
  have hXH : Matrix.trace (H * X) = 0 := by
    rw [hG', Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      diagonal_trace_product_zero f X hXd, zero_add] at hXG
    exact (mul_eq_zero.mp hXG).resolve_left hγ
  have hReverse : InStrictB2L H (G * E) := by
    simpa only [Matrix.conjTranspose_mul, hE, hG] using inStrictB2L_conjTranspose hH hL
  have hXL : InStrictB2L H X := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      inStrictB2L_add hL (inStrictB2L_smul (-1) hReverse)
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (shadow_trace_product_zero (inStrictB2L_conjTranspose hH hXL) hXd hXH))


private theorem beta_balanced_diagonal_sign
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (d₀ : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hGh : (Matrix.diagonal d₀ + γ • H)ᴴ = Matrix.diagonal d₀ + γ • H)
    (hGsq : (Matrix.diagonal d₀ + γ • H) * (Matrix.diagonal d₀ + γ • H) = 1)
    (K D : CMatrix M M) (hKh : Kᴴ = K) (hDh : Dᴴ = D) (hKsq : K * K = 1)
    (ε a b : ℂ) (hε : ε * ε = 1) (hab : a ≠ b)
    (hTne : Matrix.diagonal d₀ + γ • H ≠ K * (Matrix.diagonal d₀ + γ • H) * K)
    (hZero : (ε • K + D) * ((Matrix.diagonal d₀ + γ • H) - K * (Matrix.diagonal d₀ + γ • H) * K) = 0)
    (t : M → ℂ) (ht : K * (Matrix.diagonal d₀ + γ • H) * K = Matrix.diagonal t)
    (hProbe : let G := Matrix.diagonal d₀ + γ • H
      let T := K * G * K
      InStrictB2L H ((ε * a) • (G * K) - (ε * b) • (T * K) - b • (D * G) + a • (D * T))) :
    D = -(ε • K) := by
  let G := Matrix.diagonal d₀ + γ • H
  let T := K * G * K
  let E := ε • K + D
  have hKT : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hKsq, one_mul]
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, hKsq, mul_one]
  have hEh : Eᴴ = E := by
    simp only [E, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      involution_sign_real ε hε, hKh, hDh]
  have hET : E * T = E * G := by
    have he := hZero
    change E * (G - T) = 0 at he
    rwa [Matrix.mul_sub, sub_eq_zero, eq_comm] at he
  have hEL : InStrictB2L H (E * G) := by
    have hP : (ε * a) • (G * K) - (ε * b) • (T * K) - b • (D * G) + a • (D * T) =
        (a - b) • (E * G) := by
      have hE' : D = E - ε • K := by dsimp [E]; abel
      rw [hE']
      simp only [Matrix.sub_mul, Matrix.smul_mul, hET, hKT, hTK]
      module
    change InStrictB2L H ((ε * a) • (G * K) - (ε * b) • (T * K) - b • (D * G) + a • (D * T)) at hProbe
    rw [hP] at hProbe
    have hn : a - b ≠ 0 := sub_ne_zero.mpr hab
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using inStrictB2L_smul (a - b)⁻¹ hProbe
  have hGE : G * E = T * E := by
    have hGherm : Gᴴ = G := hGh
    have hTh : Tᴴ = T := by simp only [T, Matrix.conjTranspose_mul, hGherm, hKh, Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_mul, hEh, hGherm, hTh] using congrArg Matrix.conjTranspose hET.symm
  have hEG := balanced_beta_transport_commutes H G T E hH d₀ γ hγ rfl hGh hEh t ht hET.symm hGE hEL
  obtain ⟨u, v, hAff⟩ := shadow_commutant_affine H hConn d₀ γ hγ (E * G) hEL (hEG.mul_left (Commute.refl G))
  have hE : E = u • G + v • 1 := by
    change E * G = u • 1 + v • G at hAff
    have he := congrArg (fun X : CMatrix M M => X * G) hAff
    have hGs : G * G = 1 := hGsq
    simpa only [Matrix.mul_assoc, hGs, mul_one, Matrix.add_mul, Matrix.smul_mul, one_mul] using he
  have hTrA : Matrix.trace (G - T) = 0 := by
    have hTr : Matrix.trace T = Matrix.trace G := by
      rw [show T = K * G * K from rfl, Matrix.trace_mul_comm (K * G) K, ← Matrix.mul_assoc, hKsq, one_mul]
    rw [Matrix.trace_sub, hTr, sub_self]
  have hT : T * T = 1 := by
    have hKK (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hKsq, one_mul]
    have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hGsq, one_mul]
    simp only [T, Matrix.mul_assoc, hKK, hGG, hKsq]
  have hTh : Tᴴ = T := by
    have hG : Gᴴ = G := hGh
    simp only [T, Matrix.conjTranspose_mul, hKh, hG, Matrix.mul_assoc]
  have hTrace := congrArg (fun X : CMatrix M M => Matrix.trace X) hZero
  change Matrix.trace (E * (G - T)) = Matrix.trace (0 : CMatrix M M) at hTrace
  rw [hE, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, hTrA, smul_zero, add_zero, Matrix.trace_zero] at hTrace
  have hu : u = 0 := (mul_eq_zero.mp hTrace).resolve_right
    (involution_difference_trace G T hGsq hT hGh hTh (sub_ne_zero.mpr hTne))
  have hEzero : E = 0 := by
    have he := hZero
    change E * (G - T) = 0 at he
    rw [hE, hu, zero_smul, zero_add, Matrix.smul_mul, one_mul] at he
    rw [hE, hu, zero_smul, zero_add, (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hTne), zero_smul]
  exact eq_neg_of_add_eq_zero_right hEzero

private theorem equal_beta_blocks_extract_symmetric_product
    {M : Type} [Fintype M] [DecidableEq M]
    (H G K D : CMatrix M M) (hG : G * G = 1) (hK : K * K = 1)
    (r ε a b : ℂ) (hr : r ≠ 0) (hε : ε ≠ 0) (hdet : a * a - b * b ≠ 0)
    (hD : D = -(ε • K))
    (h0 : let T := K * G * K
      InStrictB2L H (r • ((ε * a) • (G * K * G) - b • D) +
        r • ((ε * b) • (T * K * T) - a • D)))
    (h1 : let T := K * G * K
      InStrictB2L H (r • ((ε * a) • K - b • (G * D * G)) +
        r • ((ε * b) • K - a • (T * D * T)))) :
    InStrictB2L H (((1 / 2 : ℂ) • (G * K + K * G)) * (K * G * K)) := by
  let T := K * G * K
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  have hT : T * T = 1 := by
    have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hK, one_mul]
    have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hG, one_mul]
    simp only [T, Matrix.mul_assoc, hKK, hGG, hK]
  have hGKT : G * K + K * G = T * K + K * T := by
    have h1 : T * K = K * G := by simp only [T, Matrix.mul_assoc, hK, mul_one]
    have h2 : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hK, one_mul]
    rw [h1, h2, add_comm]
  have hS2G (A : CMatrix M M) (hA : A * A = 1)
      (hSA : S = (1 / 2 : ℂ) • (A * K + K * A)) :
      A * K * A = (2 : ℂ) • (S * A) - K := by
    rw [hSA, Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
      Matrix.add_mul, Matrix.mul_assoc K A A, hA, mul_one, add_sub_cancel_right]
  have hSG := hS2G G hG rfl
  have hST := hS2G T hT (by rw [show S = (1 / 2 : ℂ) • (G * K + K * G) from rfl, hGKT])
  let z := 2 * r * ε
  have hzne : z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr) hε
  have hStrip {X : CMatrix M M} (h : InStrictB2L H (z • X)) : InStrictB2L H X := by
    simpa only [smul_smul, inv_mul_cancel₀ hzne, one_smul] using inStrictB2L_smul z⁻¹ h
  change InStrictB2L H (r • ((ε * a) • (G * K * G) - b • D) +
    r • ((ε * b) • (T * K * T) - a • D)) at h0
  change InStrictB2L H (r • ((ε * a) • K - b • (G * D * G)) +
    r • ((ε * b) • K - a • (T * D * T))) at h1
  have hM0 : InStrictB2L H (a • (S * G) + b • (S * T)) := by
    apply hStrip
    rw [hD, hSG, hST] at h0
    convert h0 using 1
    dsimp only [z]
    module
  have hM1 : InStrictB2L H (b • (S * G) + a • (S * T)) := by
    apply hStrip
    have hDconj (A : CMatrix M M) : A * D * A = -(ε • (A * K * A)) := by
      rw [hD, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hDconj G, hDconj T, hSG, hST] at h1
    convert h1 using 1
    dsimp only [z]
    module
  have hZ := inStrictB2L_add (inStrictB2L_smul a hM1) (inStrictB2L_smul (-b) hM0)
  have he : a • (b • (S * G) + a • (S * T)) + (-b) • (a • (S * G) + b • (S * T)) =
      (a * a - b * b) • (S * T) := by module
  rw [he] at hZ
  simpa only [smul_smul, inv_mul_cancel₀ hdet, one_smul] using inStrictB2L_smul (a * a - b * b)⁻¹ hZ

private theorem symmetric_product_in_shadow_scalar
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G K : CMatrix M M) (hEq : G = Matrix.diagonal d + γ • H)
    (hG : G * G = 1) (hK : K * K = 1)
    (hOff : ∃ i j, i ≠ j ∧ G i j ≠ 0)
    (hT : ∃ t, K * G * K = Matrix.diagonal t)
    (hL : InStrictB2L H (((1 / 2 : ℂ) • (G * K + K * G)) * (K * G * K))) :
    ∃ u : ℂ, (1 / 2 : ℂ) • (G * K + K * G) = u • (1 : CMatrix M M) := by
  let T := K * G * K
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  have hSq : T * T = 1 := by
    have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hK, one_mul]
    have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hG, one_mul]
    simp only [T, Matrix.mul_assoc, hKK, hGG, hK]
  have hSG : Commute S G := by
    show S * G = G * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc G G K, Matrix.mul_assoc K G G, hG, one_mul, mul_one,
      Matrix.mul_assoc G K G, add_comm]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc G K K, ← Matrix.mul_assoc K K G, hK, one_mul, mul_one,
      Matrix.mul_assoc K G K, add_comm]
  have hST : Commute S T := (hSK.mul_right hSG).mul_right hSK
  obtain ⟨t, ht⟩ := hT
  change T = Matrix.diagonal t at ht
  obtain ⟨i, j, hij, hedge, htij⟩ : ∃ i j, i ≠ j ∧ H i j ≠ 0 ∧ t i ≠ t j := by
    by_contra! he
    have hConst (i j : M) : t i = t j := by
      induction hConn i j with
      | refl => rfl
      | @tail x y _ hEdge ih => exact ih.trans (he x y hEdge.1 hEdge.2)
    obtain ⟨i, j, hij, hGij⟩ := hOff
    have hT' : T = t i • (1 : CMatrix M M) := by
      rw [ht]
      ext x y
      by_cases he : x = y
      · subst y
        simp [hConst x i]
      · simp [he]
    have h : K * T * K = G := by
      have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, hK, one_mul]
      simp only [T, Matrix.mul_assoc, hKK, hK, mul_one]
    have hG' : G = t i • (1 : CMatrix M M) := by
      rw [← h, hT', Matrix.mul_smul, Matrix.smul_mul, mul_one, hK]
    exact hGij (by simp [hG', Matrix.one_apply_ne hij])
  obtain ⟨e, z, hZ⟩ : InStrictB2L H (S * T) := hL
  have hSij : S i j = 0 := by
    have he := congrFun (congrFun hST.eq i) j
    change (S * T) i j = (T * S) i j at he
    rw [ht, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hh : S i j * (t i - t j) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr htij)
  have hz : z = 0 := by
    have he := congrFun (congrFun hZ i) j
    rw [ht, Matrix.mul_diagonal, hSij, zero_mul, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
      zero_add, Matrix.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hedge
  have hS : S = Matrix.diagonal (fun i => e i * t i) := by
    calc
      S = (S * T) * T := by rw [Matrix.mul_assoc, hSq, mul_one]
      _ = _ := by rw [hZ, hz, zero_smul, add_zero, ht, Matrix.diagonal_mul_diagonal]
  have hh := hSG.eq
  change S * G = G * S at hh
  rw [hS, hEq] at hh
  obtain ⟨u, hu⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d γ hγ _ hh
  refine ⟨u, ?_⟩
  change S = u • 1
  rw [hS]
  ext i j
  by_cases h : i = j <;> simp [h, hu]

private theorem diagonal_marginal_pop_readout
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (q : Qubit → ℝ)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c =
      if b = c then (q b : ℂ) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (row : Equiv.Perm Qubit) (k : Qubit × B) :
    let P (b c : Qubit) :=
      ketBra (fun m => star (gBlk h b c k m)) (fun m => star (gBlk h b c k m))
    compressedEffect ctx.ω.matrix (localLiftB h) k =
      (q 0 : ℂ) • (P (row 0) 0 + P (row 1) 0) +
        (q 1 : ℂ) • (P (row 0) 1 + P (row 1) 1) := by
  intro P
  rw [compressedEffect_localLiftB_eq]
  simp_rw [hMarg]
  have hIndex (b : Qubit) : (∑ b' : Qubit, P b' b) =
      P (row 0) b + P (row 1) b := by
    rw [← Equiv.sum_comp row (fun x => P x b), Fin.sum_univ_two]
  change (∑ b : Qubit, ∑ c : Qubit, (if b = c then (q b : ℂ) else 0) •
    ∑ b' : Qubit, ketBra (fun m => star (gBlk h b' c k m)) (fun m => star (gBlk h b' b k m))) = _
  simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, zero_smul, add_zero, zero_add]
  change (q 0 : ℂ) • (P 0 0 + P 1 0) + (q 1 : ℂ) • (P 0 1 + P 1 1) = _
  have hI (b : Qubit) : P 0 b + P 1 b = P (row 0) b + P (row 1) b := by
    simpa only [Fin.sum_univ_two] using hIndex b
  rw [hI 0, hI 1]


private theorem mixed_beta_population_sign
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hG : Gᴴ = G) (hGsq : G * G = 1)
    (q : ℝ) (hq : q ≠ 0)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q : ℂ) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (Q : MixedBetaInvolutionBlocks G h) :
    let S := (1 / 2 : ℂ) • (G * Q.K + Q.K * G)
    let T := Q.K * G * Q.K
    InStrictB2L H (S * (((Q.s : ℂ) * (Q.s : ℂ)) • G + ((Q.r : ℂ) * (Q.r : ℂ)) • T)) := by
  let M := Qubit × B
  let S := (1 / 2 : ℂ) • (G * Q.K + Q.K * G)
  let T := Q.K * G * Q.K
  let r := (Q.r : ℂ) * (Q.r : ℂ)
  let s := (Q.s : ℂ) * (Q.s : ℂ)
  obtain ⟨e, he⟩ := Q.hDdiag
  let E := Matrix.diagonal e
  have hE : Q.Vᴴ * E * Q.V = Q.K := by
    rw [show E = Q.V * Q.K * Q.Vᴴ from he.symm]
    have hVV (X : CMatrix M M) : Q.Vᴴ * (Q.V * X) = X := by rw [← Matrix.mul_assoc, Q.hV, one_mul]
    simp only [Matrix.mul_assoc, hVV, Q.hV, mul_one]
  let P (b c : Qubit) (k : M) :=
    ketBra (fun m => star (gBlk h b c k m)) (fun m => star (gBlk h b c k m))
  have hSing (b c : Qubit) :
      (∑ k : M, e k • P b c k) = (gBlk h b c)ᴴ * E * gBlk h b c := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, E, Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, star_star, Matrix.mul_diagonal, Matrix.conjTranspose_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hSumFin (indices : Finset M) :
      InStrictB2L H (∑ k ∈ indices, e k • compressedEffect ctx.ω.matrix (localLiftB h) k) := by
    induction indices using Finset.induction_on with
    | empty => simpa using inStrictB2L_zero H
    | @insert k ks hk hks =>
        rw [Finset.sum_insert hk]
        exact inStrictB2L_add (inStrictB2L_smul (e k) (strictB2L_of_real
          (compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hh k))) hks
  have hSum := hSumFin Finset.univ
  have hPop (k : M) : compressedEffect ctx.ω.matrix (localLiftB h) k =
      (q : ℂ) • ((P (Q.row 0) 0 k + P (Q.row 1) 0 k) +
        (P (Q.row 0) 1 k + P (Q.row 1) 1 k)) :=
    by simpa only [← smul_add] using diagonal_marginal_pop_readout ctx (fun _ => q) hMarg h Q.row k
  have hEq :
      (∑ k : M, e k • compressedEffect ctx.ω.matrix (localLiftB h) k) =
        (q : ℂ) • (((gBlk h (Q.row 0) 0)ᴴ * E * gBlk h (Q.row 0) 0 +
                    (gBlk h (Q.row 1) 0)ᴴ * E * gBlk h (Q.row 1) 0) +
                  ((gBlk h (Q.row 0) 1)ᴴ * E * gBlk h (Q.row 0) 1 +
                    (gBlk h (Q.row 1) 1)ᴴ * E * gBlk h (Q.row 1) 1)) := by
    simp_rw [hPop, smul_smul, mul_comm (e _), ← smul_smul, ← Finset.smul_sum,
      smul_add, Finset.sum_add_distrib, hSing]
    module
  have hTKT : Q.K * (G * Q.K * G) * Q.K = T * Q.K * T := by
    have hKK (X : CMatrix M M) : Q.K * (Q.K * X) = X := by
      rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
    simp only [T, Matrix.mul_assoc, hKK]
  have hT : T * T = 1 := by
    have hKK (A : CMatrix M M) : Q.K * (Q.K * A) = A := by rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
    have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hGsq, one_mul]
    simp only [T, Matrix.mul_assoc, hKK, hGG, Q.hKsq]
  have hGKT : G * Q.K + Q.K * G = T * Q.K + Q.K * T := by
    have h1 : T * Q.K = Q.K * G := by simp only [T, Matrix.mul_assoc, Q.hKsq, mul_one]
    have h2 : Q.K * T = G * Q.K := by simp only [T, ← Matrix.mul_assoc, Q.hKsq, one_mul]
    rw [h1, h2, add_comm]
  have hS2 (A : CMatrix M M) (hA : A * A = 1)
      (hSA : S = (1 / 2 : ℂ) • (A * Q.K + Q.K * A)) :
      A * Q.K * A = (2 : ℂ) • (S * A) - Q.K := by
    rw [hSA, Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
      Matrix.add_mul, Matrix.mul_assoc Q.K A A, hA, mul_one, add_sub_cancel_right]
  have hSG := hS2 G hGsq rfl
  have hST := hS2 T hT (by rw [show S = (1 / 2 : ℂ) • (G * Q.K + Q.K * G) from rfl, hGKT])
  have hNorm :
      (∑ k : M, e k • compressedEffect ctx.ω.matrix (localLiftB h) k) =
        (2 * (q : ℂ)) • (S * (s • G + r • T)) := by
    have hn00 := (mul_comm Q.c00 (star Q.c00)).trans Q.hn00
    have hn10 := (mul_comm Q.c10 (star Q.c10)).trans Q.hn10
    have hn01 := (mul_comm Q.c01 (star Q.c01)).trans Q.hn01
    have hn11 := (mul_comm Q.c11 (star Q.c11)).trans Q.hn11
    rw [hEq, Q.h00, Q.h10, Q.h01, Q.h11]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Q.hK, hG,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hn00, hn10, hn01, hn11]
    have h10 : (G * Q.Vᴴ) * E * (Q.V * G) = G * Q.K * G := by
      calc
        _ = G * (Q.Vᴴ * E * Q.V) * G := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE]
    have h01 : (Q.K * Q.Vᴴ) * E * (Q.V * Q.K) = Q.K := by
      calc
        _ = Q.K * (Q.Vᴴ * E * Q.V) * Q.K := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Q.hKsq, one_mul]
    have h11 : (Q.K * (G * Q.Vᴴ)) * E * (Q.V * G * Q.K) = T * Q.K * T := by
      calc
        _ = Q.K * (G * (Q.Vᴴ * E * Q.V) * G) * Q.K := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, hTKT]
    rw [hE, h10, h01, h11, hSG, hST, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    dsimp only [r, s]
    module
  rw [hNorm] at hSum
  have hz : (2 * (q : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hq)
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using inStrictB2L_smul (2 * (q : ℂ))⁻¹ hSum

private theorem unequal_beta_blocks_row_sum
    {M : Type} [Fintype M] [DecidableEq M]
    (H G K D : CMatrix M M) (hG : G * G = 1) (hK : K * K = 1)
    (r s ε a b : ℂ) (hε : ε ≠ 0)
    (hD : D = -(ε • K))
    (h0 : let T := K * G * K
      InStrictB2L H (r • ((ε * a) • (G * K * G) - b • D) +
        s • ((ε * b) • (T * K * T) - a • D)))
    (h1 : let T := K * G * K
      InStrictB2L H (s • ((ε * a) • K - b • (G * D * G)) +
        r • ((ε * b) • K - a • (T * D * T)))) :
    let S := (1 / 2 : ℂ) • (G * K + K * G)
    InStrictB2L H
      (((2 * (r * a + s * b)) • (S * S) + ((r - s) * (b - a)) • (1 : CMatrix M M)) * K) := by
  let T := K * G * K
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  have hT : T * T = 1 := by
    have hKK (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hK, one_mul]
    have hGG (X : CMatrix M M) : G * (G * X) = X := by rw [← Matrix.mul_assoc, hG, one_mul]
    simp only [T, Matrix.mul_assoc, hKK, hGG, hK]
  have hGKT : G * K + K * G = T * K + K * T := by
    have h1 : T * K = K * G := by simp only [T, Matrix.mul_assoc, hK, mul_one]
    have h2 : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hK, one_mul]
    rw [h1, h2, add_comm]
  have hS2 (X : CMatrix M M) (hX : X * X = 1)
      (hSX : S = (1 / 2 : ℂ) • (X * K + K * X)) :
      X * K * X = (2 : ℂ) • (S * X) - K := by
    rw [hSX, Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
      Matrix.add_mul, Matrix.mul_assoc K X X, hX, mul_one, add_sub_cancel_right]
  have hSG := hS2 G hG rfl
  have hST := hS2 T hT (by rw [show S = (1 / 2 : ℂ) • (G * K + K * G) from rfl, hGKT])
  have hGK : (2 : ℂ) • (S * K) = G + T := by
    simp only [S, Matrix.smul_mul, smul_smul, Matrix.add_mul, Matrix.mul_assoc G K K,
      hK, mul_one, T]
    norm_num
  have hGsum : S * G + S * T = (2 : ℂ) • (S * S * K) := by
    rw [← Matrix.mul_add, ← hGK, Matrix.mul_smul, Matrix.mul_assoc]
  have hDconj (X : CMatrix M M) : X * D * X = -(ε • (X * K * X)) := by
    rw [hD, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  let z := 2 * ε
  have hzne : z ≠ 0 := mul_ne_zero (by norm_num) hε
  have hStrip {X : CMatrix M M} (h : InStrictB2L H (z • X)) : InStrictB2L H X := by
    simpa only [smul_smul, inv_mul_cancel₀ hzne, one_smul] using inStrictB2L_smul z⁻¹ h
  change InStrictB2L H (r • ((ε * a) • (G * K * G) - b • D) +
    s • ((ε * b) • (T * K * T) - a • D)) at h0
  change InStrictB2L H (s • ((ε * a) • K - b • (G * D * G)) +
    r • ((ε * b) • K - a • (T * D * T))) at h1
  have h := inStrictB2L_add h0 h1
  rw [hDconj G, hDconj T, hD, hSG, hST] at h
  intro S'
  change InStrictB2L H (((2 * (r * a + s * b)) • (S * S) +
    ((r - s) * (b - a)) • (1 : CMatrix M M)) * K)
  apply hStrip
  convert h using 1
  simp only [z, Matrix.add_mul, Matrix.smul_mul, one_mul]
  have hh : (2 * (r * a + s * b)) • (S * S * K) = (r * a + s * b) • (S * G + S * T) := by
    rw [hGsum, smul_smul, mul_comm (r * a + s * b)]
  rw [hh]
  module

private theorem shadow_shifted_form {M : Type} [DecidableEq M]
    (H X : CMatrix M M) (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hX : InStrictB2L H X) :
    ∃ (e : M → ℂ) (u : ℂ), X = Matrix.diagonal e + u • (Matrix.diagonal d + γ • H) := by
  obtain ⟨δ, z, rfl⟩ := hX
  refine ⟨fun i => δ i - z / γ * d i, z / γ, ?_⟩
  have he : z / γ * γ = z := div_mul_cancel₀ _ hγ
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(H i i) * he
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul, zero_add]
    linear_combination -(H i j) * he

private theorem beta_population_and_row_sum_extract_symmetric_product
    {M : Type} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (G K : CMatrix M M) (hG : G = Matrix.diagonal d + γ • H)
    (hGsq : G * G = 1) (hKsq : K * K = 1)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (r s c e : ℂ) (hs : s ≠ 0) (hrs : r + s ≠ 0) (he : e ≠ 0)
    (hP : let S := (1 / 2 : ℂ) • (G * K + K * G)
      InStrictB2L H (S * (s • G + r • (K * G * K))))
    (hX : let S := (1 / 2 : ℂ) • (G * K + K * G)
      InStrictB2L H ((c • (S * S) + e • (1 : CMatrix M M)) * K)) :
    InStrictB2L H (((1 / 2 : ℂ) • (G * K + K * G)) * (K * G * K)) := by
  let T := K * G * K
  let S := (1 / 2 : ℂ) • (G * K + K * G)
  let C := T * K - K * T
  let P := S * (s • G + r • T)
  let X := (c • (S * S) + e • (1 : CMatrix M M)) * K
  obtain ⟨dp, z, hP'⟩ := shadow_shifted_form H P d γ hγ hP
  obtain ⟨dx, y, hX'⟩ := shadow_shifted_form H X d γ hγ hX
  rw [← hG] at hP' hX'
  have hTGd (f : M → ℂ) : T * Matrix.diagonal f = Matrix.diagonal f * T := by
    change T = Matrix.diagonal t at ht
    rw [ht, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hSG : Commute S G := by
    show S * G = G * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc G G K, Matrix.mul_assoc K G G, hGsq, one_mul, mul_one,
      Matrix.mul_assoc G K G, add_comm]
  have hSK : Commute S K := by
    show S * K = K * S
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc G K K, ← Matrix.mul_assoc K K G, hKsq, one_mul, mul_one,
      Matrix.mul_assoc K G K, add_comm]
  have hST : Commute S T := (hSK.mul_right hSG).mul_right hSK
  have hSimplifyK : (2 : ℂ) • (S * K) = G + T := by
    simp only [S, Matrix.smul_mul, smul_smul, Matrix.add_mul, Matrix.mul_assoc G K K, hKsq,
      mul_one, T]
    norm_num
  have hTG : T * G - G * T = (2 : ℂ) • (S * C) := by
    have he : G = (2 : ℂ) • (S * K) - T := by rw [hSimplifyK, add_sub_cancel_right]
    conv_lhs => rw [he]
    simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc T S K, ← hST.eq, Matrix.mul_assoc]
    module
  have hProbe (Y : CMatrix M M) (f : M → ℂ) (u : ℂ) (h : Y = Matrix.diagonal f + u • G) :
      T * Y - Y * T = (2 * u) • (S * C) := by
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hTGd, add_sub_add_left_eq_sub,
      ← smul_sub, hTG, smul_smul, mul_comm u]
  have hPcalc : T * P - P * T = (2 * s) • (S * (S * C)) := by
    have he : T * P - P * T = s • (S * (T * G - G * T)) := by
      simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc T S G, ← Matrix.mul_assoc T S T, ← hST.eq,
        Matrix.mul_assoc, Matrix.mul_sub]
      module
    rw [he, hTG, Matrix.mul_smul, smul_smul, mul_comm s]
  have hXcalc : T * X - X * T = (c • (S * S) + e • (1 : CMatrix M M)) * C := by
    have h : Commute T (c • (S * S) + e • (1 : CMatrix M M)) :=
      ((hST.symm.mul_right hST.symm).smul_right c).add_right ((Commute.one_right T).smul_right e)
    simp only [X, C, Matrix.mul_sub, ← Matrix.mul_assoc, h.eq]
  let u := z / s
  let W := S - u • (1 : CMatrix M M)
  have hu : s * u = z := by rw [mul_comm]; exact div_mul_cancel₀ _ hs
  have hWS : W * (S * C) = 0 := by
    have hh := hPcalc.symm.trans (hProbe P dp z hP')
    have hz : (2 * s) • (W * (S * C)) = 0 := by
      simp only [W, Matrix.sub_mul, Matrix.smul_mul, one_mul, smul_sub, smul_smul, mul_assoc, hu]
      rw [hh, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hs)
  have hWC : W * C = 0 := by
    have hWcomm : W * S = S * W := by
      simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    have hh := congrArg (fun A : CMatrix M M => W * A) (hXcalc.symm.trans (hProbe X dx y hX'))
    change W * ((c • (S * S) + e • (1 : CMatrix M M)) * C) = W * ((2 * y) • (S * C)) at hh
    have hx : (c • (S * S) + e • (1 : CMatrix M M)) * C =
        c • (S * S * C) + e • C := by
      rw [Matrix.add_mul (c • (S * S)) (e • (1 : CMatrix M M)) C]
      simp only [Matrix.smul_mul, one_mul]
    have h : W * (S * S * C) = 0 := by
      rw [Matrix.mul_assoc S S C, ← Matrix.mul_assoc W S (S * C), hWcomm, Matrix.mul_assoc,
        hWS, Matrix.mul_zero]
    have hz : e • (W * C) = 0 := by
      rw [hx] at hh
      simpa only [Matrix.mul_add, Matrix.mul_smul, h, hWS, smul_zero, zero_add] using hh
    exact (smul_eq_zero.mp hz).resolve_left he
  have hWT : W * (G - T) = 0 := by
    have h : C * K = T - G := by
      have hKK (X : CMatrix M M) : K * (K * X) = X := by rw [← Matrix.mul_assoc, hKsq, one_mul]
      simp only [C, T, Matrix.sub_mul, Matrix.mul_assoc, hKsq, mul_one, hKK]
    have hh := congrArg (fun X : CMatrix M M => X * K) hWC
    change W * C * K = 0 * K at hh
    rw [Matrix.mul_assoc, h, zero_mul, ← neg_sub G T, Matrix.mul_neg, neg_eq_zero] at hh
    exact hh
  have hRead : P = (r + s) • (S * T) + z • G - z • T := by
    have he : S * G = S * T + u • G - u • T := by
      calc
        _ = W * (G - T) + (S * T + u • G - u • T) := by
          simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, one_mul]
          abel
        _ = _ := by rw [hWT, zero_add]
    simp only [P, Matrix.mul_add, Matrix.mul_smul, he, smul_sub, smul_add, smul_smul, hu]
    module
  have hTL : InStrictB2L H T := by
    change T = Matrix.diagonal t at ht
    exact ⟨t, 0, by rw [ht, zero_smul, add_zero]⟩
  have hGL : InStrictB2L H G := ⟨d, γ, hG⟩
  have hL := inStrictB2L_add (inStrictB2L_add hP (inStrictB2L_smul (-z) hGL)) (inStrictB2L_smul z hTL)
  have hh : P + (-z) • G + z • T = (r + s) • (S * T) := by rw [hRead]; module
  change InStrictB2L H (P + (-z) • G + z • T) at hL
  rw [hh] at hL
  simpa only [smul_smul, inv_mul_cancel₀ hrs, one_smul] using inStrictB2L_smul (r + s)⁻¹ hL


private theorem scalar_beta_product_population_path_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (i j k : Qubit × B) (hik : i ≠ k) (hij : H i j ≠ 0) (hkj : H k j ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal d + γ • H)
    (hG : Gᴴ = G) (hGsq : G * G = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q : Qubit → ℝ) (hq0 : 0 < q 0) (hq1 : 0 ≤ q 1)
    (hMarg : ∀ b c : Qubit, matterMarginalB ctx.ω.matrix b c = if b = c then (q b : ℂ) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (Q : MixedBetaInvolutionBlocks G h)
    (u : ℂ) (hu : (1 / 2 : ℂ) • (G * Q.K + Q.K * G) = u • (1 : CMatrix (Qubit × B) _)) :
    False := by
  let M := Qubit × B
  let K := Q.K
  let V := Q.V
  let T := K * G * K
  obtain ⟨t, ht⟩ := Q.hTdiag
  change T = Matrix.diagonal t at ht
  obtain ⟨e, he⟩ := Q.hDdiag
  change V * K * Vᴴ = Matrix.diagonal e at he
  have hKG : K * G = T * K := by simp only [T, Matrix.mul_assoc, show K * K = 1 from Q.hKsq, mul_one]
  have hKS : K * Vᴴ = Vᴴ * Matrix.diagonal e := by
    rw [← he, Matrix.mul_assoc V K Vᴴ, ← Matrix.mul_assoc Vᴴ V, Q.hV, one_mul]
  have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
  have hGG (A : CMatrix M M) : G * (G * A) = A := by rw [← Matrix.mul_assoc, hGsq, one_mul]
  have hTsq : T * T = 1 := by
    simp only [T, Matrix.mul_assoc, hKK, hGG, show K * K = 1 from Q.hKsq]
  have hu' : G + T = (2 * u) • K := by
    have he := congrArg (fun X : CMatrix M M => (2 : ℂ) • (X * K)) hu
    change (2 : ℂ) • (((1 / 2 : ℂ) • (G * K + K * G)) * K) = _ at he
    simpa only [Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num,
      one_smul, Matrix.add_mul, Matrix.mul_assoc G K K, show K * K = 1 from Q.hKsq,
      Matrix.mul_one, Matrix.one_mul, T] using he
  have hAnti : G * T + T * G = ((2 * u) * (2 * u) - 2) • (1 : CMatrix M M) := by
    have he : (G + T) * (G + T) = ((2 * u) * (2 * u)) • (1 : CMatrix M M) := by
      rw [hu', Matrix.smul_mul, Matrix.mul_smul, smul_smul, Q.hKsq]
    simp only [Matrix.mul_add, Matrix.add_mul, hGsq, hTsq] at he
    rw [sub_smul, two_smul, ← he]
    abel
  have hTsign (n : M) : t n * t n = 1 := by
    have he := congrFun (congrFun hTsq n) n
    rw [ht, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at he
    exact he
  have hOpp (x y : M) (hxy : x ≠ y) (hGxy : G x y ≠ 0) : t x = -t y := by
    have he := congrFun (congrFun hAnti x) y
    rw [ht, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero] at he
    have hz : (t x + t y) * G x y = 0 := by linear_combination he
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_right hGxy)
  have hGedge (x y : M) (hxy : x ≠ y) : G x y = γ * H x y := by
    simp only [hG', Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, zero_add,
      Matrix.smul_apply, smul_eq_mul]
  let v (l n : M) := Vᴴ n l
  let a (l n : M) := 2 * u * e l - t n
  have hVGe (l n : M) : (G * Vᴴ) n l = a l n * v l n := by
    have he := congrFun (congrFun (congrArg (fun X : CMatrix M M => X * Vᴴ) hu') n) l
    change ((G + T) * Vᴴ) n l = ((2 * u) • K * Vᴴ) n l at he
    rw [Matrix.add_mul, Matrix.smul_mul, hKS, ht, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at he
    change (G * Vᴴ) n l = (2 * u * e l - t n) * Vᴴ n l
    linear_combination he
  have hCol00 (l n : M) : star (gBlk h (Q.row 0) 0 l n) = (star Q.c00) * v l n := by
    rw [Q.h00, Matrix.smul_apply, smul_eq_mul, star_mul']
    rfl
  have hCol10 (l n : M) : star (gBlk h (Q.row 1) 0 l n) = ((star Q.c10) * a l n) * v l n := by
    have he := congrArg Matrix.conjTranspose Q.h10
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hG] at he
    have he := congrFun (congrFun he n) l
    change star (gBlk h (Q.row 1) 0 l n) = (star Q.c10) * (G * Q.Vᴴ) n l at he
    have hg := hVGe l n
    change (G * Q.Vᴴ) n l = a l n * v l n at hg
    rw [mul_assoc, ← hg]
    exact he
  have hCol01 (l n : M) : star (gBlk h (Q.row 0) 1 l n) = ((star Q.c01) * e l) * v l n := by
    have he := congrArg Matrix.conjTranspose Q.h01
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Q.hK] at he
    have he := congrFun (congrFun he n) l
    change star (gBlk h (Q.row 0) 1 l n) = (star Q.c01) * (K * Vᴴ) n l at he
    rw [hKS, Matrix.mul_diagonal] at he
    rw [he]
    change _ = _ * Vᴴ n l
    ring
  have hCol11 (l n : M) : star (gBlk h (Q.row 1) 1 l n) =
      ((star Q.c11) * t n * e l) * v l n := by
    have he := congrFun (congrFun (congrArg Matrix.conjTranspose Q.h11) n) l
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Q.hK, hG,
      Matrix.smul_apply, smul_eq_mul] at he
    change star (gBlk h (Q.row 1) 1 l n) = (star Q.c11) * (K * (G * Vᴴ)) n l at he
    rw [← Matrix.mul_assoc K G Vᴴ, hKG, Matrix.mul_assoc, hKS, ht, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at he
    rw [he]
    change _ = _ * Vᴴ n l
    ring
  have hOnly (l x y : M) (hxy : x ≠ y) (htxy : t x = t y) (hvx : v l x ≠ 0) : v l y = 0 := by
    have hHxy : H x y = 0 := by
      by_contra hne
      have hop := hOpp x y hxy (by rw [hGedge x y hxy]; exact mul_ne_zero hγ hne)
      have hz : t x = 0 := by rw [← htxy] at hop; linear_combination hop / 2
      have hs := hTsign x
      simp [hz] at hs
    have hNe : H ≠ 0 := fun he => hij (by rw [he]; rfl)
    obtain ⟨dv, z, hz⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hh l
    have hRead : compressedEffect ctx.ω.matrix (localLiftB h) l x y = 0 := by
      rw [hz, Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, zero_add, Matrix.smul_apply,
        hHxy, smul_zero]
    let P (b c : Qubit) (k : M) :=
      ketBra (fun m => star (gBlk h b c k m)) (fun m => star (gBlk h b c k m))
    have hPop : compressedEffect ctx.ω.matrix (localLiftB h) l =
        (q 0 : ℂ) • (P (Q.row 0) 0 l + P (Q.row 1) 0 l) +
          (q 1 : ℂ) • (P (Q.row 0) 1 l + P (Q.row 1) 1 l) :=
      diagonal_marginal_pop_readout ctx q hMarg h Q.row l
    rw [hPop] at hRead
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, P, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, star_star] at hRead
    let c₁ : ℂ := (star Q.c10) * a l x
    let c₂ : ℂ := (star Q.c01) * e l
    let c₃ : ℂ := (star Q.c11) * t x * e l
    have hFact :
        ((q 0 : ℂ) * ((star Q.c00) * star (star Q.c00) + c₁ * star c₁) +
          (q 1 : ℂ) * (c₂ * star c₂ + c₃ * star c₃)) * (v l x * star (v l y)) = 0 := by
      have hrw (b c : Qubit) : gBlk h b c l y = star (star (gBlk h b c l y)) := (star_star _).symm
      rw [hrw (Q.row 0) 0, hrw (Q.row 1) 0, hrw (Q.row 0) 1, hrw (Q.row 1) 1,
        hCol00 l x, hCol00 l y, hCol10 l x, hCol10 l y, hCol01 l x, hCol01 l y,
        hCol11 l x, hCol11 l y] at hRead
      simp only [a, ← htxy] at hRead
      simp only [star_mul'] at hRead
      simp only [c₁, c₂, c₃, a, star_mul']
      linear_combination hRead
    have hpos : 0 < q 0 * (‖star Q.c00‖ ^ 2 + ‖c₁‖ ^ 2) +
        q 1 * (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2) := by
      have hr : 0 < ‖star Q.c00‖ := norm_pos_iff.mpr (star_ne_zero.mpr Q.c00_ne)
      exact add_pos_of_pos_of_nonneg
        (mul_pos hq0 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg ‖c₁‖)))
        (mul_nonneg hq1 (add_nonneg (sq_nonneg ‖c₂‖) (sq_nonneg ‖c₃‖)))
    have hNorm (x : ℂ) : x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [hNorm, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hFact
    exact star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_left
      (Complex.ofReal_ne_zero.mpr hpos.ne'))).resolve_left hvx)
  have hij' : i ≠ j := fun e => hij (e ▸ hDiag j)
  have hkj' : k ≠ j := fun e => hkj (e ▸ hDiag j)
  have hGij := mul_ne_zero hγ hij
  have hGkj := mul_ne_zero hγ hkj
  obtain ⟨l, hl⟩ : ∃ l : M, v l j ≠ 0 := by
    by_contra! hn
    have he := congrFun (congrFun Q.hV j) j
    change (Vᴴ * V) j j = (1 : CMatrix M M) j j at he
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at he
    symm at he
    rw [Finset.sum_eq_zero (fun l _ => by change v l j * V l j = 0; rw [hn l, zero_mul])] at he
    exact one_ne_zero he
  have hNonzero (x : M) (hx : x ≠ j) (hGx : G x j ≠ 0) : v l x ≠ 0 := by
    intro h0
    have he := hVGe l x
    rw [h0, mul_zero, Matrix.mul_apply, Finset.sum_eq_single j] at he
    · exact (mul_ne_zero hGx hl) he
    · intro y _ hy
      change G x y * v l y = 0
      by_cases hxy : x = y
      · subst y; rw [h0, mul_zero]
      · by_cases hGxy : G x y = 0
        · rw [hGxy, zero_mul]
        · have htxy := hOpp x y hxy hGxy
          have htxj := hOpp x j hx hGx
          have htyj : t j = t y := neg_injective (htxj.symm.trans htxy)
          rw [hOnly l j y hy.symm htyj hl, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hGi : G i j ≠ 0 := hGedge i j hij' ▸ hGij
  have hGk : G k j ≠ 0 := hGedge k j hkj' ▸ hGkj
  have hi := hNonzero i hij' hGi
  have hk := hNonzero k hkj' hGk
  exact hk (hOnly l i k hik ((hOpp i j hij' hGi).trans (hOpp k j hkj' hGk).symm) hi)

private theorem hermitian_left_square_cancel
    {M : Type} [Fintype M] [DecidableEq M]
    (B X : CMatrix M M) (hB : Bᴴ = B) (h : B * (B * X) = 0) :
    B * X = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul, hB, Matrix.mul_assoc, h, Matrix.mul_zero]

private theorem hermitian_right_square_cancel
    {M : Type} [Fintype M] [DecidableEq M]
    (X B : CMatrix M M) (hB : Bᴴ = B) (h : (X * B) * B = 0) :
    X * B = 0 := by
  have he := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, hB, Matrix.conjTranspose_zero] at he
  have hn := hermitian_left_square_cancel B Xᴴ hB he
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hn

private theorem hermitian_sign_gram_pos
    {M : Type} [Fintype M] [DecidableEq M]
    (J X : CMatrix M M) (hJ : Jᴴ = J) (hJ2 : J * J = 1) :
    (Xᴴ * (1 + J) * X).PosSemidef ∧ (Xᴴ * (1 - J) * X).PosSemidef := by
  have hPlus : (1 + J : CMatrix M M).PosSemidef := by
    have he : ((1 + J)ᴴ * (1 + J)) = (2 : ℂ) • (1 + J) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hJ, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hJ2]
      module
    have hP := (Matrix.posSemidef_conjTranspose_mul_self (1 + J)).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [he] at hP
    change ((((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • _)) : CMatrix M M).PosSemidef at hP
    rw [smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul] at hP
    exact hP
  have hMinus : (1 - J : CMatrix M M).PosSemidef := by
    have he : ((1 - J)ᴴ * (1 - J)) = (2 : ℂ) • (1 - J) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hJ, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hJ2]
      module
    have hP := (Matrix.posSemidef_conjTranspose_mul_self (1 - J)).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [he] at hP
    change ((((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • _)) : CMatrix M M).PosSemidef at hP
    rw [smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul] at hP
    exact hP
  exact ⟨by simpa only [Matrix.mul_assoc] using hPlus.conjTranspose_mul_mul_same X,
    by simpa only [Matrix.mul_assoc] using hMinus.conjTranspose_mul_mul_same X⟩

private theorem mixed_beta_even_equation_nonneg_balance
    {M : Type} [Fintype M] [DecidableEq M]
    (A B J : CMatrix M M) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hJ : Jᴴ = J) (hJ2 : J * J = 1) (hAn : A ≠ 0)
    (δ p q : ℝ) (hδ : 0 ≤ δ) (hp : 0 < p) (hq : 0 < q)
    (h : (δ : ℂ) • (J * (B * B) - B * J * B) +
      ((2 * p : ℝ) : ℂ) • (A * A) + (q : ℂ) • (J * (A * A) + A * J * A) = 0) :
    p = q := by
  let P := 1 + J
  have hPh : Pᴴ = P := by simp only [P, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hJ]
  have hPJ : P * J = P := by simp only [P, Matrix.add_mul, Matrix.one_mul, hJ2, add_comm]
  have h1 : P * (J * (B * B) - B * J * B) * P = (B * P)ᴴ * (1 - J) * (B * P) := by
    simp only [Matrix.conjTranspose_mul, hPh, hB, Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc P J, hPJ]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  have h2 : P * (A * A) * P = (A * P)ᴴ * (A * P) := by
    simp only [Matrix.conjTranspose_mul, hPh, hA, Matrix.mul_assoc]
  have h3 : P * (J * (A * A) + A * J * A) * P = (A * P)ᴴ * (1 + J) * (A * P) := by
    simp only [Matrix.conjTranspose_mul, hPh, hA, Matrix.mul_add, Matrix.add_mul]
    rw [← Matrix.mul_assoc P J, hPJ]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  have hc (s : ℂ) (X : CMatrix M M) : P * (s • X) * P = s • (P * X * P) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hs (X Y : CMatrix M M) : P * (X + Y) * P = P * X * P + P * Y * P := by
    rw [Matrix.mul_add P X Y, Matrix.add_mul (P * X) (P * Y) P]
  have he := congrArg (fun X : CMatrix M M => Matrix.trace (P * X * P)) h
  change Matrix.trace (P * (_ + _ + _) * P) = Matrix.trace (P * 0 * P) at he
  rw [hs, hs, hc, hc, hc, h1, h2, h3, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul] at he
  simp only [smul_eq_mul] at he
  have heR := congrArg Complex.re he
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at heR
  have hBpos := (Complex.nonneg_iff.mp
    (hermitian_sign_gram_pos J (B * P) hJ hJ2).2.trace_nonneg).1
  have hApos := (Complex.nonneg_iff.mp
    (hermitian_sign_gram_pos J (A * P) hJ hJ2).1.trace_nonneg).1
  have hSelf := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (A * P)).trace_nonneg
  have hn : (Matrix.trace ((A * P)ᴴ * (A * P))).re = 0 := by
    nlinarith [mul_nonneg hδ hBpos, mul_nonneg hq.le hApos]
  have hAP : A * P = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext hn hSelf.2.symm)
  have hPA : P * A = 0 := by
    simpa only [Matrix.conjTranspose_mul, hA, hPh, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hAP
  have hJA : J * A = -A := by
    simpa only [P, Matrix.add_mul, Matrix.one_mul, eq_neg_iff_add_eq_zero, add_comm] using hPA
  have hAJ : A * J = -A := by
    simpa only [P, Matrix.mul_add, Matrix.mul_one, eq_neg_iff_add_eq_zero, add_comm] using hAP
  have hInner : Matrix.trace (A * A * J) = -Matrix.trace (A * A) := by
    rw [Matrix.mul_assoc, hAJ, Matrix.mul_neg, Matrix.trace_neg]
  have hPart : Matrix.trace (J * (B * B) - B * J * B) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_cycle B J B, Matrix.trace_mul_comm (B * B) J, sub_self]
  have hMinus : Matrix.trace (J * (A * A) + A * J * A) = -2 * Matrix.trace (A * A) := by
    rw [Matrix.trace_add, Matrix.trace_mul_comm J (A * A), hInner, hAJ, Matrix.neg_mul, Matrix.trace_neg]
    ring
  have hT := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, hPart, hMinus,
    mul_zero, zero_add] at hT
  have hC : Matrix.trace (A * A) ≠ 0 := by
    intro h0
    exact hAn (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rwa [hA]))
  have hz : ((p : ℂ) - (q : ℂ)) * Matrix.trace (A * A) = 0 := by
    push_cast at hT
    linear_combination hT / 2
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hC))

set_option maxHeartbeats 900000 in
private theorem mixed_beta_even_equation_negative_balance
    {M : Type} [Fintype M] [DecidableEq M]
    (A B J : CMatrix M M) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hJ : Jᴴ = J) (hJ2 : J * J = 1) (hAn : A ≠ 0)
    (hAB : A * B = -(B * A)) (hAB2 : B * B = (4 : ℂ) • 1 - A * A)
    (δ p q : ℝ) (hδ : δ < 0) (hp : 0 < p) (hq : 0 < q)
    (h : (δ : ℂ) • (J * (B * B) - B * J * B) +
      ((2 * p : ℝ) : ℂ) • (A * A) + (q : ℂ) • (J * (A * A) + A * J * A) = 0) :
    p = q := by
  let C := A * A
  let D := A * J * A
  let L (X : CMatrix M M) := X * (B * B) - B * X * B
  let S := J * C - D
  let U := J * C + D
  change (δ : ℂ) • L J + ((2 * p : ℝ) : ℂ) • C + (q : ℂ) • U = 0 at h
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne
  have hCh : Cᴴ = C := by simp only [C, Matrix.conjTranspose_mul, hA]
  have hDh : Dᴴ = D := by simp only [D, Matrix.conjTranspose_mul, hA, hJ, Matrix.mul_assoc]
  have hBC : Commute B C := by
    show B * (A * A) = (A * A) * B
    rw [← Matrix.mul_assoc B A, show B * A = -(A * B) by rw [hAB, neg_neg],
      Matrix.neg_mul, Matrix.mul_assoc A B A, show B * A = -(A * B) by rw [hAB, neg_neg],
      Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  have hAC : Commute A C := by simp only [Commute, SemiconjBy, C, Matrix.mul_assoc]
  have hJC : Commute J C := by
    have hBB : B * B = (4 : ℂ) • 1 - C := hAB2
    have hForward := h
    change (δ : ℂ) • (J * (B * B) - B * J * B) + ((2 * p : ℝ) : ℂ) • C +
        (q : ℂ) • (J * C + D) = 0 at hForward
    have hAdj := congrArg (Matrix.conjTranspose : CMatrix M M → _) hForward
    have hTerm : (J * (B * B) - B * J * B)ᴴ = (B * B) * J - B * J * B := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hJ, hB, Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_zero,
      Complex.star_def, Complex.conj_ofReal, hTerm, hCh, hDh, Matrix.conjTranspose_mul, hJ] at hAdj
    rw [hBB] at hForward hAdj
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul] at hForward hAdj
    have he : ((q - δ : ℝ) : ℂ) • (J * C - C * J) = 0 := by
      have hz := sub_eq_zero.mpr (hForward.trans hAdj.symm)
      convert hz using 1
      push_cast
      module
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hδ.trans hq)).ne'))
  have hDC : Commute D C := (hAC.mul_left hJC).mul_left hAC
  have hJC2 : (J * C) * (J * C) = C * C := by
    calc
      _ = J * ((C * J) * C) := by simp only [Matrix.mul_assoc]
      _ = (J * J) * (C * C) := by rw [← hJC.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ2, one_mul]
  have hD2 : D * D = C * C := by
    calc
      _ = A * (J * (C * (J * A))) := by simp only [D, C, Matrix.mul_assoc]
      _ = A * (C * A) := by rw [← Matrix.mul_assoc C J, ← hJC.eq,
        ← Matrix.mul_assoc J (J * C), ← Matrix.mul_assoc J J C, hJ2, one_mul]
      _ = C * C := by rw [← hAC.eq]; simp only [C, Matrix.mul_assoc]
  have hAnti : S * U + U * S = 0 := by
    simp only [S, U, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, hJC2, hD2]
    abel
  have hLmul (X : CMatrix M M) : L (X * C) = L X * C := by
    change X * C * (B * B) - B * (X * C) * B = (X * (B * B) - B * X * B) * C
    have hBC2 := (hBC.mul_left hBC).symm.eq
    rw [Matrix.sub_mul, Matrix.mul_assoc X C (B * B), hBC2, ← Matrix.mul_assoc X (B * B) C]
    simp only [Matrix.mul_assoc, hBC.symm.eq]
  have hAconjL : A * L J * A = L D := by
    change A * (J * (B * B) - B * J * B) * A = D * (B * B) - B * D * B
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hBBA : (B * B) * A = A * (B * B) := by
      rw [hAB2, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        hAC.symm.eq]
    rw [Matrix.mul_assoc A (J * (B * B)), Matrix.mul_assoc J (B * B), hBBA]
    have he : A * (B * J * B) * A = B * D * B := by
      have hn : B * A = -(A * B) := by rw [hAB, neg_neg]
      calc
        _ = (A * B) * J * (B * A) := by simp only [Matrix.mul_assoc]
        _ = (-(B * A)) * J * (-(A * B)) := congrArg₂ (fun X Y => X * J * Y) hAB hn
        _ = _ := by simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, D, Matrix.mul_assoc]
    rw [he]
    simp only [D, Matrix.mul_assoc]
  have hAconjU : A * U * A = U * C := by
    change A * (J * C + D) * A = (J * C + D) * C
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc A (J * C),
      Matrix.mul_assoc J C A, hAC.symm.eq]
    have he : A * D * A = C * J * C := by simp only [D, C, Matrix.mul_assoc]
    rw [he, ← hJC.eq]
    simp only [D, Matrix.mul_assoc, add_comm]
  have hACa : A * C * A = C * C := by simp only [C, Matrix.mul_assoc]
  have hLeft := congrArg (fun X : CMatrix M M => A * X * A) h
  have hRight := congrArg (fun X : CMatrix M M => X * C) h
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hAconjL,
    hAconjU, hACa, Matrix.mul_zero, Matrix.zero_mul] at hLeft
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.zero_mul, ← hLmul J] at hRight
  have hLs : L S = 0 := by
    have he : (δ : ℂ) • L S = 0 := by
      calc
        _ = ((δ : ℂ) • L (J * C) + ((2 * p : ℝ) : ℂ) • (C * C) + (q : ℂ) • (U * C)) -
            ((δ : ℂ) • L D + ((2 * p : ℝ) : ℂ) • (C * C) + (q : ℂ) • (U * C)) := by
          simp only [L, S, Matrix.mul_sub, Matrix.sub_mul]
          module
        _ = 0 := by rw [hLeft, hRight, sub_self]
    exact (smul_eq_zero.mp he).resolve_left hδ'
  have hSh : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hCh, hJ, hDh, ← hJC.eq]
  have hSB : Commute S B := by
    have he : (S * B - B * S) * B = 0 := by
      simpa only [L, Matrix.sub_mul, Matrix.mul_assoc] using hLs
    have hc : B * (S * B - B * S) = 0 := by
      have hh := congrArg Matrix.conjTranspose he
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_zero,
        hSh, hB] at hh
      rw [← neg_sub, Matrix.mul_neg, neg_eq_zero] at hh
      exact hh
    have hs : Matrix.trace ((S * B - B * S)ᴴ * (S * B - B * S)) = 0 := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hSh, hB]
      rw [Matrix.sub_mul, Matrix.mul_assoc S B, hc, Matrix.mul_zero, sub_zero,
        Matrix.trace_mul_cycle B S, he, Matrix.zero_mul, Matrix.trace_zero]
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hs)
  have hSC : Commute S C := (hJC.mul_left (Commute.refl C)).sub_left hDC
  have hLu : L U = L (J * C) + L D := by
    simp only [L, U, Matrix.add_mul, Matrix.mul_add]
    abel
  have hPlus : (δ : ℂ) • L U + ((4 * p : ℝ) : ℂ) • (C * C) +
      ((2 * q : ℝ) : ℂ) • (U * C) = 0 := by
    calc
      _ = ((δ : ℂ) • L (J * C) + ((2 * p : ℝ) : ℂ) • (C * C) + (q : ℂ) • (U * C)) +
          ((δ : ℂ) • L D + ((2 * p : ℝ) : ℂ) • (C * C) + (q : ℂ) • (U * C)) := by
        rw [hLu, smul_add]
        push_cast
        module
      _ = 0 := by rw [hRight, hLeft, add_zero]
  have hSU : S * U = -(U * S) := eq_neg_of_add_eq_zero_left hAnti
  have hSL : S * L U = -(L U * S) := by
    change S * (U * (B * B) - B * U * B) = -((U * (B * B) - B * U * B) * S)
    have h1 : S * (U * (B * B)) = -((U * (B * B)) * S) := by
      rw [← Matrix.mul_assoc S U, hSU, Matrix.neg_mul, Matrix.mul_assoc U S,
        (hSB.mul_right hSB).eq, ← Matrix.mul_assoc]
    have h2 : S * (B * U * B) = -(B * U * B * S) := by
      calc
        _ = B * (S * U) * B := by
          calc
            _ = (S * B) * U * B := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hSB.eq]; simp only [Matrix.mul_assoc]
        _ = -(B * U * (S * B)) := by
          simp only [hSU, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = _ := by rw [hSB.eq, ← Matrix.mul_assoc]
    rw [Matrix.mul_sub S, Matrix.sub_mul _ _ S, h1, h2, neg_sub]
    abel
  have hSCC : S * (C * C) = (C * C) * S := (hSC.mul_right hSC).eq
  have hSUC : S * (U * C) = -((U * C) * S) := by
    rw [← Matrix.mul_assoc S U, hSU, Matrix.neg_mul, Matrix.mul_assoc U S,
      hSC.eq, ← Matrix.mul_assoc]
  have hSC2 : S * (C * C) = 0 := by
    have he := congrArg (fun X : CMatrix M M => S * X + X * S) hPlus
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSL, hSUC,
      hSCC, Matrix.mul_zero, Matrix.zero_mul, add_zero] at he
    have hn : ((8 * p : ℝ) : ℂ) • (S * (C * C)) = 0 := by
      rw [hSCC]
      calc
        _ = _ := by push_cast; module
        _ = 0 := he
    exact (smul_eq_zero.mp hn).resolve_left
      (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) hp).ne')
  have hSC0 : S * C = 0 := hermitian_right_square_cancel S C hCh (by
    rwa [Matrix.mul_assoc])
  have hDCC : D * C = J * (C * C) := by
    change (J * C - D) * C = 0 at hSC0
    rwa [Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc, eq_comm] at hSC0
  have hUC : U * C = (2 : ℂ) • (J * (C * C)) := by
    simp only [U, Matrix.add_mul, Matrix.mul_assoc J C C, hDCC, two_smul]
  have hReduced : (δ : ℂ) • (L J * C) +
      ((2 * p : ℝ) : ℂ) • (C * C) + ((2 * q : ℝ) : ℂ) • (J * (C * C)) = 0 := by
    have he := hRight
    rw [hLmul J, hUC, smul_smul] at he
    convert he using 1
    push_cast
    module
  let F := J * (B * B) + B * J * B
  have hJBB : Commute J (B * B) := by
    show J * (B * B) = (B * B) * J
    rw [hAB2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hJC.eq]
  have hLB : L J * B = -(B * L J) := by
    change (J * (B * B) - B * J * B) * B = -(B * (J * (B * B) - B * J * B))
    have he : B * (B * J * B) = (J * (B * B)) * B := by
      calc
        _ = (B * B) * J * B := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hJBB.eq]
    rw [Matrix.sub_mul, Matrix.mul_sub, he, neg_sub]
    simp only [Matrix.mul_assoc]
  have hFL : F * L J + L J * F = 0 := by
    have e1 : (J * (B * B)) * (J * (B * B)) = (B * B) * (B * B) := by
      calc
        _ = J * (((B * B) * J) * (B * B)) := by simp only [Matrix.mul_assoc]
        _ = (J * J) * ((B * B) * (B * B)) := by rw [← hJBB.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ2, one_mul]
    have e2 : (B * J * B) * (B * J * B) = (B * B) * (B * B) := by
      calc
        _ = B * (J * (((B * B) * J) * B)) := by simp only [Matrix.mul_assoc]
        _ = B * ((J * J) * ((B * B) * B)) := by rw [← hJBB.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ2, one_mul]; simp only [Matrix.mul_assoc]
    simp only [F, L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, e1, e2]
    abel
  have hLC : Commute (L J) C := (hJC.mul_left (hBC.mul_left hBC)).sub_left
    ((hBC.mul_left hJC).mul_left hBC)
  have hF : ((2 * p : ℝ) : ℂ) • (C * C * (B * B)) +
      (q : ℂ) • (F * (C * C)) = 0 := by
    let CC := C * C
    let BB := B * B
    have hCB2 : Commute CC B := hBC.symm.mul_left hBC.symm
    have hCCBB : Commute CC BB := hCB2.mul_right hCB2
    have hCancel : (L J * C) * BB + B * (L J * C) * B = 0 := by
      have h' : B * (L J * C) * B = -((L J * C) * BB) := by
        rw [← Matrix.mul_assoc B (L J) C, ← neg_eq_iff_eq_neg.mpr hLB, Matrix.neg_mul, Matrix.neg_mul]
        simp only [BB, Matrix.mul_assoc, hBC.eq]
      rw [h', add_neg_cancel]
    have hQB : B * CC * B = CC * BB := by rw [← hCB2.eq, Matrix.mul_assoc]
    have hJQ : (J * CC) * BB + B * (J * CC) * B = F * CC := by
      have h₁ : (J * CC) * BB = (J * BB) * CC := by
        rw [Matrix.mul_assoc, hCCBB.eq, ← Matrix.mul_assoc]
      have h₂ : B * (J * CC) * B = (B * J * B) * CC := by
        calc
          _ = (B * J) * (CC * B) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hCB2.eq, ← Matrix.mul_assoc]
      rw [h₁, h₂]
      exact (Matrix.add_mul (J * BB) (B * J * B) CC).symm
    let R := (δ : ℂ) • (L J * C) + ((2 * p : ℝ) : ℂ) • CC + ((2 * q : ℝ) : ℂ) • (J * CC)
    have hR : R = 0 := hReduced
    have he : ((2 * p : ℝ) : ℂ) • (CC * BB) + (q : ℂ) • (F * CC) =
        (1 / 2 : ℂ) • (R * BB + B * R * B) := by
      simp only [R, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hQB]
      have hc := congrArg (fun X : CMatrix M M => (δ : ℂ) • X) hCancel
      have hj := congrArg (fun X : CMatrix M M => ((2 * q : ℝ) : ℂ) • X) hJQ
      simp only [smul_add, smul_zero] at hc hj
      push_cast at hj ⊢
      linear_combination (norm := module) - ((1 / 2 : ℂ) • (hc + hj))
    change ((2 * p : ℝ) : ℂ) • (CC * BB) + (q : ℂ) • (F * CC) = 0
    rw [he, hR, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero]
  have hLCC : (L J) * (C * C) = (C * C) * (L J) := (hLC.mul_right hLC).eq
  have hCL : (C * C) * (L J) = 0 := by
    have he := congrArg (fun X : CMatrix M M => L J * X + X * L J) hF
    have e1 : L J * (C * C * (B * B)) = (C * C * (B * B)) * L J := by
      rw [← Matrix.mul_assoc (L J) (C * C), hLCC, Matrix.mul_assoc,
        ← Matrix.mul_assoc (L J) B B, hLB, Matrix.neg_mul, Matrix.mul_assoc B (L J) B,
        hLB]
      simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have e2 : L J * (F * (C * C)) = -((F * (C * C)) * L J) := by
      rw [← Matrix.mul_assoc (L J) F, eq_neg_of_add_eq_zero_right hFL, Matrix.neg_mul,
        Matrix.mul_assoc F (L J), hLCC, ← Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e1, e2,
      Matrix.mul_zero, Matrix.zero_mul, add_zero] at he
    have hB2L : (C * C * (B * B)) * L J = 0 := by
      have h4p : ((4 * p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) hp).ne'
      apply (smul_eq_zero.mp (_ : ((4 * p : ℝ) : ℂ) • ((C * C * (B * B)) * L J) = 0)).resolve_left h4p
      convert he using 1
      push_cast
      module
    have hGB : B * ((C * C) * L J) = 0 := hermitian_left_square_cancel B _ hB (by
      calc
        _ = ((B * B) * (C * C)) * L J := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [((hBC.mul_right hBC).mul_left (hBC.mul_right hBC)).eq]; exact hB2L)
    have hFactor : (C * C) * L J = B * ((C * C) * (B * J - J * B)) := by
      rw [show L J = B * (B * J - J * B) by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc B B J, ← hJBB.eq, ← Matrix.mul_assoc B J B]]
      rw [← Matrix.mul_assoc, ← (hBC.mul_right hBC).eq, Matrix.mul_assoc]
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [hFactor, Matrix.conjTranspose_mul, hB, Matrix.mul_assoc, ← hFactor, hGB, Matrix.mul_zero]
  have hFinal : ((p : ℂ) • (1 : CMatrix M M) + (q : ℂ) • J) * (C * (C * C)) = 0 := by
    have he := congrArg (fun X : CMatrix M M => X * C) hReduced
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.zero_mul, Matrix.mul_assoc] at he
    rw [hLCC, hCL, smul_zero, zero_add] at he
    have hh : (2 : ℂ) • (((p : ℂ) • (1 : CMatrix M M) + (q : ℂ) • J) * (C * (C * C))) = 0 := by
      convert he using 1
      simp only [Matrix.add_mul, Matrix.smul_mul, one_mul, smul_add, smul_smul]
      push_cast
      module
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hCube : C * (C * C) ≠ 0 := by
    intro hz
    have hC2 : C * C = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_mul, hCh, Matrix.mul_assoc, hz, Matrix.mul_zero]
    have hC0 : C = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (hCh.symm ▸ hC2)
    exact hAn (Matrix.conjTranspose_mul_self_eq_zero.mp (hA.symm ▸ hC0))
  have hCoeff : (p : ℂ) * (p : ℂ) - (q : ℂ) * (q : ℂ) = 0 := by
    have he := congrArg (fun X : CMatrix M M => ((p : ℂ) • (1 : CMatrix M M) - (q : ℂ) • J) * X) hFinal
    dsimp only at he
    rw [← Matrix.mul_assoc, Matrix.mul_zero] at he
    have hf : ((p : ℂ) • (1 : CMatrix M M) - (q : ℂ) • J) *
        ((p : ℂ) • (1 : CMatrix M M) + (q : ℂ) • J) =
        ((p : ℂ) * (p : ℂ) - (q : ℂ) * (q : ℂ)) • 1 := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        mul_one, hJ2]
      module
    rw [hf, Matrix.smul_mul, one_mul] at he
    exact (smul_eq_zero.mp he).resolve_right hCube
  have he : p * p = q * q := by exact_mod_cast sub_eq_zero.mp hCoeff
  nlinarith

set_option maxHeartbeats 800000 in
private theorem mixed_beta_cross_forces_balance
    {M : Type} [Fintype M] [DecidableEq M]
    (H G K D : CMatrix M M)
    (f : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (hG' : G = Matrix.diagonal f + γ • H)
    (hG : Gᴴ = G) (hGs : G * G = 1) (hK : Kᴴ = K) (hD : Dᴴ = D)
    (hKsq : K * K = 1) (hDsq : D * D = 1) (hKD : Commute K D)
    (t : M → ℂ) (ht : K * G * K = Matrix.diagonal t)
    (hAn : G - K * G * K ≠ 0)
    (a b c d : ℝ) (hp : 0 < a + b) (hq : 0 < c + d)
    (ε : ℂ) (hε : ε * ε = 1)
    (hP : let T := K * G * K
      InStrictB2L H ((ε * (a : ℂ)) • (G * K) - (ε * (b : ℂ)) • (T * K) -
        (c : ℂ) • (D * G) + (d : ℂ) • (D * T))) :
    a + b = c + d := by
  let T := K * G * K
  let A := G - T
  let B := G + T
  let C := A * A
  let J := ε • (K * D)
  let p := a + b
  let q := c + d
  let δ := d - c
  let P := (ε * (a : ℂ)) • (G * K) - (ε * (b : ℂ)) • (T * K) -
    (c : ℂ) • (D * G) + (d : ℂ) • (D * T)
  let R := K * P * K
  have hKT : K * T = G * K := by simp only [T, ← Matrix.mul_assoc, hKsq, one_mul]
  have hTK : T * K = K * G := by simp only [T, Matrix.mul_assoc, hKsq, mul_one]
  have hKAK : K * A * K = -A := by
    change K * (G - T) * K = -(G - T)
    rw [Matrix.mul_sub, Matrix.sub_mul, hKT, Matrix.mul_assoc G K K, hKsq, mul_one, neg_sub]
  have hKA : K * A = -(A * K) := by
    rw [show K * A = K * G - K * T by exact Matrix.mul_sub _ _ _, hKT, ← hTK,
      show A * K = G * K - T * K by exact Matrix.sub_mul _ _ _, neg_sub]
  have hKB : Commute K B := by
    change K * (G + T) = (G + T) * K
    rw [Matrix.mul_add, Matrix.add_mul, hKT, ← hTK, add_comm]
  have hKC : Commute K C := by
    change K * (A * A) = (A * A) * K
    rw [← Matrix.mul_assoc K A, hKA, Matrix.neg_mul, Matrix.mul_assoc A K A, hKA,
      Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  have hTg : T * T = 1 := by
    have hc (X Y : CMatrix M M) : (K * X * K) * (K * Y * K) = K * (X * Y) * K := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc K K, hKsq, one_mul]
    change (K * G * K) * (K * G * K) = 1
    rw [hc, hGs, Matrix.mul_one, hKsq]
  have hTh : Tᴴ = T := by simp only [T, Matrix.conjTranspose_mul, hG, hK, Matrix.mul_assoc]
  have hAh : Aᴴ = A := by simp only [A, Matrix.conjTranspose_sub, hG, hTh]
  have hBh : Bᴴ = B := by simp only [B, Matrix.conjTranspose_add, hG, hTh]
  have hAB : A * B = -(B * A) := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hGs, hTg]
    abel
  have hAB2 : B * B = (4 : ℂ) • 1 - A * A := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hGs, hTg]
    module
  have hJh : Jᴴ = J := by
    simp only [J, Matrix.conjTranspose_smul, involution_sign_real ε hε, Matrix.conjTranspose_mul, hK, hD, hKD.eq]
  have hJ2 : J * J = 1 := by
    have he : (K * D) * (K * D) = 1 := by
      calc
        _ = K * ((D * K) * D) := by simp only [Matrix.mul_assoc]
        _ = (K * K) * (D * D) := by rw [← hKD.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hKsq, hDsq, one_mul]
    change (ε • (K * D)) * (ε • (K * D)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, hε, one_smul]
  have hConj (X Y : CMatrix M M) :
      K * (X * Y) * K = (K * X * K) * (K * Y * K) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc K K, hKsq, one_mul]
  have hKGK : K * G * K = T := rfl
  have hKTK : K * T * K = G := by rw [hKT, Matrix.mul_assoc, hKsq, mul_one]
  have hKDK : K * D * K = D := by rw [hKD.eq, Matrix.mul_assoc, hKsq, mul_one]
  have hKKK : K * K * K = K := by rw [hKsq, one_mul]
  have hComm : (P * T - T * P) + (R * G - G * R) = 0 := by
    obtain ⟨u, z, hu⟩ := shadow_shifted_form H P f γ hγ hP
    rw [← hG'] at hu
    have hCommDiag : Matrix.diagonal u * T = T * Matrix.diagonal u := by
      rw [show T = Matrix.diagonal t from ht, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    have hPT : P * T - T * P = z • (G * T - T * G) := by
      rw [hu, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hCommDiag]
      module
    have hTwist : K * (P * T - T * P) * K = R * G - G * R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hConj P T, hConj T P, hKTK]
    rw [← hTwist, hPT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hConj G T, hConj T G, hKGK, hKTK, ← neg_sub (G * T) (T * G), smul_neg, add_neg_cancel]
  have hR : R = (ε * (a : ℂ)) • (T * K) - (ε * (b : ℂ)) • (G * K) -
      (c : ℂ) • (D * T) + (d : ℂ) • (D * G) := by
    simp only [R, P, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hConj, hKGK, hKTK, hKKK, hKDK]
  have hPlus : P + R = (ε * ((a : ℂ) - b)) • (B * K) + (δ : ℂ) • (D * B) := by
    rw [hR]
    simp only [P, B, Matrix.add_mul, Matrix.mul_add, δ, Complex.ofReal_sub]
    module
  have hMinus : P - R = (ε * (p : ℂ)) • (A * K) - (q : ℂ) • (D * A) := by
    rw [hR]
    simp only [P, A, Matrix.sub_mul, Matrix.mul_sub, p, q, Complex.ofReal_add]
    module
  have hExpand : (P + R) * B - B * (P + R) - ((P - R) * A - A * (P - R)) =
      (2 : ℂ) • ((P * T - T * P) + (R * G - G * R)) := by
    simp only [B, A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    module
  rw [hPlus, hMinus, hComm, smul_zero] at hExpand
  have hBKB : (B * K) * B = B * (B * K) := by rw [Matrix.mul_assoc B K B, hKB.eq]
  have hAKA : (A * K) * A = -(A * (A * K)) := by rw [Matrix.mul_assoc A K A, hKA, Matrix.mul_neg]
  have hRaw : (δ : ℂ) • (D * (B * B) - B * D * B) + (2 * ε * (p : ℂ)) • (C * K) +
      (q : ℂ) • (D * C - A * D * A) = 0 := by
    simp only [C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hBKB, hAKA, Matrix.mul_assoc] at hExpand ⊢
    convert hExpand using 1
    module
  have hEven : (δ : ℂ) • (J * (B * B) - B * J * B) + ((2 * p : ℝ) : ℂ) • C +
      (q : ℂ) • (J * C + A * J * A) = 0 := by
    have he := congrArg (fun X : CMatrix M M => ε • (K * X)) hRaw
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_zero,
      smul_add, smul_sub, smul_smul, smul_zero] at he
    have hKCK : K * (C * K) = C := by
      rw [← Matrix.mul_assoc K C, hKC.eq, Matrix.mul_assoc, hKsq, mul_one]
    have hKADA : K * (A * D * A) = -(A * (K * D) * A) := by
      simp only [← Matrix.mul_assoc, hKA, Matrix.neg_mul]
    have hKBDB : K * (B * D * B) = B * (K * D) * B := by
      simp only [← Matrix.mul_assoc, hKB.eq]
    rw [hKCK, hKADA, hKBDB, smul_neg, sub_neg_eq_add] at he
    have hc : ε * (2 * ε * (p : ℂ)) = ((2 * p : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * (p : ℂ)) * hε
    rw [hc] at he
    simp only [J, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
      Matrix.mul_assoc] at he ⊢
    convert he using 1
    module
  by_cases hδ : 0 ≤ δ
  · exact mixed_beta_even_equation_nonneg_balance A B J hAh hBh hJh hJ2 hAn δ p q hδ hp hq hEven
  · exact mixed_beta_even_equation_negative_balance A B J hAh hBh hJh hJ2 hAn hAB hAB2
      δ p q (lt_of_not_ge hδ) hp hq hEven

private theorem mixed_beta_pair_first_marginal_balance
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG' : G = Matrix.diagonal d + γ • H) (hG : Gᴴ = G) (hGs : G * G = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hp : 0 < w (0, 0) + w (0, 1)) (hq : 0 < w (1, 0) + w (1, 1))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : MixedBetaInvolutionBlocks G g) (Q : MixedBetaInvolutionBlocks G h) :
    w (0, 0) + w (0, 1) = w (1, 0) + w (1, 1) := by
  let Tg := F.K * G * F.K
  let T := Q.K * G * Q.K
  let D := Q.Vᴴ * Tg * Q.V
  let z := F.crossWeight
  obtain ⟨t, ht⟩ := Q.hTdiag
  have hTne : G ≠ T := by
    intro he
    apply hNe
    ext i j
    by_cases hij : i = j
    · subst j
      exact hDiag i
    · have hv := congrFun (congrFun (hG'.symm.trans (he.trans ht)) i) j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply,
        smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hγ
  obtain ⟨h0, h1⟩ := mixed_beta_column_grams G g F
  obtain ⟨hDh, hDsq, hKD⟩ := mixed_beta_diagonal_transport G hG hGs g h F Q
  have hz : z ≠ 0 := F.crossWeight_ne
  have hForm (j : Qubit) :
      (w (0, j) : ℂ) • ((gBlk g (F.row 0) 0)ᴴ * gBlk g (F.row 1) 0) +
        (w (1, j) : ℂ) • ((gBlk g (F.row 0) 1)ᴴ * gBlk g (F.row 1) 1) =
          z • ((w (0, j) : ℂ) • G - (w (1, j) : ℂ) • Tg) := by
    rw [h0, h1]
    change (w (0, j) : ℂ) • (z • G) + (w (1, j) : ℂ) • ((-z) • Tg) = _
    module
  obtain ⟨hP, _, _⟩ := mixed_beta_readouts ctx H G hDiag hNe hKern w hω hG hGs
    g h hg hh Q Tg (F.row 0) (F.row 1) (fun j => w (0, j)) (fun j => w (1, j)) z hz hForm hKD
  exact mixed_beta_cross_forces_balance H G Q.K D d γ hγ hG' hG hGs Q.hK hDh
    Q.hKsq hDsq hKD t ht (sub_ne_zero.mpr hTne)
    (w (0, 0)) (w (0, 1)) (w (1, 0)) (w (1, 1)) hp hq Q.ε Q.hε hP

/-- In the complex involutive-block form, the cross-matter probes in both
site orders force the active and passive input columns to carry equal
total weight on each site. -/
theorem ctx_mixed_beta_involution_pair_forces_balanced_marginals
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H G : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG' : G = Matrix.diagonal d + γ • H) (hG : Gᴴ = G) (hGs : G * G = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hp : ∀ i : Qubit, 0 < w (i, 0) + w (i, 1))
    (hq : ∀ j : Qubit, 0 < w (0, j) + w (1, j))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : MixedBetaInvolutionBlocks G g) (Q : MixedBetaInvolutionBlocks G h) :
    w (0, 0) + w (0, 1) = w (1, 0) + w (1, 1) ∧
      w (0, 0) + w (1, 0) = w (0, 1) + w (1, 1) := by
  refine ⟨mixed_beta_pair_first_marginal_balance ctx H G hDiag hNe d γ hγ hG' hG hGs
    hKern w hω (hp 0) (hp 1) g h hg hh F Q, ?_⟩
  let w' : Path → ℝ := fun p => w (p.2, p.1)
  have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change ctx.ω.matrix (q, p) (s, r) = _
    rw [hω]
    simp [w', Matrix.diagonal_apply, and_comm]
  exact mixed_beta_pair_first_marginal_balance ctx.swap H G hDiag hNe d γ hγ hG' hG hGs
    (swap_strict_kernel ctx H hKern) w' hω' (hq 0) (hq 1) h g hh hg Q F

/-- A mixed beta pair with involutive mediator blocks is incompatible with the strict shadow law on a
connected graph with a two-edge path and a balanced, invertible diagonal weight table. The diagonal
population probe also covers unequal block norms. -/
private theorem ctx_mixed_beta_involution_pair_false_of_balanced_marginals
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hHerm : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (i j k : Qubit × B) (hik : i ≠ k) (hij : H i j ≠ 0) (hkj : H k j ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hG : (Matrix.diagonal d + γ • H)ᴴ = Matrix.diagonal d + γ • H)
    (hGsq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hw : ∀ p, 0 ≤ w p) (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hbalA : w (0, 0) + w (0, 1) = w (1, 0) + w (1, 1))
    (hbalB : w (0, 0) + w (1, 0) = w (0, 1) + w (1, 1))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) g)
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h) :
    False := by
  let G := Matrix.diagonal d + γ • H
  let Tg := F.K * G * F.K
  let T := Q.K * G * Q.K
  let D := Q.Vᴴ * Tg * Q.V
  let z := F.crossWeight
  have hNe : H ≠ 0 := fun e => hij (by rw [e]; rfl)
  have hEdge (p q : Qubit × B) (h : H p q ≠ 0) : p ≠ q ∧ G p q ≠ 0 := by
    have hpq : p ≠ q := fun e => h (e ▸ hDiag q)
    exact ⟨hpq, by simpa only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq,
      Matrix.smul_apply, smul_eq_mul, zero_add] using mul_ne_zero hγ h⟩
  obtain ⟨hij', hGij⟩ := hEdge i j hij
  have hOff : ∃ p q, p ≠ q ∧ G p q ≠ 0 := ⟨i, j, hij', hGij⟩
  have hTne : G ≠ T := by
    obtain ⟨t, ht⟩ := Q.hTdiag
    change T = Matrix.diagonal t at ht
    intro e
    exact hGij (by rw [e, ht, Matrix.diagonal_apply_ne _ hij'])
  have hp : ∀ a : Qubit, 0 < w (a, 0) + w (a, 1) := by
    intro a
    by_contra! hna
    have h0 : w (a, 0) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    have h1 : w (a, 1) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    fin_cases a
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (0, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (1, 0) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  have hq : ∀ b : Qubit, 0 < w (0, b) + w (1, b) := by
    intro b
    by_contra! hnb
    have h0 : w (0, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    have h1 : w (1, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    fin_cases b
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (1, 0) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (0, 1) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  have h11 : w (1, 1) = w (0, 0) := by linarith
  have h10 : w (1, 0) = w (0, 1) := by linarith
  let a := (w (0, 0) : ℂ)
  let b := (w (0, 1) : ℂ)
  have hdet : a * a - b * b ≠ 0 := by
    rw [h11, h10] at hDet
    dsimp only [a, b]
    exact_mod_cast hDet
  have hab : a ≠ b := fun e => hdet (by rw [e, sub_self])
  obtain ⟨h0, h1⟩ := mixed_beta_column_grams G g F
  obtain ⟨hDh, hDsq, hKD⟩ := mixed_beta_diagonal_transport G hG hGsq g h F Q
  have hz : z ≠ 0 := F.crossWeight_ne
  have hForm (j : Qubit) :
      (w (0, j) : ℂ) • ((gBlk g (F.row 0) 0)ᴴ * gBlk g (F.row 1) 0) +
        (w (1, j) : ℂ) • ((gBlk g (F.row 0) 1)ᴴ * gBlk g (F.row 1) 1) =
          z • ((w (0, j) : ℂ) • G - (w (1, j) : ℂ) • Tg) := by
    rw [h0, h1]
    change (w (0, j) : ℂ) • (z • G) + (w (1, j) : ℂ) • ((-z) • Tg) = _
    module
  obtain ⟨hP, hR0, hR1⟩ := mixed_beta_readouts ctx H G hDiag hNe hKern w hω hG hGsq
    g h hg hh Q Tg (F.row 0) (F.row 1) (fun j => w (0, j)) (fun j => w (1, j)) z hz hForm hKD
  obtain ⟨t, ht⟩ := Q.hTdiag
  have hZero := (mixed_beta_cross_trace_bound H G Q.K D d γ hγ rfl hG Q.hK hDh
    Q.hKsq hDsq hKD t ht (sub_ne_zero.mpr hTne)
    (w (0, 0)) (w (0, 1)) (w (1, 0)) (w (1, 1)) (hp 1) Q.ε Q.hε hP).2 hbalA
  have hD : D = -(Q.ε • Q.K) :=
    beta_balanced_diagonal_sign H hHerm hConn d γ hγ hG hGsq Q.K D Q.hK hDh Q.hKsq Q.ε a b
      Q.hε hab hTne hZero t ht (by simpa only [h11, h10] using hP)
  let r := (Q.r : ℂ) * (Q.r : ℂ)
  let s := (Q.s : ℂ) * (Q.s : ℂ)
  have hr : r ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.hr) (Complex.ofReal_ne_zero.mpr Q.hr)
  have hs : s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.hs) (Complex.ofReal_ne_zero.mpr Q.hs)
  have hrs : r + s ≠ 0 := by
    have he : 0 < Q.r * Q.r + Q.s * Q.s :=
      add_pos_of_pos_of_nonneg (mul_self_pos.mpr Q.hr) (mul_self_nonneg Q.s)
    dsimp only [r, s]
    exact_mod_cast he.ne'
  have hε : Q.ε ≠ 0 := by
    have he := Q.hε
    intro h0
    simp [h0] at he
  let q := w (0, 0) + w (1, 0)
  have hMarg (x y : Qubit) :
      matterMarginalB ctx.ω.matrix x y = if x = y then (q : ℂ) else 0 := by
    simp only [matterMarginalB, hω, Matrix.diagonal_apply, Prod.mk.injEq, true_and]
    by_cases he : x = y
    · subst y
      simp only [↓reduceIte, Fin.sum_univ_two]
      fin_cases x
      · simp [q, Complex.ofReal_add]
      · have hf : ((w (0, 0) + w (1, 0) : ℝ) : ℂ) =
            (w (0, 1) : ℂ) + (w (1, 1) : ℂ) := by exact_mod_cast hbalB
        exact hf.symm
    · simp [he]
  have hST : InStrictB2L H (((1 / 2 : ℂ) • (G * Q.K + Q.K * G)) * T) := by
    by_cases hHalf : r = s
    · have he : (Q.s : ℂ) * (Q.s : ℂ) = (Q.r : ℂ) * (Q.r : ℂ) := hHalf.symm
      exact equal_beta_blocks_extract_symmetric_product H G Q.K D hGsq Q.hKsq
        r Q.ε a b hr hε hdet hD (by simpa only [h10, h11, he] using hR0)
          (by simpa only [h10, h11, he] using hR1)
    · have hPop := mixed_beta_population_sign ctx H G hHerm hDiag hNe hKern
        hG hGsq q (hq 0).ne' hMarg h hh Q
      have hRows := unequal_beta_blocks_row_sum H G Q.K D hGsq Q.hKsq r s Q.ε a b hε hD
        (by simpa only [h10, h11] using hR0) (by simpa only [h10, h11] using hR1)
      obtain ⟨v, hv⟩ := Q.hTdiag
      exact beta_population_and_row_sum_extract_symmetric_product H d γ hγ G Q.K rfl hGsq Q.hKsq
        v hv r s (2 * (r * a + s * b)) ((r - s) * (b - a)) hs hrs
        (mul_ne_zero (sub_ne_zero.mpr hHalf) (sub_ne_zero.mpr hab.symm)) hPop hRows
  obtain ⟨u, hu⟩ := symmetric_product_in_shadow_scalar H hConn d γ hγ G Q.K rfl
    hGsq Q.hKsq hOff Q.hTdiag hST
  exact scalar_beta_product_population_path_false ctx H G hHerm hDiag i j k hik hij hkj
    d γ hγ rfl hG hGsq hKern (fun _ => q) (hq 0) (hq 0).le hMarg h hh Q u hu

/-- A complex mixed beta pair with involutive mediator blocks is incompatible with the strict shadow law on a
connected graph with a two-edge path and an invertible diagonal weight table. The diagonal
population probe also covers unequal block norms. -/
theorem ctx_mixed_beta_involution_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hHerm : H.IsHermitian)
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
    (F : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) g)
    (Q : MixedBetaInvolutionBlocks (Matrix.diagonal d + γ • H) h) :
    False := by
  have hNe : H ≠ 0 := fun e => hij (by rw [e]; rfl)
  have hp : ∀ a : Qubit, 0 < w (a, 0) + w (a, 1) := by
    intro a
    by_contra! hna
    have h0 : w (a, 0) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    have h1 : w (a, 1) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    fin_cases a
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (0, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (1, 0) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  have hq : ∀ b : Qubit, 0 < w (0, b) + w (1, b) := by
    intro b
    by_contra! hnb
    have h0 : w (0, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    have h1 : w (1, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    fin_cases b
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (1, 0) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (0, 1) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  obtain ⟨hbalA, hbalB⟩ := ctx_mixed_beta_involution_pair_forces_balanced_marginals ctx H
    (Matrix.diagonal d + γ • H) hDiag hNe d γ hγ rfl hG hGsq hKern w hω hp hq g h hg hh F Q
  exact ctx_mixed_beta_involution_pair_false_of_balanced_marginals ctx H hHerm hDiag hConn
    i j k hik hij hkj d γ hγ hG hGsq hKern w hω hw hDet hbalA hbalB g h hg hh F Q

/-- A real mixed-beta pair is incompatible with the strict shadow law on a
connected graph with a two-edge path and an invertible diagonal weight table. The diagonal
population probe also covers unequal block norms. -/
theorem ctx_symmetric_mixed_beta_pair_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : Hᵀ = H) (hHerm : H.IsHermitian)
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
    (F : SymmetricMixedBetaBlocks (Matrix.diagonal d + γ • H) g)
    (Q : SymmetricMixedBetaBlocks (Matrix.diagonal d + γ • H) h) :
    False := by
  let G := Matrix.diagonal d + γ • H
  have hNe : H ≠ 0 := fun e => hij (by rw [e]; rfl)
  have hGs : Gᵀ = G := symmetric_of_inStrictB2L hH ⟨d, γ, rfl⟩
  have hEdge (p q : Qubit × B) (h : H p q ≠ 0) : p ≠ q ∧ G p q ≠ 0 := by
    have hpq : p ≠ q := fun e => h (e ▸ hDiag q)
    exact ⟨hpq, by simpa only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq,
      Matrix.smul_apply, smul_eq_mul, zero_add] using mul_ne_zero hγ h⟩
  obtain ⟨hij', hGij⟩ := hEdge i j hij
  have hOff : ∃ p q, p ≠ q ∧ G p q ≠ 0 := ⟨i, j, hij', hGij⟩
  have hp : ∀ a : Qubit, 0 < w (a, 0) + w (a, 1) := by
    intro a
    by_contra! hna
    have h0 : w (a, 0) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    have h1 : w (a, 1) = 0 := by linarith [hw (a, 0), hw (a, 1)]
    fin_cases a
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (0, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (1, 0) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  have hq : ∀ b : Qubit, 0 < w (0, b) + w (1, b) := by
    intro b
    by_contra! hnb
    have h0 : w (0, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    have h1 : w (1, b) = 0 := by linarith [hw (0, b), hw (1, b)]
    fin_cases b
    · have he0 : w (0, 0) = 0 := h0
      have he1 : w (1, 0) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
    · have he0 : w (0, 1) = 0 := h0
      have he1 : w (1, 1) = 0 := h1
      exact hDet (by rw [he0, he1]; simp)
  obtain ⟨hbalA, hbalB⟩ := ctx_symmetric_mixed_beta_pair_forces_balanced_marginals ctx H G hH
    hDiag hNe hKern w hω hp hq hG hGs hGsq hOff g h hg hh F Q
  exact ctx_mixed_beta_involution_pair_false_of_balanced_marginals ctx H hHerm hDiag hConn
    i j k hik hij hkj d γ hγ hG hGsq hKern w hω hw hDet hbalA hbalB g h hg hh
    F.toInvolution Q.toInvolution

set_option maxHeartbeats 900000 in
private theorem alpha_diagonal_grams
    {M : Type} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGsq : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : IsShiftedAlphaWitness G g) :
    ∃ r : Qubit,
      (gBlk g r 0)ᴴ * gBlk g r 0 = invSectorP G 0 ∧
      (gBlk g r 1)ᴴ * gBlk g r 1 = invSectorP G 1 := by
  obtain ⟨_, F, hIP, hp, hm, _, hW⟩ := hg
  have hOther : ∃ r s : Qubit, r ≠ s ∧ F.u0p s = 0 := by
    rcases mul_eq_zero.mp hp with he | he
    · exact ⟨1, 0, by decide, he⟩
    · exact ⟨0, 1, by decide, he⟩
  obtain ⟨r, s, hrs, hps⟩ := hOther
  have hpUnit : star (F.u0p r) * F.u0p r = 1 := by
    have he := F.hu0p
    fin_cases r <;> fin_cases s <;> simp_all [vecIP, Fin.sum_univ_two]
  have hmr : F.u0m r = 0 := by
    by_contra hne
    have hms : F.u0m s = 0 := by
      fin_cases r <;> fin_cases s <;> simp_all
    have hmUnit : star (F.u0m r) * F.u0m r = 1 := by
      have he := F.hu0m
      fin_cases r <;> fin_cases s <;> simp_all [vecIP, Fin.sum_univ_two]
    have hpNorm : ‖F.u0p r‖ = 1 := by
      have he := congrArg norm hpUnit
      simp only [norm_mul, norm_star, norm_one] at he
      nlinarith [norm_nonneg (F.u0p r)]
    have hmNorm : ‖F.u0m r‖ = 1 := by
      have he := congrArg norm hmUnit
      simp only [norm_mul, norm_star, norm_one] at he
      nlinarith [norm_nonneg (F.u0m r)]
    have he : vecIP F.u0p F.u0m = star (F.u0p r) * F.u0m r := by
      fin_cases r <;> fin_cases s <;> simp_all [vecIP, Fin.sum_univ_two]
    rw [he, norm_mul, norm_star, hpNorm, hmNorm, one_mul] at hIP
    exact (lt_irrefl _ hIP)
  have hmUnit : star (F.u0m s) * F.u0m s = 1 := by
    have he := F.hu0m
    fin_cases r <;> fin_cases s <;> simp_all [vecIP, Fin.sum_univ_two]
  have hpOrth : orthQubitVec F.u0p r = 0 := by
    fin_cases r <;> fin_cases s <;> simp_all [orthQubitVec]
  have hmOrth : star (orthQubitVec F.u0m r) * orthQubitVec F.u0m r = 1 := by
    have he : star (orthQubitVec F.u0m r) * orthQubitVec F.u0m r =
        F.u0m s * star (F.u0m s) := by
      fin_cases r <;> fin_cases s <;> simp_all [orthQubitVec]
    rw [he, mul_comm, hmUnit]
  obtain ⟨h0, h1⟩ := activeSliceFormGen_col_grams G hG hGsq g F r r
  rw [hpUnit, hmr, star_zero, mul_zero, one_smul, zero_smul, add_zero] at h0
  rw [hpOrth, star_zero, mul_zero, hmOrth, zero_smul, zero_add, one_smul,
    hW 1, Matrix.mul_assoc, F.hW_l, mul_one] at h1
  exact ⟨r, h0, h1⟩

/-- A monomial alpha readout and a mixed beta gate with involutive blocks
cannot coexist when they share the same connected mediator axis. -/
theorem ctx_aligned_alpha_mixed_beta_involution_false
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
    (F : IsShiftedAlphaWitness (Matrix.diagonal d + γ • H) g)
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
  obtain ⟨r, h0, h1⟩ := alpha_diagonal_grams G hG hGsq g F
  let x (b : Qubit) := (w (0, b) : ℂ) - (w (1, b) : ℂ)
  let y (b : Qubit) := -((w (0, b) : ℂ) + (w (1, b) : ℂ))
  have hSource (b : Qubit) :
      (w (0, b) : ℂ) • ((gBlk g r 0)ᴴ * gBlk g r 0) +
        (w (1, b) : ℂ) • ((gBlk g r 1)ᴴ * gBlk g r 1) =
        (1 / 2 : ℂ) • (x b • G - y b • (1 : CMatrix M M)) := by
    rw [h0, h1]
    simp only [invSectorP, smul_add, smul_sub, smul_smul, x, y]
    push_cast
    module
  have hKD : Commute K (Q.Vᴴ * (1 : CMatrix M M) * Q.V) := by
    rw [mul_one, Q.hV]
    exact Commute.one_right _
  obtain ⟨hP, _, _⟩ := mixed_beta_readouts ctx H G hDiag hNe hKern w hω hG hGsq g h hg hh
    Q 1 r r x y (1 / 2) (by norm_num) hSource hKD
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
    have e0 : w (0, 0) = w (1, 0) := by exact_mod_cast h0
    have e1 : w (0, 1) = w (1, 1) := by exact_mod_cast h1
    exact hDet (by rw [e0, e1]; ring)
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
    by_contra hv
    have he := ((hSK.mul_right hSG).mul_right hSK).eq
    change S * T = T * S at he
    rw [huv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, mul_one] at he
    have hGT := add_left_cancel he
    have hComm : G * T = T * G := by
      have hz : v • (G * T - T * G) = 0 := by rw [smul_sub, hGT, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hv)
    obtain ⟨z, hz⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn d γ hγ t (by
      rw [← ht]
      exact hComm.symm)
    have htScalar : T = z • (1 : CMatrix M M) := by rw [ht]; ext m n; by_cases e : m = n <;> simp [e, hz]
    have he := congrArg (fun A : CMatrix M M => K * A * K) htScalar
    have hKK (A : CMatrix M M) : K * (K * A) = A := by rw [← Matrix.mul_assoc, Q.hKsq, one_mul]
    have hEq : G = z • (1 : CMatrix M M) := by
      simpa only [T, Matrix.mul_assoc, hKK, show K * K = 1 from Q.hKsq, mul_one,
        Matrix.mul_smul, Matrix.smul_mul] using he
    exact hGij (by rw [hEq, Matrix.smul_apply, Matrix.one_apply_ne hij', smul_zero])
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

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish
