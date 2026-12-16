import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CompleteClose

/-! Four-label terminal transport through Bob letters with a common matter factor. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FullLeafClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll

open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private whole_siteA_transport whole_siteB_transport monomial_support_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "Wproj" => fun S : Finset M =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

omit [Nonempty B] in
private theorem conjugate_alice_by_common_bob (a b : Gate) (π : M ≃ M) (U : QMat) (f : M → ℂ)
    (hU : Uᴴ * U = 1)
    (hCols : ∀ p j q i, b (p,j) (q,i) = if j = π i then U p q * f i else 0) :
    ∃ a' : Gate, (localLiftB b)ᴴ * localLiftA a * localLiftB b = localLiftA a' := by
  let P : CMatrix M M := fun j i => if j = π i then f i else 0
  let p : Gate := (1 : QMat) ⊗ₖ P
  let R : WMat := ((1 : QMat) ⊗ₖ U) ⊗ₖ (1 : CMatrix M M)
  have hb : b = U ⊗ₖ P := by
    ext ⟨x,j⟩ ⟨y,i⟩
    simp only [hCols, Matrix.kroneckerMap_apply, P, mul_ite, mul_zero]
  have hFactor : localLiftB b = R * localLiftA p := by
    rw [hb, localLiftB_kronecker]
    simp only [R, p, localLiftA_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hR : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one]
  refine ⟨pᴴ * a * p, ?_⟩
  rw [hFactor, Matrix.conjTranspose_mul]
  calc
    _ = (localLiftA p)ᴴ * (Rᴴ * (localLiftA a * R)) * localLiftA p := by
      simp only [Matrix.mul_assoc]
    _ = (localLiftA p)ᴴ * localLiftA a * localLiftA p := by
      rw [show localLiftA a * R = R * localLiftA a from localLiftA_comm_siteB a U,
        ← Matrix.mul_assoc Rᴴ R, hR, Matrix.one_mul]
    _ = _ := by
      simp only [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftA_mul]

private theorem factor_word_of_common_bob (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → ∃ (π : M ≃ M) (U : QMat) (f : M → ℂ),
      Uᴴ * U = 1 ∧ ∀ p j q i, b (p,j) (q,i) = if j = π i then U p q * f i else 0) :
    ∃ (L : WMat) (a : Gate), localLiftA a ∈ ctx.G ∧
      localCircuit word = L * localLiftA a ∧
      ∀ S : Finset M, ∃ T : Finset M, T.card = S.card ∧ L * Wproj S * Lᴴ = Wproj T := by
  induction word with
  | nil =>
    refine ⟨1, 1, ?_, ?_, fun S => ⟨S, rfl, by simp⟩⟩
    · simpa only [localLiftA_one] using ctx.hG_one
    · simp [localCircuit, localLiftA_one]
  | cons l word ih =>
    obtain ⟨L, a, ha, he, hMove⟩ := ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk))
      (fun b hb => hBob b (List.mem_cons_of_mem _ hb))
    have hl := hWord l (List.mem_cons_self ..)
    cases l with
    | siteA x =>
      change localLiftA x ∈ ctx.G at hl
      refine ⟨L, a * x, ?_, ?_, hMove⟩
      · rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ ha _ hl
      · change localCircuit word * localLiftA x = L * localLiftA (a * x)
        rw [he, ← HeadlineShadowGQFTExclusion.localLiftA_mul, Matrix.mul_assoc]
    | siteB b =>
      change localLiftB b ∈ ctx.G at hl
      obtain ⟨π, U, f, hU, hCols⟩ := hBob b (List.mem_cons_self ..)
      obtain ⟨a', hConj⟩ := conjugate_alice_by_common_bob a b π U f hU hCols
      have ha' : localLiftA a' ∈ ctx.G := by
        rw [← hConj]
        exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hl) _ ha) _ hl
      have hUnit := (ctx.hG_unit _ hl).2
      have hComm : localLiftA a * localLiftB b = localLiftB b * localLiftA a' := by
        rw [← hConj]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (localLiftB b) (localLiftB b)ᴴ,
          hUnit, Matrix.one_mul]
      refine ⟨L * localLiftB b, a', ha', ?_, ?_⟩
      · change localCircuit word * localLiftB b = (L * localLiftB b) * localLiftA a'
        rw [he, Matrix.mul_assoc, hComm, ← Matrix.mul_assoc]
      · intro S
        have hbUnit := localLiftA_unitary_right b
          (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hl)).2
        have hbMove := whole_siteB_transport b S (S.map π.toEmbedding)
          (monomial_support_transport b hbUnit π (fun i => f i • U)
            (by simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using hCols) S)
        obtain ⟨T, hCard, hL⟩ := hMove (S.map π.toEmbedding)
        refine ⟨T, hCard.trans (Finset.card_map _), ?_⟩
        calc
          _ = L * (localLiftB b * Wproj S * (localLiftB b)ᴴ) * Lᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [hbMove, hL]

/-- Bob may permute any number of matching components if each letter uses a
common Bob-site unitary up to a scalar at each mediator label. Conjugation keeps the
reordered Alice word admitted, so the four-label terminal obstruction applies. -/
theorem r3_g16_terminal_false_of_common_bob_factors (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → ∃ (π : M ≃ M) (U : QMat) (f : M → ℂ),
      Uᴴ * U = 1 ∧ ∀ p j q i, b (p,j) (q,i) = if j = π i then U p q * f i else 0) : False := by
  obtain ⟨L, a, ha, he, hL⟩ := factor_word_of_common_bob ctx word hWord hBob
  obtain ⟨S, hS, hA⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
    hSlice hr c hc g a hg ha hG
  obtain ⟨T, hT, hMove⟩ := hL S
  have hA' := whole_siteA_transport a (compSet H hH c) S hA
  apply r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG T (hT.trans hS).le
  rw [← hTerminal, he]
  calc
    _ = L * (localLiftA a * Wproj (compSet H hH c) * (localLiftA a)ᴴ) * Lᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hA', hMove]

/-- Native threshold exclusion in the arbitrary-edge common-factor subcase. -/
theorem quantum_strict_b2_r3_g16_not_gie_of_common_bob_factors (m : Model)
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → ∃ (π : M ≃ M) (U : QMat) (f : M → ℂ),
      Uᴴ * U = 1 ∧ ∀ p j q i, b (p,j) (q,i) = if j = π i then U p q * f i else 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_terminal_false_of_common_bob_factors ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG word hWord hTerminal hBob).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FullLeafClose
