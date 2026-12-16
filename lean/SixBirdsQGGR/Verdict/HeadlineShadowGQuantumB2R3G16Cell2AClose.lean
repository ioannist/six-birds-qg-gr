import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell2AStruct
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Close

/-!
# Whole-Cell Closure for `G16_C2A_EQ_NONI2` (`V2.V.ROWS.Q.3.G16`, `FINITE_PARTITION_SHRUNK`: 2 → 1)

This strictly additive child module imports `HeadlineShadowGQuantumB2R3G16Cell2AStruct` and
frozen `HeadlineShadowGQuantumB2R3G16Cell1Close` with ZERO edits to any frozen upstream Lean
file and ZERO extra axioms, discharging 100% of whole cell `G16_C2A_EQ_NONI2`
(`G16Cell3_EqB_NonI2 ctx'`) across arbitrary finite bus `B`, arbitrary literal word `word'`
(`localCircuit word' = ctx'.T`), arbitrary equal-weight 2-vertex components, and arbitrary
isolated spectators (including Bob letters that split on isolated spectators):

- `tiltedWordState_of_eq_on_D`: active-support congruence lifting any `TiltedWordState` across
  two whole operators agreeing on `Wproj (compSet H hH c)`.
- `r3_g16_eqNonI2_whole_cell_false`: combines `r3_g16_eqNonI2_reducedB_spectral_decomp`,
  `r3_g16_eqNonI2_word_bob_eigenbasis_dichotomy`, `r3_g16_eqNonI2_bob_equal_edge_sign`,
  `localLiftB_monoOfActiveLocal_eq_on_active`, and the frozen Cell-1 `TiltedWordState`
  Theorem A / Theorem B step engine into a single reverse-prefix word induction, returning
  `False` through `r3_ge3_g16A_terminal_no_four_label_transport`.
- Top-level exports:
  - `SixBirdsQGGR.Verdict.g16_cell2a_eq_noni2_close`: exact `hC2A_EqNonI2` callback of
    `g16_2cells_remaining` / `g16_3cell_partition` with ZERO unpaid callbacks.
  - `SixBirdsQGGR.Verdict.g16_1cell_remaining`: direct wiring into `g16_2cells_remaining`,
    shrinking open cells of frozen partition `G16_BOB_SLICE_SPECTRAL_3CELL_V2` from `2` to `1`
    (`["G16_C2A_EQ_NONI2", "G16_C2B_EQ_I2"] → ["G16_C2B_EQ_I2"]`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell2ADev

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
open HeadlineShadowGQuantumB2R3G16Cell1Close G16Cell1Dev

open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private e3Vec from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private tiltedWordState_init wproj_left_mul_of_move tiltedWordState_step_bob_branch1
  tiltedWordState_step_bob_branch2 tiltedWordState_step_alice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

omit [Nonempty B] in
/-- **Active-Support Congruence for `TiltedWordState`:**
If `W₂ * Wproj (compSet H hH c) = W₁ * Wproj (compSet H hH c)`, any `TiltedWordState` for `W₁`
transports identically to `W₂` with unchanged `(K₁, K₂, U_B, swapped, ε₁, ε₂)`. -/
private def tiltedWordState_of_eq_on_D
    (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) (r0 : M) (κ₀ : ℝ)
    {σ : QMat} (sp : TiltedBSpectral σ) {W₁ W₂ : WMat} {S : Finset M}
    (st : TiltedWordState H hH c r0 κ₀ sp W₁ S)
    (hEq : W₂ * Wproj (compSet H hH c) = W₁ * Wproj (compSet H hH c)) :
    TiltedWordState H hH c r0 κ₀ sp W₂ S where
  hGood := st.hGood
  hMove := by
    set D := compSet H hH c
    have hP_herm : (Wproj D)ᴴ = Wproj D := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext x y; by_cases hxy : x = y <;> simp [mediatorSupportProj, hxy, eq_comm]
    have hP_sq : Wproj D * Wproj D = Wproj D := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj_mul_self]
    calc W₂ * Wproj D * W₂ᴴ
        = (W₂ * Wproj D) * (W₂ * Wproj D)ᴴ := by
            simp only [Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj D) (Wproj D), hP_sq]
      _ = (W₁ * Wproj D) * (W₁ * Wproj D)ᴴ := by rw [hEq]
      _ = W₁ * Wproj D * W₁ᴴ := by
            simp only [Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj D) (Wproj D), hP_sq]
      _ = Wproj S := st.hMove
  K₁ := st.K₁
  K₂ := st.K₂
  U_B := st.U_B
  hK₁_L := st.hK₁_L
  hK₂_L := st.hK₂_L
  hUB_L := st.hUB_L
  hDecomp := hEq.trans st.hDecomp
  hK₁_move := st.hK₁_move
  hK₂_move := st.hK₂_move
  swapped := st.swapped
  ε₁ := st.ε₁
  ε₂ := st.ε₂
  hε₁ := st.hε₁
  hε₂ := st.hε₂
  hZ_conj := st.hZ_conj
  hH_conj := st.hH_conj
  hMode := st.hMode

/-- **Whole-Cell Discharge of `G16_C2A_EQ_NONI2` (`False`):** -/
theorem r3_g16_eqNonI2_whole_cell_false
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
    (hEqNonI2 : G16Cell3_EqB_NonI2 ctx) :
    False := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH c
  have hSqW := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr2 c hc r0 hr0 g hg hG
  dsimp only at hSqW
  set κ₀ : ℝ := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK e3Vec / 2
  have hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := hSqW
  obtain ⟨sp, hS12_ne, hS12_00, hS12_11⟩ :=
    r3_g16_eqNonI2_reducedB_spectral_decomp ctx hSlice hr3 hEqNonI2
  have hDich := r3_g16_eqNonI2_word_bob_eigenbasis_dichotomy ctx H hH hDiag hNe hKern hSlice hr3
    c hc g hg hG word hWord hEqNonI2 sp
  have hCircMem (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) : localCircuit w ∈ ctx.G := by
    induction w with
    | nil => simpa [localCircuit] using ctx.hG_one
    | cons l tail ih =>
      simp only [localCircuit]
      exact ctx.hG_mul _ (ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))) _ (hw l (List.mem_cons_self ..))
  -- Active-support congruence for a Bob step `(localLiftB b * W) * Wproj D = (localLiftB b_m * W) * Wproj D`:
  have hBobEqD (W : WMat) (hW : W ∈ ctx.G) (S : Finset M) (st : TiltedWordState H hH c r0 κ₀ sp W S)
      (b b_m : Gate) (spec : TiltedBobActiveSpec H sp b_m)
      (hb_m_eq : b_m = monoOfActiveLocal spec.π spec.V)
      (hColsAct : ∀ i, Active H i → LocalColumn b i (spec.π i) (spec.V i)) :
      (localLiftB b * W) * Wproj (compSet H hH c) = (localLiftB b_m * W) * Wproj (compSet H hH c) := by
    have hS_act : ∀ i ∈ S, Active H i :=
      r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr2 g hg hG (largeWeight H hH c r0) st.hGood
    have hB_eq : localLiftB b * Wproj S = localLiftB b_m * Wproj S := by
      rw [hb_m_eq]
      exact localLiftB_monoOfActiveLocal_eq_on_active H b spec.π spec.V hColsAct S hS_act
    have hW_S := wproj_left_mul_of_move W (ctx.hG_unit W hW).1 (compSet H hH c) S st.hMove
    calc (localLiftB b * W) * Wproj (compSet H hH c)
        = localLiftB b * (Wproj S * (W * Wproj (compSet H hH c))) := by
            rw [Matrix.mul_assoc, hW_S]
      _ = (localLiftB b * Wproj S) * (W * Wproj (compSet H hH c)) := by simp only [Matrix.mul_assoc]
      _ = (localLiftB b_m * Wproj S) * (W * Wproj (compSet H hH c)) := by rw [hB_eq]
      _ = (localLiftB b_m * W) * Wproj (compSet H hH c) := by
            rw [Matrix.mul_assoc, hW_S, ← Matrix.mul_assoc]
  -- Induct on `word` via `List.reverseRecOn`:
  have hFinal : ∃ (S : Finset M), Good4 H hH (largeWeight H hH c r0) S ∧
      ctx.T * Wproj (compSet H hH c) * ctx.Tᴴ = Wproj S := by
    rcases hDich with hBranch1 | hBranch2
    · -- BRANCH 1: all Bob letters in `word` are phase-uniform on `Active H` (`K₁ = K₂`)!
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
            obtain ⟨b_m, spec, hb_m_eq, hColsAct, hUnif⟩ := hBranch1 b hl_mem
            obtain ⟨S', st'_m, hK'_m⟩ := tiltedWordState_step_bob_branch1 ctx H hH hDiag hNe hKern hSlice hr2
              c r0 κ₀ g hg hG sp (localCircuit u) hWu S st hKeq b_m spec hUnif
            exact ⟨S', tiltedWordState_of_eq_on_D H hH c r0 κ₀ sp st'_m
              (hBobEqD (localCircuit u) hWu S st b b_m spec hb_m_eq hColsAct), hK'_m⟩
      obtain ⟨S, st, _⟩ := hInd word (fun _ h => h)
      exact ⟨S, st.hGood, by simpa only [hT] using st.hMove⟩
    · -- BRANCH 2: all Bob letters in `word` permute `{P₁, P₂}` on `Active H`!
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
            obtain ⟨b_m, spec, hb_m_eq, hColsAct, hPermUb⟩ := hBranch2 b hl_mem
            have hSameSign := (r3_g16_eqNonI2_bob_equal_edge_sign ctx H hH hDiag hNe hKern hSlice hr3
              c hc g b hg (hWord _ hl_mem) hG word hWord hT hEqNonI2 sp hS12_ne hS12_00 hS12_11
              b_m spec hb_m_eq hColsAct).1
            obtain ⟨S', st'_m, hPerm'_m⟩ := tiltedWordState_step_bob_branch2 ctx H hH hDiag hNe hKern hSlice hr2
              c r0 κ₀ g hg hG sp (localCircuit u) hWu S st hPermUB b_m spec hSameSign hPermUb
            exact ⟨S', tiltedWordState_of_eq_on_D H hH c r0 κ₀ sp st'_m
              (hBobEqD (localCircuit u) hWu S st b b_m spec hb_m_eq hColsAct), hPerm'_m⟩
      obtain ⟨S, st, _⟩ := hInd word (fun _ h => h)
      exact ⟨S, st.hGood, by simpa only [hT] using st.hMove⟩
  obtain ⟨S, hGood, hMove⟩ := hFinal
  have hCard : S.card ≤ 4 := by
    have h4 := r3_g16_good4_card_eq_four ctx H hH hDiag hNe hKern hSlice hr2 g hg hG (largeWeight H hH c r0) hGood
    omega
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr2 c hc g hg hG S hCard hMove

end SixBirdsQGGR.Verdict.G16Cell2ADev

namespace SixBirdsQGGR.Verdict

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16FinitePartition
open HeadlineShadowGQuantumB2R3G16ThreeCellPartition
open G16Cell2ADev

/-- **Whole-Cell Return for `G16_C2A_EQ_NONI2` (`hC2A_EqNonI2` callback of `g16_2cells_remaining`):** -/
theorem g16_cell2a_eq_noni2_close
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
    (hEqNonI2' : G16Cell3_EqB_NonI2 ctx') :
    False :=
  r3_g16_eqNonI2_whole_cell_false ctx' H hH hDiag hNe hKern' hSlice' hr3' c hc g hg' hG' word' hWord' hT' hEqNonI2'

/-- **1-Cell Remaining Return for `V2.V.ROWS.Q.3.G16` (Shrinking Frozen 3-Cell Partition to 1 Cell):** -/
theorem g16_1cell_remaining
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
  g16_2cells_remaining m ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG word hWord hT
    (g16_cell2a_eq_noni2_close H hH hDiag hNe c hc g) hC2B_EqI2

end SixBirdsQGGR.Verdict
