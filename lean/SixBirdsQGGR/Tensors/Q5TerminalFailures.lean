import SixBirdsQGGR.Tensors.Q5SelectedTerminalCut
import SixBirdsQGGR.Tensors.Q5ZeroLabel

/-! Strict original minimizing-wedge failures for all 252 nonbridge proper
regions at the declared table point zero. The full defect formula is retained;
exact rational serialization of its values is a separate data obligation. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

theorem terminal_zero_gram_re (S : Finset (Fin 8)) :
    (((openTerminalWedge S (complexAmplitude 0))ᴴ*openTerminalWedge S (complexAmplitude 0)) 0 0).re=
      (3 : ℝ)^S.card*maskProbability S 0 0 := by
  rw [terminal_wedge_curve_gram]
  simp only [Matrix.smul_apply,Matrix.transpose_apply,mask_curve_diagonal_entry,Complex.smul_re,
    smul_eq_mul,Complex.ofReal_re]

theorem terminal_small_wedge_not_isometry (S : Finset (Fin 8)) (hne : S≠∅) (hsmall : S.card ≤ 4) :
    ¬IsEncoding (openTerminalWedge S (complexAmplitude 0)) := by
  intro he
  have hh := congrArg Complex.re (congrFun (congrFun he 0) 0)
  rw [terminal_zero_gram_re] at hh
  have hb := small_side_zero_probability_nonflat S hne hsmall
  simp only [Matrix.one_apply_eq,Complex.one_re] at hh
  linarith

theorem terminal_small_full_defect_pos (S : Finset (Fin 8)) (hne : S≠∅) (hsmall : S.card ≤ 4) :
    0 < frobeniusSq ((openTerminalWedge S (complexAmplitude 0))ᴴ*openTerminalWedge S (complexAmplitude 0)-1) :=
  (gram_defect_pos_iff _).mpr (terminal_small_wedge_not_isometry S hne hsmall)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem selectedTerminalSide_nonempty (A : Finset (Fin 8)) (hne : A≠∅) (hproper : A≠Finset.univ) :
    selectedTerminalSide A≠∅ := by
  have hc : ∀ A : Finset (Fin 8),A≠∅ → A≠Finset.univ → selectedTerminalSide A≠∅ := by decide
  exact hc A hne hproper

theorem selected_wedge_not_isometry (A : Finset (Fin 8)) (hne : A≠∅) (hproper : A≠Finset.univ) :
    ¬IsEncoding (openTerminalWedge (selectedTerminalSide A) (complexAmplitude 0)) :=
  terminal_small_wedge_not_isometry _ (selectedTerminalSide_nonempty A hne hproper)
    (selectedTerminalSide_card A).2

theorem selected_full_defect_strict (A : Finset (Fin 8)) (hne : A≠∅) (hproper : A≠Finset.univ) :
    0 < ((3 : ℝ)^(Graph.boundarySize A))^2*matrixPurity (regionalState (maskRegion A) 0).marginalRight.matrix-
      (3 : ℝ)^(Graph.boundarySize A) := by
  rw [← selected_cut_full_defect]
  exact (gram_defect_pos_iff _).mpr (selected_wedge_not_isometry A hne hproper)

theorem nonbridge_minimizing_wedge_failure (A : Finset (Fin 8)) (hne : A≠∅) (hproper : A≠Finset.univ)
    (hL : A≠Graph.leftBridge) (hR : A≠Graph.rightBridge) :
    Graph.actualCost A (fun _ => chosenBulk A) (fun e => vonNeumannEntropy (Curve.state 0 e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity 0) ∧
      IsEncoding (1 : CMatrix (MaskCoordinates (selectedTerminalSide A)) (MaskCoordinates (selectedTerminalSide A))) ∧
      ¬IsEncoding (openTerminalWedge (selectedTerminalSide A) (complexAmplitude 0)) := by
  exact ⟨chosen_terminal_cut_minimizes A hL hR 0 (by norm_num),terminal_identity_isometry _,
    selected_wedge_not_isometry A hne hproper⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem nonbridge_proper_mask_count :
    (Finset.univ.filter (fun A : Finset (Fin 8) => A≠∅ ∧ A≠Finset.univ ∧
      A≠Graph.leftBridge ∧ A≠Graph.rightBridge)).card=252 := by decide

end SixBirdsQGGR.Q5
