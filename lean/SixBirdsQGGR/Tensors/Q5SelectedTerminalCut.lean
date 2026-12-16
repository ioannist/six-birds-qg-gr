import SixBirdsQGGR.Tensors.Q5TerminalWedges
import SixBirdsQGGR.Tensors.Q5ComplementPurity

/-! The actual chosen minimizing terminal cut for every nonbridge region,
with both orientations and the original region's purity in its full defect.
The smaller-side convention chooses all-false at the 68 balanced ties. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

def chosenBulk (A : Finset (Fin 8)) : Bool := decide (4 < A.card)
def selectedTerminalSide (A : Finset (Fin 8)) : Finset (Fin 8) := terminalSide A (chosenBulk A)

theorem selectedTerminalSide_eq (A : Finset (Fin 8)) :
    selectedTerminalSide A=if A.card ≤ 4 then A else Aᶜ := by
  by_cases hA : A.card ≤ 4
  · simp [selectedTerminalSide,terminalSide,chosenBulk,hA,show ¬4 < A.card from by omega]
  · simp [selectedTerminalSide,terminalSide,chosenBulk,hA,show 4 < A.card from by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem selectedTerminalSide_card (A : Finset (Fin 8)) :
    (selectedTerminalSide A).card=Graph.boundarySize A ∧ (selectedTerminalSide A).card ≤ 4 := by
  have hc : ∀ A : Finset (Fin 8),
      (selectedTerminalSide A).card=Graph.boundarySize A ∧ (selectedTerminalSide A).card ≤ 4 := by decide
  exact hc A

theorem chosen_terminal_cut_minimizes (A : Finset (Fin 8)) (hL : A≠Graph.leftBridge)
    (hR : A≠Graph.rightBridge) (t : ℝ) (ht : |t| < 1) :
    Graph.actualCost A (fun _ => chosenBulk A) (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) := by
  rw [unit_minimizing_iff t ht A,expectedMinimizing,if_neg hL,if_neg hR]
  by_cases hA : A.card ≤ 4
  · left
    refine ⟨?_,hA⟩
    funext i
    fin_cases i <;> simp [chosenBulk,show ¬4 < A.card from by omega,Graph.canonicalBits]
  · right
    refine ⟨?_,by omega⟩
    funext i
    fin_cases i <;> simp [chosenBulk,show 4 < A.card from by omega,Graph.canonicalBits]

theorem selected_side_purity (A : Finset (Fin 8)) (t : ℝ) :
    matrixPurity (regionalState (maskRegion (selectedTerminalSide A)) t).marginalRight.matrix=
      matrixPurity (regionalState (maskRegion A) t).marginalRight.matrix := by
  by_cases hA : A.card ≤ 4
  · rw [show selectedTerminalSide A=A from by rw [selectedTerminalSide_eq,if_pos hA]]
  · rw [show selectedTerminalSide A=Aᶜ from by rw [selectedTerminalSide_eq,if_neg hA]]
    exact (actual_complement_purity A t).symm

theorem selected_cut_actual_bond (A : Finset (Fin 8)) (t : ℝ)
    (a b : MaskCoordinates (selectedTerminalSide A)) :
    actualTerminalCutBond A (chosenBulk A) t (terminalCutLabelEquiv A (chosenBulk A) a)
      (terminalCutLabelEquiv A (chosenBulk A) b)=boundaryCutBond (selectedTerminalSide A) t a b :=
  actual_terminal_bond_return A (chosenBulk A) t a b

theorem selected_cut_full_defect (A : Finset (Fin 8)) (t : ℝ) :
    frobeniusSq ((openTerminalWedge (selectedTerminalSide A) (complexAmplitude t))ᴴ*
      openTerminalWedge (selectedTerminalSide A) (complexAmplitude t)-1)=
      ((3 : ℝ)^(Graph.boundarySize A))^2*matrixPurity (regionalState (maskRegion A) t).marginalRight.matrix-
        (3 : ℝ)^(Graph.boundarySize A) := by
  rw [terminal_wedge_frobenius_defect,selected_side_purity,(selectedTerminalSide_card A).1]

end SixBirdsQGGR.Q5
