import SixBirdsQGGR.Tensors.Q5PurityTable
import SixBirdsQGGR.Tensors.Q5BridgeEdges

/-! Each exact left/right defect field equals the full Frobenius defect of
the original wedges of a declared actual minimizing cut. Bridge rows use
their three nonflat edges; all other rows use the chosen terminal cut. -/
noncomputable section
open scoped BigOperators Matrix
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5

def tableCutBits (A : Finset (Fin 8)) : Fin 5 → Bool :=
  if A=Graph.leftBridge then bridgeBits false else if A=Graph.rightBridge then bridgeBits true
  else fun _ => chosenBulk A

theorem table_cut_actual_minimizes (A : Finset (Fin 8)) (t : ℝ) (ht : |t| < 1) :
    Graph.actualCost A (tableCutBits A) (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region A) (quantumCapacity t) := by
  by_cases hL : A=Graph.leftBridge
  · subst A
    rw [tableCutBits,if_pos rfl]
    exact actual_bridge_cut_minimizes false t ht
  · by_cases hR : A=Graph.rightBridge
    · subst A
      rw [tableCutBits,if_neg hL,if_pos rfl]
      exact actual_bridge_cut_minimizes true t ht
    · rw [tableCutBits,if_neg hL,if_neg hR]
      exact chosen_terminal_cut_minimizes A hL hR t ht

def actualLeftDefect (A : Finset (Fin 8)) : ℝ :=
  if A=Graph.leftBridge then frobeniusSq ((bridgeLeftWedge false)ᴴ*bridgeLeftWedge false-1)
  else if A=Graph.rightBridge then frobeniusSq ((bridgeLeftWedge true)ᴴ*bridgeLeftWedge true-1)
  else if A.card ≤ 4 then
    frobeniusSq (((1 : CMatrix (MaskCoordinates A) (MaskCoordinates A))ᴴ*1)-1)
  else frobeniusSq ((physicalReverseWedge A (complexAmplitude 0))ᴴ*physicalReverseWedge A (complexAmplitude 0)-1)

def actualRightDefect (A : Finset (Fin 8)) : ℝ :=
  if A=Graph.leftBridge then frobeniusSq ((bridgeRightWedge false)ᴴ*bridgeRightWedge false-1)
  else if A=Graph.rightBridge then frobeniusSq ((bridgeRightWedge true)ᴴ*bridgeRightWedge true-1)
  else if A.card ≤ 4 then
    frobeniusSq ((openTerminalWedge A (complexAmplitude 0))ᴴ*openTerminalWedge A (complexAmplitude 0)-1)
  else frobeniusSq (((1 : CMatrix (MaskCoordinates Aᶜ) (MaskCoordinates Aᶜ))ᴴ*1)-1)

theorem actual_bridge_defects (opposite : Bool) :
    actualLeftDefect (bridgeTerminals opposite)=0 ∧ actualRightDefect (bridgeTerminals opposite)=0 := by
  cases opposite
  · simp only [bridgeTerminals,Bool.false_eq_true,if_false,actualLeftDefect,actualRightDefect,if_pos rfl]
    exact ⟨bridge_left_defect_zero false,bridge_right_defect_zero false⟩
  · have hRL : Graph.rightBridge≠Graph.leftBridge := by decide
    simp only [bridgeTerminals,if_true,actualLeftDefect,actualRightDefect,if_neg hRL,if_pos rfl]
    exact ⟨bridge_left_defect_zero true,bridge_right_defect_zero true⟩

theorem actual_nonbridge_defects (A : Finset (Fin 8)) (hL : A≠Graph.leftBridge) (hR : A≠Graph.rightBridge) :
    (actualLeftDefect A,actualRightDefect A)=
      if A.card ≤ 4 then (0,((3 : ℝ)^Graph.boundarySize A)^2*
        matrixPurity (regionalState (maskRegion A) 0).marginalRight.matrix-(3 : ℝ)^Graph.boundarySize A)
      else (((3 : ℝ)^Graph.boundarySize A)^2*
        matrixPurity (regionalState (maskRegion A) 0).marginalRight.matrix-(3 : ℝ)^Graph.boundarySize A,0) := by
  by_cases hA : A.card ≤ 4
  · have hs : Graph.boundarySize A=A.card := by unfold Graph.boundarySize; omega
    simp only [actualLeftDefect,actualRightDefect,if_neg hL,if_neg hR,if_pos hA]
    rw [terminal_identity_defect,terminal_wedge_frobenius_defect,hs]
  · have hh : A.card ≤ 8 := by have hc := Finset.card_le_univ A; simpa using hc
    have hs : Graph.boundarySize A=8-A.card := by unfold Graph.boundarySize; omega
    have hc : Aᶜ.card=8-A.card := by
      have hx : A.card+Aᶜ.card=8 := by simpa using Finset.card_add_card_compl A
      omega
    simp only [actualLeftDefect,actualRightDefect,if_neg hL,if_neg hR,if_neg hA]
    rw [reverse_cut_full_defect,terminal_identity_defect,hc,hs]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem serialMask_leftBridge_iff (m : Fin 256) : serialMask m=Graph.leftBridge ↔ m=15 := by
  have hc : ∀ m : Fin 256,serialMask m=Graph.leftBridge ↔ m=15 := by decide
  exact hc m

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem serialMask_rightBridge_iff (m : Fin 256) : serialMask m=Graph.rightBridge ↔ m=240 := by
  have hc : ∀ m : Fin 256,serialMask m=Graph.rightBridge ↔ m=240 := by decide
  exact hc m

theorem original_defect_table (m : Fin 256) :
    actualLeftDefect (serialMask m)=(q5LeftDefectData m : ℝ) ∧
      actualRightDefect (serialMask m)=(q5RightDefectData m : ℝ) := by
  have hr := q5DefectData_arithmetic m
  dsimp only [q5DefectArithmetic] at hr
  by_cases hm : m=15 ∨ m=240
  · rw [if_pos hm] at hr
    obtain ⟨b,hb⟩ : ∃ b : Bool,serialMask m=bridgeTerminals b := by
      rcases hm with rfl | rfl
      · exact ⟨false,by decide⟩
      · exact ⟨true,by decide⟩
    have ha := actual_bridge_defects b
    rw [hb,ha.1,ha.2]
    constructor
    · exact_mod_cast hr.1.symm
    · exact_mod_cast hr.2.symm
  · rw [if_neg hm] at hr
    have hL : serialMask m≠Graph.leftBridge := fun h => hm (Or.inl ((serialMask_leftBridge_iff m).mp h))
    have hR : serialMask m≠Graph.rightBridge := fun h => hm (Or.inr ((serialMask_rightBridge_iff m).mp h))
    have ha := actual_nonbridge_defects (serialMask m) hL hR
    rw [original_purity_table] at ha
    by_cases hA : (serialMask m).card ≤ 4
    · rw [if_pos hA] at hr ha
      have hl : (q5LeftDefectData m : ℝ)=0 := by exact_mod_cast hr.1
      have hr' : (q5RightDefectData m : ℝ)=((3 : ℝ)^Graph.boundarySize (serialMask m))^2*
          ((q5PurityNumeratorData m : ℝ)/(sourceDenominator : ℝ)^2)-(3 : ℝ)^Graph.boundarySize (serialMask m) := by
        unfold Graph.boundarySize
        have hh := congrArg (fun q : ℚ => (q : ℝ)) hr.2
        push_cast at hh
        exact hh
      exact ⟨(congrArg Prod.fst ha).trans hl.symm,(congrArg Prod.snd ha).trans hr'.symm⟩
    · rw [if_neg hA] at hr ha
      have hl : (q5LeftDefectData m : ℝ)=((3 : ℝ)^Graph.boundarySize (serialMask m))^2*
          ((q5PurityNumeratorData m : ℝ)/(sourceDenominator : ℝ)^2)-(3 : ℝ)^Graph.boundarySize (serialMask m) := by
        unfold Graph.boundarySize
        have hh := congrArg (fun q : ℚ => (q : ℝ)) hr.1
        push_cast at hh
        exact hh
      have hr' : (q5RightDefectData m : ℝ)=0 := by exact_mod_cast hr.2
      exact ⟨(congrArg Prod.fst ha).trans hl.symm,(congrArg Prod.snd ha).trans hr'.symm⟩

theorem original_all_254_defect_fields (i : Fin 254) :
    actualLeftDefect (serialMask (properMaskNumber i))=(q5LeftDefectData (properMaskNumber i) : ℝ) ∧
      actualRightDefect (serialMask (properMaskNumber i))=(q5RightDefectData (properMaskNumber i) : ℝ) :=
  original_defect_table _

theorem table_nonbridge_defect_sum_strict (i : Fin 254) (h15 : properMaskNumber i≠15)
    (h240 : properMaskNumber i≠240) :
    0 < (q5LeftDefectData (properMaskNumber i) : ℝ)+(q5RightDefectData (properMaskNumber i) : ℝ) := by
  let m := properMaskNumber i
  have hp := properMaskNumber_proper i
  have hL : serialMask m≠Graph.leftBridge := fun h => h15 ((serialMask_leftBridge_iff m).mp h)
  have hR : serialMask m≠Graph.rightBridge := fun h => h240 ((serialMask_rightBridge_iff m).mp h)
  have ha := actual_nonbridge_defects (serialMask m) hL hR
  have hs := congrArg (fun p : ℝ × ℝ => p.1+p.2) ha
  have he : actualLeftDefect (serialMask m)+actualRightDefect (serialMask m)=
      ((3 : ℝ)^Graph.boundarySize (serialMask m))^2*
        matrixPurity (regionalState (maskRegion (serialMask m)) 0).marginalRight.matrix-
          (3 : ℝ)^Graph.boundarySize (serialMask m) := by
    by_cases hc : (serialMask m).card ≤ 4 <;> simpa [hc] using hs
  rw [(original_defect_table m).1,(original_defect_table m).2] at he
  rw [he]
  exact selected_full_defect_strict (serialMask m) hp.1 hp.2

theorem table_both_defects_zero_iff_bridge (i : Fin 254) :
    (q5LeftDefectData (properMaskNumber i)=0 ∧ q5RightDefectData (properMaskNumber i)=0) ↔
      properMaskNumber i=15 ∨ properMaskNumber i=240 := by
  constructor
  · intro hz
    by_contra hn
    have hpos := table_nonbridge_defect_sum_strict i (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
    rw [hz.1,hz.2] at hpos
    norm_num at hpos
  · intro hb
    have hc := q5DefectData_arithmetic (properMaskNumber i)
    dsimp only [q5DefectArithmetic] at hc
    rw [if_pos hb] at hc
    exact hc

end SixBirdsQGGR.Q5
