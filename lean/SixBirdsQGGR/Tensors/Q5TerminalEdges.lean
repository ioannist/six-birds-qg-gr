import SixBirdsQGGR.Tensors.Q5UnitCuts
import SixBirdsQGGR.Tensors.Q5MaskRegions
import SixBirdsQGGR.Tensors.Q5FlatCapacity

/-! Actual crossing edges of every constant-interior Q5 cut, in both
orientations. Their product carrier is bijective with the selected physical
terminal coordinates; all bonds are the original flat boundary edge kets. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def boundaryEdge (i : Fin 8) : Graph.Edge :=
  if hi : i.val < 4 then ⟨i.val,by omega⟩ else ⟨i.val+6,by omega⟩

theorem boundaryEdge_injective : Function.Injective boundaryEdge := by
  intro i j he
  have hv := congrArg Fin.val he
  unfold boundaryEdge at hv
  split_ifs at hv <;> apply Fin.ext <;> simp_all <;> omega

theorem boundaryEdge_target (i : Fin 8) : Graph.graph.target (boundaryEdge i)=Sum.inl i := by
  fin_cases i <;> rfl

theorem boundaryEdge_bond (i : Fin 8) (t : ℝ) : edgeBond t (boundaryEdge i)=flatHalf := by
  fin_cases i <;> rfl

def terminalSide (A : Finset (Fin 8)) (side : Bool) : Finset (Fin 8) := if side then Aᶜ else A

abbrev TerminalCutEdge (A : Finset (Fin 8)) (side : Bool) :=
  {e : Graph.Edge // (Graph.cutOfBits A (fun _ => side)).val (Graph.graph.source e)≠
    (Graph.cutOfBits A (fun _ => side)).val (Graph.graph.target e)}

theorem terminal_cut_edge_iff (A : Finset (Fin 8)) (side : Bool) (e : Graph.Edge) :
    (Graph.cutOfBits A (fun _ => side)).val (Graph.graph.source e)≠
      (Graph.cutOfBits A (fun _ => side)).val (Graph.graph.target e) ↔
      ∃ i : Fin 8,i∈terminalSide A side ∧ boundaryEdge i=e := by
  have hc : ∀ (a : Finset (Fin 8)) (s : Bool) (e : Graph.Edge),
      (Graph.cutOfBits a (fun _ => s)).val (Graph.graph.source e)≠
        (Graph.cutOfBits a (fun _ => s)).val (Graph.graph.target e) ↔
        ∃ i : Fin 8,i∈terminalSide a s ∧ boundaryEdge i=e := by
    decide
  exact hc A side e

def terminalCutEdgeMap (A : Finset (Fin 8)) (side : Bool)
    (i : MaskIndex (terminalSide A side)) : TerminalCutEdge A side :=
  ⟨boundaryEdge i.val,(terminal_cut_edge_iff A side _).mpr ⟨i.val,i.property,rfl⟩⟩

def terminalCutEdgeEquiv (A : Finset (Fin 8)) (side : Bool) :
    MaskIndex (terminalSide A side) ≃ TerminalCutEdge A side :=
  Equiv.ofBijective (terminalCutEdgeMap A side) (by
    constructor
    · intro i j he
      apply Subtype.ext
      exact boundaryEdge_injective (congrArg Subtype.val he)
    · intro e
      obtain ⟨i,hi,he⟩ := (terminal_cut_edge_iff A side e.val).mp e.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩)

def terminalCutLabelEquiv (A : Finset (Fin 8)) (side : Bool) :
    MaskCoordinates (terminalSide A side) ≃ (TerminalCutEdge A side → Fin 3) where
  toFun a e := a ((terminalCutEdgeEquiv A side).symm e)
  invFun a i := a (terminalCutEdgeEquiv A side i)
  left_inv a := by funext i; simp
  right_inv a := by funext e; simp

def actualTerminalCutBond (A : Finset (Fin 8)) (side : Bool) (t : ℝ) :
    CMatrix (TerminalCutEdge A side → Fin 3) (TerminalCutEdge A side → Fin 3) :=
  FiniteTensor.matrix (fun e => edgeBond t e.val)

def boundaryCutBond (T : Finset (Fin 8)) (t : ℝ) : CMatrix (MaskCoordinates T) (MaskCoordinates T) :=
  FiniteTensor.matrix (fun i => edgeBond t (boundaryEdge i.val))

theorem actual_terminal_bond_return (A : Finset (Fin 8)) (side : Bool) (t : ℝ)
    (a b : MaskCoordinates (terminalSide A side)) :
    actualTerminalCutBond A side t (terminalCutLabelEquiv A side a) (terminalCutLabelEquiv A side b)=
      boundaryCutBond (terminalSide A side) t a b := by
  unfold actualTerminalCutBond boundaryCutBond FiniteTensor.matrix
  exact (Fintype.prod_equiv (terminalCutEdgeEquiv A side) _ _ (by
    intro i
    simp [terminalCutLabelEquiv]
    rfl)).symm

end SixBirdsQGGR.Q5
