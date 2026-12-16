import SixBirdsQGGR.Tensors.Q5BridgeCoordinates

/-! The actual three nonflat crossing edges for both unique bridge cuts.
Their full product label carrier and bond matrix return to the original
bridge factorization on literal physical-mask coordinates. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def bridgeBits (opposite : Bool) : Fin 5 → Bool :=
  if opposite then Graph.canonicalBits false true else Graph.canonicalBits true false

abbrev BridgeCutEdge (opposite : Bool) :=
  {e : Graph.Edge // (Graph.cutOfBits (bridgeTerminals opposite) (bridgeBits opposite)).val (Graph.graph.source e)≠
    (Graph.cutOfBits (bridgeTerminals opposite) (bridgeBits opposite)).val (Graph.graph.target e)}

def nonflatEdge (e : Fin 3) : Graph.Edge := ⟨e.val+4,by omega⟩

theorem nonflatEdge_injective : Function.Injective nonflatEdge := by
  intro i j he
  have hh := congrArg Fin.val he
  apply Fin.ext
  simp only [nonflatEdge] at hh
  omega

theorem bridge_cut_edge_iff (opposite : Bool) (e : Graph.Edge) :
    (Graph.cutOfBits (bridgeTerminals opposite) (bridgeBits opposite)).val (Graph.graph.source e)≠
      (Graph.cutOfBits (bridgeTerminals opposite) (bridgeBits opposite)).val (Graph.graph.target e) ↔
      ∃ j : Fin 3,nonflatEdge j=e := by
  have hc : ∀ (b : Bool) (e : Graph.Edge),
      (Graph.cutOfBits (bridgeTerminals b) (bridgeBits b)).val (Graph.graph.source e)≠
        (Graph.cutOfBits (bridgeTerminals b) (bridgeBits b)).val (Graph.graph.target e) ↔
        ∃ j : Fin 3,nonflatEdge j=e := by decide
  exact hc opposite e

def bridgeCutEdgeMap (opposite : Bool) (j : Fin 3) : BridgeCutEdge opposite :=
  ⟨nonflatEdge j,(bridge_cut_edge_iff opposite _).mpr ⟨j,rfl⟩⟩

def bridgeCutEdgeEquiv (opposite : Bool) : Fin 3 ≃ BridgeCutEdge opposite :=
  Equiv.ofBijective (bridgeCutEdgeMap opposite) (by
    constructor
    · intro i j he
      exact nonflatEdge_injective (congrArg Subtype.val he)
    · intro e
      obtain ⟨i,hi⟩ := (bridge_cut_edge_iff opposite e.val).mp e.property
      exact ⟨i,Subtype.ext hi⟩)

def bridgeCutLabelEquiv (opposite : Bool) : Bridge ≃ (BridgeCutEdge opposite → Fin 3) where
  toFun u e := u ((bridgeCutEdgeEquiv opposite).symm e)
  invFun u i := u (bridgeCutEdgeEquiv opposite i)
  left_inv u := by funext i; simp
  right_inv u := by funext e; simp

def actualBridgeCutBond (opposite : Bool) (t : ℝ) :
    CMatrix (BridgeCutEdge opposite → Fin 3) (BridgeCutEdge opposite → Fin 3) :=
  FiniteTensor.matrix (fun e => edgeBond t e.val)

theorem nonflatEdge_bond (t : ℝ) (e : Fin 3) : edgeBond t (nonflatEdge e)=Curve.bond t e := by
  fin_cases e <;> rfl

theorem actual_bridge_bond_return (opposite : Bool) (t : ℝ) (a b : Bridge) :
    actualBridgeCutBond opposite t (bridgeCutLabelEquiv opposite a) (bridgeCutLabelEquiv opposite b)=
      FiniteTensor.matrix (Curve.bond t) a b := by
  unfold actualBridgeCutBond FiniteTensor.matrix
  exact (Fintype.prod_equiv (bridgeCutEdgeEquiv opposite) _ _ (by
    intro i
    simp [bridgeCutLabelEquiv]
    change Curve.bond t i (a i) (b i)=edgeBond t (nonflatEdge i) (a i) (b i)
    rw [nonflatEdge_bond])).symm

theorem original_bridge_cut_factorization (opposite : Bool) (t : ℝ) :
    bridgeLeftWedge opposite*FiniteTensor.matrix (Curve.bond t)*(bridgeRightWedge opposite)ᵀ=
      regionalKet (maskRegion (bridgeTerminals opposite)) (complexAmplitude t) := by
  exact bridge_original_mask_factorization opposite (complexAmplitude t)

theorem actual_bridge_cut_minimizes (opposite : Bool) (t : ℝ) (ht : |t| < 1) :
    Graph.actualCost (bridgeTerminals opposite) (bridgeBits opposite)
      (fun e => vonNeumannEntropy (Curve.state t e).matrix) (Real.log 3)=
        CutGraph.minCut Graph.graph Graph.terminals (Graph.region (bridgeTerminals opposite)) (quantumCapacity t) := by
  rw [unit_minimizing_iff t ht]
  have hRL : Graph.rightBridge≠Graph.leftBridge := by decide
  cases opposite <;> simp [bridgeTerminals,bridgeBits,expectedMinimizing,hRL]

end SixBirdsQGGR.Q5
