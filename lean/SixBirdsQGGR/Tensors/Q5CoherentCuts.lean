import SixBirdsQGGR.Tensors.Q5CoherentReadouts

/-! All-cut minimum values for the six coherent Q5 regions. Both constant
interior assignments minimize; no uniqueness is assumed at these genuine ties. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5

theorem sixCoherent_terminalCost (j : Fin 3) (opposite : Bool) (b : Fin 5 → Bool) (flat : ℝ) :
    Graph.terminalCost (sixCoherentTerminals j opposite) b flat=4*flat := by
  fin_cases j <;> cases opposite <;> cases h0 : b 0 <;> cases h1 : b 1 <;>
    norm_num [Graph.terminalCost,sixCoherentTerminals,coherentMask,h0,h1,Fin.ext_iff,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] <;> ring

theorem sixCoherent_constant_cost (j : Fin 3) (opposite b : Bool) (h : Fin 3 → ℝ) (flat : ℝ) :
    Graph.actualCost (sixCoherentTerminals j opposite) (fun _ => b) h flat=4*flat := by
  rw [Graph.actualCost_decomposition,sixCoherent_terminalCost]
  simp [Graph.pathCost]

theorem sixCoherent_minCut (j : Fin 3) (opposite : Bool) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0≤h e) (hf : 0≤flat) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
      (Graph.capacity h flat)=4*flat := by
  apply le_antisymm
  · have hu := CutGraph.minCut_le Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
      (Graph.capacity h flat) (Graph.cutOfBits (sixCoherentTerminals j opposite) (fun _ => false))
    change CutGraph.minCut Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
      (Graph.capacity h flat)≤Graph.actualCost (sixCoherentTerminals j opposite) (fun _ => false) h flat at hu
    rwa [sixCoherent_constant_cost] at hu
  · apply (CutGraph.le_minCut_iff Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
      (Graph.capacity h flat) _).mpr
    intro c
    obtain ⟨b,rfl⟩ := Graph.all_cuts_covered (sixCoherentTerminals j opposite) c
    have hl := Graph.terminalCost_le_actualCost (sixCoherentTerminals j opposite) b h flat hp hf
    rwa [sixCoherent_terminalCost] at hl

theorem sixCoherent_minimizing_tie (j : Fin 3) (opposite : Bool) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e,0≤h e) (hf : 0≤flat) :
    Graph.cutOfBits (sixCoherentTerminals j opposite) (fun _ => false)≠
      Graph.cutOfBits (sixCoherentTerminals j opposite) (fun _ => true) ∧
    ∀ b : Bool, Graph.actualCost (sixCoherentTerminals j opposite) (fun _ => b) h flat=
      CutGraph.minCut Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
        (Graph.capacity h flat) := by
  constructor
  · intro he
    have hh := congrArg (fun c : CutGraph.Cut Graph.terminals (Graph.region (sixCoherentTerminals j opposite)) =>
      c.val (Sum.inr 0)) he
    change false=true at hh
    cases hh
  · intro b
    rw [sixCoherent_minCut j opposite h flat hp hf,sixCoherent_constant_cost]

theorem sixCoherent_quantum_minCut (j : Fin 3) (opposite : Bool) (t : ℝ) :
    CutGraph.minCut Graph.graph Graph.terminals (Graph.region (sixCoherentTerminals j opposite))
      (quantumCapacity t)=4*Real.log 3 :=
  sixCoherent_minCut j opposite _ _ (fun e => density_entropy_nonneg (Curve.state t e))
    (Real.log_nonneg (by norm_num))

theorem sixCoherent_cut_hasDerivAt (j : Fin 3) (opposite : Bool) (t : ℝ) :
    HasDerivAt (fun u => CutGraph.minCut Graph.graph Graph.terminals
      (Graph.region (sixCoherentTerminals j opposite)) (quantumCapacity u)) 0 t := by
  apply (hasDerivAt_const t (4*Real.log (3 : ℝ))).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (sixCoherent_quantum_minCut j opposite)

theorem sixCoherent_original_response_failure (j : Fin 3) (opposite : Bool) :
    deriv (fun t => vonNeumannEntropy (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix) 0≠
      deriv (fun t => CutGraph.minCut Graph.graph Graph.terminals
        (Graph.region (sixCoherentTerminals j opposite)) (quantumCapacity t)) 0 := by
  rw [(sixCoherent_cut_hasDerivAt j opposite 0).deriv]
  exact ne_of_gt (sixCoherent_actual_response_pos j opposite)

end SixBirdsQGGR.Q5
