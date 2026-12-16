import SixBirdsQGGR.Process.InstrumentTreeGraft
import SixBirdsQGGR.Operational.HistoryInstrumentTrees

/-! Native output, operational mass and conditional future returns for every
history-dependent graft. Laboratory outcomes remain fixed in the input output
matrix; conditioning uses its actual prefix-event mass. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History.Output
open Process InstrumentTrees

theorem tree_leaf_graft (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (x : Raw) :
    treeLeaf (graft T U) (graftLeaf T U l m) x = treeLeaf (U l) m (treeLeaf T l x) := by
  simp only [treeLeaf,evolve_return]
  rw [← kraus_reindex (graftHiddenEquiv T U l m)]
  have he : (fun p : Hidden T l × Hidden (U l) m =>
      operator (graft T U) (graftLeaf T U l m) (graftHiddenEquiv T U l m p)) =
      (fun p => operator (U l) m p.2 * operator T l p.1) := by
    funext p
    exact graft_operator T U l m p.1 p.2
  rw [he,kraus_comp]

theorem tree_total_graft (T : Protocol) (U : Leaves T → Protocol) (x : Raw) :
    treeTotal (graft T U) x = ∑ l, treeTotal (U l) (treeLeaf T l x) := by
  rw [← tree_forget,← (graftLeavesEquiv T U).sum_comp]
  simp only [Fintype.sum_sigma,graftLeavesEquiv,Equiv.coe_fn_mk,tree_leaf_graft,tree_forget]

theorem graft_probability (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (E : CMatrix Final Final) (x : Raw) :
    treeProbability (graft T U) (graftLeaf T U l m) E x =
      treeProbability (U l) m E (treeLeaf T l x) := by
  simp only [treeProbability,tree_leaf_graft]

theorem prefix_probability_sum {α : Type*} [Fintype α]
    (T : Protocol) (U : Leaves T → Protocol) (l : Leaves T)
    (E : α → CMatrix Final Final) (hE : ∑ a, E a = 1) (x : Raw) :
    (∑ m : Leaves (U l), ∑ a, treeProbability (graft T U) (graftLeaf T U l m) (E a) x) =
      treeMass T l x := by
  simp only [graft_probability,tree_probability_sum (U l) E hE,treeMass]

theorem prefix_mass_sum (T : Protocol) (U : Leaves T → Protocol) (l : Leaves T) (x : Raw) :
    (∑ m : Leaves (U l), treeMass (graft T U) (graftLeaf T U l m) x) = treeMass T l x := by
  simp only [treeMass,tree_leaf_graft]
  rw [← Complex.re_sum,← Matrix.trace_sum,tree_forget,tree_total_trace]

theorem tree_leaf_smul (T : Protocol) (l : Leaves T) (c : ℝ) (x : Raw) :
    treeLeaf T l (c • x) = c • treeLeaf T l x := by
  simp only [treeLeaf,evolve_return]
  exact (HS.krausLinear (operator T l)).map_smul c x

theorem tree_probability_smul (T : Protocol) (l : Leaves T) (c : ℝ)
    (E : CMatrix Final Final) (x : Raw) :
    treeProbability T l E (c • x) = c * treeProbability T l E x := by
  simp only [treeProbability,tree_leaf_smul,Matrix.mul_smul,Matrix.trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The conditional future law uses the actual specified-laboratory prefix mass;
it does not require a normalized full process at the selected prefix. -/
theorem conditional_graft_probability (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (x : Raw) (hx : x.PosSemidef)
    (hm : 0 < treeMass T l x) (E : CMatrix Final Final) :
    treeProbability (U l) m E (treePosterior T l x hx hm).matrix =
      treeProbability (graft T U) (graftLeaf T U l m) E x / treeMass T l x := by
  change treeProbability (U l) m E ((treeMass T l x)⁻¹ • treeLeaf T l x) = _
  rw [tree_probability_smul,graft_probability]
  exact (div_eq_inv_mul _ _).symm

theorem zero_prefix_future (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (x : Raw) (hx : x.PosSemidef)
    (hm : treeMass T l x = 0) : treeLeaf (graft T U) (graftLeaf T U l m) x = 0 := by
  rw [tree_leaf_graft,tree_zero_mass T l x hx hm]
  simp [treeLeaf,evolve_return,krausMap]

theorem process_graft_return (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (M N : Choi) (W : CMatrix Wire Wire) :
    processOutput M N (InstrumentTrees.branch (graft T U) (graftLeaf T U l m) W) =
      treeLeaf (U l) m (treeLeaf T l (processOutput M N W)) := by
  rw [tree_leaf_return,tree_leaf_graft]

theorem process_prefix_return (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (M N : Choi) (W : CMatrix Wire Wire) :
    processOutput M N (group (graft T U) (publicPrefix T U) l W) =
      treeTotal (U l) (treeLeaf T l (processOutput M N W)) := by
  rw [group_prefix,tree_total_return,tree_leaf_return]

theorem prefix_operational_mass (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (M N : Choi) (W : CMatrix Wire Wire) :
    (Matrix.trace (processOutput M N (group (graft T U) (publicPrefix T U) l W))).re =
      treeMass T l (processOutput M N W) := by
  rw [process_prefix_return,tree_total_trace]
  rfl

end SixBirdsQGGR.Operational.History.Output
