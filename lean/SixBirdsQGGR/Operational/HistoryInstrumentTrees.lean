import SixBirdsQGGR.Process.InstrumentTreeLaws
import SixBirdsQGGR.Operational.HistoryOutputContinuation
import SixBirdsQGGR.Process.TraceProbability
import SixBirdsQGGR.Entropy.Scaling

/-! Native output semantics and operational probabilities for adaptive finite
final-party protocols. Conditioning normalizes the output for the declared
laboratory outcomes; it does not normalize a full process by its global trace. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.History.Output
open Process Wiring TrustedLab InstrumentTrees

def treeLeaf (T : Protocol) (l : Leaves T) (x : Raw) : Raw := evolve (operator T l) x
def treeTotal (T : Protocol) (x : Raw) : Raw := evolve (InstrumentTrees.family T) x

theorem tree_leaf_return (T : Protocol) (l : Leaves T) (M N : Choi)
    (W : CMatrix Wire Wire) :
    processOutput M N (branch T l W) = treeLeaf T l (processOutput M N W) :=
  process_output_update M N W (operator T l)

theorem tree_total_return (T : Protocol) (M N : Choi) (W : CMatrix Wire Wire) :
    processOutput M N (total T W) = treeTotal T (processOutput M N W) :=
  process_output_update M N W (InstrumentTrees.family T)

theorem tree_word_return (T : Protocol) (l : Leaves T) (s : Data)
    (ψ : Qubit → ℂ) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    processOutput (wordChoi P w) (wordChoi Q v) (branch T l (switch ψ (matrix s))) =
      treeLeaf T l (word s ψ P Q w v) := by
  rw [tree_leaf_return,process_output_word]

theorem tree_forget (T : Protocol) (x : Raw) : (∑ l, treeLeaf T l x) = treeTotal T x := by
  simp only [treeLeaf,treeTotal,evolve_return,krausMap,InstrumentTrees.family,Fintype.sum_sigma]

theorem tree_total_trace (T : Protocol) (x : Raw) :
    Matrix.trace (treeTotal T x) = Matrix.trace x := evolve_trace _ (family_complete T) x

theorem tree_leaf_positive (T : Protocol) (l : Leaves T) (x : Raw) (hx : x.PosSemidef) :
    (treeLeaf T l x).PosSemidef := evolve_positive _ x hx

def treeProbability (T : Protocol) (l : Leaves T) (E : CMatrix Final Final) (x : Raw) : ℝ :=
  (Matrix.trace (E * treeLeaf T l x)).re

theorem tree_probability_return (T : Protocol) (l : Leaves T) (s : Data)
    (ψ : Qubit → ℂ) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (E : CMatrix Final Final) :
    treeProbability T l E (word s ψ P Q w v) =
      (bornFinal (wordChoi P w) (wordChoi Q v) E
        (branch T l (switch ψ (matrix s)))).re := by
  rw [process_output_pairing,tree_word_return]
  rfl

theorem tree_probability_nonnegative (T : Protocol) (l : Leaves T)
    (E : CMatrix Final Final) (hE : E.PosSemidef) (x : Raw) (hx : x.PosSemidef) :
    0 ≤ treeProbability T l E x := by
  exact (Complex.nonneg_iff.mp (trace_psd_pairing E _ hE (tree_leaf_positive T l x hx))).1

theorem tree_probability_sum {α : Type*} [Fintype α] (T : Protocol)
    (E : α → CMatrix Final Final) (hE : ∑ a, E a = 1) (x : Raw) :
    (∑ l, ∑ a, treeProbability T l (E a) x) = (Matrix.trace x).re := by
  simp only [treeProbability,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,hE,
    Matrix.one_mul]
  rw [tree_forget,tree_total_trace]

theorem tree_word_probability_sum {α : Type*} [Fintype α] (T : Protocol)
    (E : α → CMatrix Final Final) (hE : ∑ a, E a = 1)
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (P Q : List Symbol) :
    (∑ w : Outcomes P, ∑ v : Outcomes Q, ∑ l, ∑ a,
      treeProbability T l (E a) (word s ψ P Q w v)) = 1 := by
  simp_rw [tree_probability_sum T E hE]
  simp_rw [← Complex.re_sum]
  rw [word_total_trace s hs hn ψ hψ P Q]
  rfl

theorem tree_word_probability_bounds {α : Type*} [Fintype α] (T : Protocol)
    (E : α → CMatrix Final Final) (hpE : ∀ a, (E a).PosSemidef) (hE : ∑ a, E a = 1)
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (l : Leaves T) (a : α) :
    0 ≤ treeProbability T l (E a) (word s ψ P Q w v) ∧
      treeProbability T l (E a) (word s ψ P Q w v) ≤ 1 := by
  classical
  have hp (z : Outcomes P × Outcomes Q × Leaves T × α) :
      0 ≤ treeProbability T z.2.2.1 (E z.2.2.2) (word s ψ P Q z.1 z.2.1) :=
    tree_probability_nonnegative _ _ _ (hpE _) _ (word_positive s hs ψ P Q _ _)
  refine ⟨hp (w,v,l,a),?_⟩
  have h := Finset.single_le_sum (s := Finset.univ) (fun z _ => hp z)
    (Finset.mem_univ (w,v,l,a))
  simpa only [Fintype.sum_prod_type,tree_word_probability_sum T E hE s hs hn ψ hψ P Q]
    using h

/-- Mass after the specified A/B outcomes and reported final history. -/
def treeMass (T : Protocol) (l : Leaves T) (x : Raw) : ℝ :=
  (Matrix.trace (treeLeaf T l x)).re

theorem tree_mass_return (T : Protocol) (l : Leaves T) (s : Data)
    (ψ : Qubit → ℂ) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    treeMass T l (word s ψ P Q w v) =
      (born (wordChoi P w) (wordChoi Q v) (branch T l (switch ψ (matrix s)))).re := by
  simpa only [treeProbability,treeMass,Matrix.one_mul] using
    tree_probability_return T l s ψ P Q w v (1 : CMatrix Final Final)

theorem tree_mass_nonnegative (T : Protocol) (l : Leaves T) (x : Raw)
    (hx : x.PosSemidef) : 0 ≤ treeMass T l x :=
  psd_real_trace_nonneg _ (tree_leaf_positive T l x hx)

theorem tree_zero_mass (T : Protocol) (l : Leaves T) (x : Raw) (hx : x.PosSemidef)
    (hm : treeMass T l x = 0) : treeLeaf T l x = 0 :=
  (psd_real_trace_zero_iff _ (tree_leaf_positive T l x hx)).mp hm

def treePosterior (T : Protocol) (l : Leaves T) (x : Raw) (hx : x.PosSemidef)
    (hm : 0 < treeMass T l x) : Density Final where
  matrix := (treeMass T l x)⁻¹ • treeLeaf T l x
  positive := (tree_leaf_positive T l x hx).smul (le_of_lt (inv_pos.mpr hm))
  trace_one := by
    rw [Matrix.trace_smul,hermitian_trace_real _ (tree_leaf_positive T l x hx).isHermitian]
    rw [Complex.real_smul,← Complex.ofReal_mul]
    change (((treeMass T l x)⁻¹ * treeMass T l x : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ (ne_of_gt hm),Complex.ofReal_one]

theorem tree_conditional_probability (T : Protocol) (l : Leaves T) (x : Raw)
    (hx : x.PosSemidef) (hm : 0 < treeMass T l x) (E : CMatrix Final Final) :
    (Matrix.trace (E * (treePosterior T l x hx hm).matrix)).re =
      treeProbability T l E x / treeMass T l x := by
  simp only [treePosterior,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,
    treeProbability,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (div_eq_inv_mul _ _).symm

end SixBirdsQGGR.Operational.History.Output
