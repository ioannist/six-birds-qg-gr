import SixBirdsQGGR.Replica.PositiveGluing.GraphLimit
import SixBirdsQGGR.Replica.PositiveGluing.Transfer
import SixBirdsQGGR.Replica.PositiveGluing.Pinned
import SixBirdsQGGR.Replica.PositiveGluing.Polynomial

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing
variable {V E W : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Relabeling changes vertex names only, preserving actual edge labels. -/
def relabel (G : CutGraph.Graph V E) (f : V→W) : CutGraph.Graph W E where
  source := f ∘ G.source
  target := f ∘ G.target

theorem relabel_weight (G : CutGraph.Graph V E) (f : V→W) (w : E→ℝ) (s : W→Bool) :
    weight (relabel G f) w s=weight G w (s ∘ f) := rfl

/-- Every finite graph and every declared boundary has this explicit vertex
coordinate decomposition, rather than assuming a partition-table realizer. -/
def vertexSplit (T : Finset V) : V ≃ T ⊕ (Interior T ⊕ Empty) where
  toFun v := if hv : v∈T then Sum.inl ⟨v,hv⟩ else Sum.inr (Sum.inl ⟨v,hv⟩)
  invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Empty.elim)
  left_inv v := by dsimp; split_ifs <;> rfl
  right_inv v := by
    rcases v with b|h|z
    · simp [b.property]
    · simp [h.property]
    · exact nomatch z

/-- Full arbitrary-graph boundary coordinates are actual transfer tables in
canonical vertex coordinates, with no selected-assignment surrogate. -/
theorem canonical_table_return (G : CutGraph.Graph V E) (T : Finset V) (w : E→ℝ) (b : T→Bool) :
    table (relabel G (vertexSplit T)) w b (fun z => nomatch z)=boundary G T w b := by
  unfold table boundary
  apply Finset.sum_congr rfl
  intro h _
  rw [relabel_weight]
  congr 1
  funext v
  by_cases hv : v∈T <;> simp [spins,vertexSplit,assemble,hv]
end SixBirdsQGGR.Replica.PositiveGluing
