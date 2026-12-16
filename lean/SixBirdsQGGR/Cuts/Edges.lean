import SixBirdsQGGR.Cuts.Graph

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutGraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The actual edge carrier of a specified graph cut, including parallel edges. -/
def Edges (G : Graph V E) (T A : Finset V) (s : Cut T A) :=
  {e : E // incidence G T A s e=1}

instance (G : Graph V E) (T A : Finset V) (s : Cut T A) : Fintype (Edges G T A s) := by
  classical
  unfold Edges
  infer_instance

instance [DecidableEq E] (G : Graph V E) (T A : Finset V) (s : Cut T A) :
    DecidableEq (Edges G T A s) := by
  unfold Edges
  infer_instance

theorem sum_edges (G : Graph V E) (T A : Finset V) (s : Cut T A) (f : E → ℝ) :
    (∑ b : Edges G T A s, f b.val)=∑ e, incidence G T A s e*f e := by
  classical
  calc
    (∑ b : Edges G T A s, f b.val)=
        ∑ e ∈ Finset.univ.filter (fun e => incidence G T A s e=1), f e := by
      exact (Finset.sum_subtype (p := fun e => incidence G T A s e=1)
        (F := inferInstanceAs (Fintype (Edges G T A s)))
        (Finset.univ.filter (fun e => incidence G T A s e=1)) (by simp) f).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rcases incidence_binary G T A s e with h | h <;> simp [h]

end SixBirdsQGGR.CutGraph
