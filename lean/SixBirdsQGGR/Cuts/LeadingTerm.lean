import SixBirdsQGGR.Cuts.PartitionPolynomial

/-! T8 leading-term interface on the complete compatible Boolean cut carrier.
The generic minimum-exponent/real-min-cut bridges are in PartitionPolynomial.
This final adapter identifies the exponent of an explicitly strict minimizer
with natTrailingDegree before returning its multiplicity. Uniqueness remains
an explicit hypothesis here; census instances must establish it separately.

P269 source preparation: these additional proof bodies are not yet compiled.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem trailing_degree_of_strict_minimum
    (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ)
    (s : CutGraph.Cut T A)
    (hu : ∀ t, t ≠ s → exponent G T A n s < exponent G T A n t) :
    (polynomial G T A n).natTrailingDegree = exponent G T A n s := by
  classical
  rw [leading_exponent]
  apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ s))
  apply Finset.le_inf'
  intro t _
  by_cases h : t = s
  · simp only [h, le_refl]
  · exact (hu t h).le

theorem unique_trailing_coefficient
    (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ)
    (s : CutGraph.Cut T A)
    (hu : ∀ t, t ≠ s → exponent G T A n s < exponent G T A n t) :
    (polynomial G T A n).coeff (polynomial G T A n).natTrailingDegree = 1 := by
  rw [trailing_degree_of_strict_minimum G T A n s hu]
  exact unique_leading_coefficient G T A n s hu

end SixBirdsQGGR.CutPartition
