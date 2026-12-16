import SixBirdsQGGR.Routes.NestedTower.RungData

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v
variable {Z : Type u} {Y : Type v} [Fintype Z] [DecidableEq Z] [Fintype Y]

def termBudget (terms : List (Kernel Z Y)) : ℝ := (terms.map rowTVNorm).sum

theorem termBudget_nonnegative (terms : List (Kernel Z Y)) : 0 ≤ termBudget terms := by
 induction terms with
 | nil => exact le_rfl
 | cons K rest ih => exact add_nonneg (rowTVNorm_nonneg K) ih

theorem rowTVNorm_sum_le_termBudget (terms : List (Kernel Z Y)) :
 rowTVNorm (kernelListSum terms) ≤ termBudget terms := by
 apply rowTVNorm_le _ _ (termBudget_nonnegative terms)
 intro z
 induction terms with
 | nil =>
   show tv (zeroRow Y) ≤ 0
   rw [tv_zero]
 | cons K rest ih =>
   exact (tv_add_le (K z) ((kernelListSum rest) z)).trans
    (add_le_add (rowTVNorm_bound K z) ih)

theorem AlignedLocalRungData.term_budget_bound
 {terms : List (Kernel Z Y)} {bounds : List (ℝ×ℝ)}
 (h : AlignedLocalRungData Z Y terms bounds) : termBudget terms ≤ localProductBudget bounds := by
 induction h with
 | nil => exact le_rfl
 | cons f E R he hb hm hp hd hl tail ih =>
   apply add_le_add _ ih
   apply rowTVNorm_le _ _ (mul_nonneg hp hl)
   intro z
   rw [he]
   exact (fiberDiameter_implies_blockBalancedOperator_proved f R _ hl hd (E z) (hb z)).trans
    (mul_le_mul_of_nonneg_right (hm z) hl)

variable {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}

/-- Both Q19a budgets are actual maxima and contain EVERY insertion. -/
theorem Tower.full_accumulation (T : Tower Z f) :
 T.macroRoute.val=T.lower.sequentialRoute f.qKernel ∧
 kernelListSum (T.lower.localRouteTerms f.qKernel)=T.lower.routeDifference f.qKernel ∧
 rowTVNorm (T.lower.routeDifference f.qKernel) ≤ termBudget (T.lower.localRouteTerms f.qKernel) ∧
 termBudget (T.lower.localRouteTerms f.qKernel) ≤ localProductBudget (T.budgets f.stochasticKernel) ∧
 (T.lower.localRouteTerms f.qKernel).length=T.insertionCount ∧
 (T.budgets f.stochasticKernel).length=T.insertionCount := by
 have h := T.actual_multirung
 refine ⟨T.macroRoute_return,h.1,?_,(T.generated_rung_data f.stochasticKernel).term_budget_bound,
  T.local_terms_count _,T.budgets_count _⟩
 rw [← h.1]
 exact rowTVNorm_sum_le_termBudget _

/-- Separate actual maximum-row cancellation from local product slack. -/
theorem Tower.exact_slack_split (T : Tower Z f) :
 let Bterm := termBudget (T.lower.localRouteTerms f.qKernel)
 let Bprod := localProductBudget (T.budgets f.stochasticKernel)
 let RM := rowTVNorm (T.lower.routeDifference f.qKernel)
 0 ≤ Bprod-Bterm ∧ 0 ≤ Bterm-RM ∧ Bprod-RM=(Bprod-Bterm)+(Bterm-RM) := by
 have h := T.full_accumulation
 dsimp
 exact ⟨sub_nonneg.mpr h.2.2.2.1,sub_nonneg.mpr h.2.2.1,by ring⟩

end SixBirdsQGGR.Routes.NestedTower
