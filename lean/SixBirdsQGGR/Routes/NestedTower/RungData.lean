import SixBirdsQGGR.Routes.NestedTower.TwoRung

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v

/-- Heterogeneous source rung data. Each head has its own reached carrier,
so strict finite rank losses are allowed. No local product bound is a field. -/
inductive AlignedLocalRungData (Z : Type u) (Y : Type v)
 [Fintype Z] [DecidableEq Z] [Fintype Y] :
 List (Kernel Z Y) → List (ℝ×ℝ) → Prop
 | nil : AlignedLocalRungData Z Y [] []
 | cons {term : Kernel Z Y} {terms : List (Kernel Z Y)} {p ell : ℝ} {bounds : List (ℝ×ℝ)}
   {X : Type u} [Fintype X] [DecidableEq X]
   (f : ReachedLens Z X) (E : Kernel Z Z) (R : Kernel Z Y)
   (term_eq : term=kernelComp E R)
   (balanced : ∀ z,BlockBalanced f (E z))
   (misfit : RowTVBound E p) (p_nonnegative : 0 ≤ p)
   (diameter : FiberDiameterBound f R ell) (ell_nonnegative : 0 ≤ ell)
   (tail : AlignedLocalRungData Z Y terms bounds) :
   AlignedLocalRungData Z Y (term::terms) ((p,ell)::bounds)

theorem AlignedLocalRungData.append {Z : Type u} {Y : Type v}
 [Fintype Z] [DecidableEq Z] [Fintype Y]
 {terms terms' : List (Kernel Z Y)} {bounds bounds' : List (ℝ×ℝ)}
 (h : AlignedLocalRungData Z Y terms bounds) (h' : AlignedLocalRungData Z Y terms' bounds') :
 AlignedLocalRungData Z Y (terms++terms') (bounds++bounds') := by
 induction h with
 | nil => exact h'
 | cons f E R he hb hm hp hd hl tail ih => exact .cons f E R he hb hm hp hd hl ih

theorem AlignedLocalRungData.toProducts {Z : Type u} {Y : Type v}
 [Fintype Z] [DecidableEq Z] [Fintype Y]
 {terms : List (Kernel Z Y)} {bounds : List (ℝ×ℝ)}
 (h : AlignedLocalRungData Z Y terms bounds) : LocalProductBounds terms bounds := by
 induction h with
 | nil => exact .nil
 | cons f E R he hb hm hp hd hl tail ih =>
   apply LocalProductBounds.cons
   · intro z
     rw [he]
     exact (fiberDiameter_implies_blockBalancedOperator_proved f R _ hl hd (E z) (hb z)).trans
      (mul_le_mul_of_nonneg_right (hm z) hl)
   · exact ih

theorem AlignedLocalRungData.budget_nonnegative {Z : Type u} {Y : Type v}
 [Fintype Z] [DecidableEq Z] [Fintype Y]
 {terms : List (Kernel Z Y)} {bounds : List (ℝ×ℝ)}
 (h : AlignedLocalRungData Z Y terms bounds) : 0 ≤ localProductBudget bounds := by
 induction h with
 | nil => exact le_rfl
 | cons f E R he hb hm hp hd hl tail ih => exact add_nonneg (mul_nonneg hp hl) ih

variable {Z : Type u} [Fintype Z] [DecidableEq Z]

def identityLens (X : Type u) : ReachedLens X X := ⟨id,Function.surjective_id⟩

def arrivalError {X : Type u} [Fintype X] [DecidableEq X]
 (f : ReachedLens Z X) (H : StochasticKernel Z Z) (U : BlockLift Z X f) : Kernel Z Z :=
 kernelComp H.val (subKernel (reconstructionProjection f U) identityKernel)

theorem arrivalError_balanced {X : Type u} [Fintype X] [DecidableEq X]
 (f : ReachedLens Z X) (H : StochasticKernel Z Z) (U : BlockLift Z X f) :
 ∀ z,BlockBalanced f (arrivalError f H U z) :=
 (ReachedTower.mk f (identityLens X)).prototypeError_blockBalanced H U

namespace Tower

/-- The budget is calculated from actual staged arrivals and direct suffixes. -/
def budgets {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 {Y : Type v} [Fintype Y] (T : Tower Z f) (Q : StochasticKernel Z Y) : List (ℝ×ℝ) := by
 revert Q
 induction T with
 | start => exact fun _=>[]
 | @extend X W _ _ _ _ f previous g U A ih =>
   intro Q
   exact ih (StochasticKernel.comp A Q) ++
    [(rowTVNorm (arrivalError f previous.stagedStoch U),fiberDiameter f (StochasticKernel.comp A Q).val)]

theorem localRouteTerms_extend {X W : Type u} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
 {f : ReachedLens Z X} (previous : Tower Z f) (g : ReachedLens X W)
 (U : BlockLift Z X f) (A : StochasticKernel Z Z) {Y : Type v} [Fintype Y] (Q : StochasticKernel Z Y) :
 (previous.extend g U A).lower.localRouteTerms Q.val=
 previous.lower.localRouteTerms (StochasticKernel.comp A Q).val ++
  [kernelComp (arrivalError f previous.stagedStoch U) (StochasticKernel.comp A Q).val] := by
 change (MultiRungPrefix.extend previous.lower (reconstructionProjection f U) A.val).localRouteTerms Q.val=_
 simp [MultiRungPrefix.localRouteTerms,MultiRungPrefix.localPrefixTerms,
  List.map_map,kernelComp_assoc,arrivalError,lower_staged]

theorem generated_rung_data {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) {Y : Type v} [Fintype Y] (Q : StochasticKernel Z Y) :
 AlignedLocalRungData Z Y (T.lower.localRouteTerms Q.val) (T.budgets Q) := by
 induction T generalizing Q with
 | start => exact .nil
 | @extend X W _ _ _ _ f previous g U A ih =>
   rw [localRouteTerms_extend]
   change AlignedLocalRungData Z Y _ (previous.budgets (StochasticKernel.comp A Q) ++
    [(rowTVNorm (arrivalError f previous.stagedStoch U),fiberDiameter f (StochasticKernel.comp A Q).val)])
   apply AlignedLocalRungData.append (ih (StochasticKernel.comp A Q))
   exact .cons f (arrivalError f previous.stagedStoch U) (StochasticKernel.comp A Q).val rfl
    (arrivalError_balanced f previous.stagedStoch U) (rowTVNorm_bound _) (rowTVNorm_nonneg _)
    (fiberDiameter_bound _ _) (fiberDiameter_nonneg _ _) .nil

theorem budgets_count {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) {Y : Type v} [Fintype Y] (Q : StochasticKernel Z Y) :
 (T.budgets Q).length=T.insertionCount := by
 induction T generalizing Q with
 | start => rfl
 | @extend X W _ _ _ _ f previous g U A ih =>
   change (previous.budgets (StochasticKernel.comp A Q) ++
    [(rowTVNorm (arrivalError f previous.stagedStoch U),fiberDiameter f (StochasticKernel.comp A Q).val)]).length=previous.insertionCount+1
   simp only [List.length_append,List.length_singleton,ih]

/-- Genuine arbitrary finite Q19a accumulation, derived from actual rungs. -/
theorem actual_multirung {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) :
 kernelListSum (T.lower.localRouteTerms f.qKernel)=T.lower.routeDifference f.qKernel ∧
 rowTVNorm (T.lower.routeDifference f.qKernel) ≤ localProductBudget (T.budgets f.stochasticKernel) ∧
 (∀ z,0 ≤ cancellationGapAt (T.lower.localRouteTerms f.qKernel) z) := by
 have hd := T.generated_rung_data f.stochasticKernel
 have hs := T.lower.DLC_T10_multirung_telescoping_and_accumulation f.qKernel _ hd.toProducts
 exact ⟨hs.1,rowTVNorm_le _ _ hd.budget_nonnegative hs.2.1,hs.2.2⟩

end Tower
end SixBirdsQGGR.Routes.NestedTower
