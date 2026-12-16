import SixBirdsQGGR.Routes.NestedTower.Maxima

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.NestedTower
open SixBirdsQGGR.Imported.RealTower
universe u v

/-- The index is the actual cumulative reached lens. Every extension supplies
an actual reached coarsening, supported stochastic prototype and next segment. -/
inductive Tower (Z : Type u) [Fintype Z] [DecidableEq Z] :
 {X : Type u} → [Fintype X] → [DecidableEq X] → ReachedLens Z X → Type (u+1)
 | start {X : Type u} [Fintype X] [DecidableEq X]
   (f : ReachedLens Z X) (A : StochasticKernel Z Z) : Tower Z f
 | extend {X Y : Type u} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
   {f : ReachedLens Z X} (previous : Tower Z f) (g : ReachedLens X Y)
   (U : BlockLift Z X f) (A : StochasticKernel Z Z) : Tower Z (f.«then» g)

variable {Z : Type u} [Fintype Z] [DecidableEq Z]

def projectionStoch {X : Type u} [Fintype X] [DecidableEq X]
 (f : ReachedLens Z X) (U : BlockLift Z X f) : StochasticKernel Z Z :=
 StochasticKernel.comp f.stochasticKernel U.kernel

def macroStep {X Y : Type u} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
 {f : ReachedLens Z X} (previous : StochasticKernel Z X) (g : ReachedLens X Y)
 (U : BlockLift Z X f) (A : StochasticKernel Z Z) : StochasticKernel Z Y :=
 StochasticKernel.comp (StochasticKernel.comp previous
  (StochasticKernel.comp (StochasticKernel.comp U.kernel A) f.stochasticKernel)) g.stochasticKernel

namespace Tower

def lower {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : MultiRungPrefix Z := by
 induction T with
 | start f A => exact .start A.val
 | extend previous g U A ih => exact .extend ih (reconstructionProjection _ U) A.val

def insertionCount {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : ℕ := by
 induction T with
 | start => exact 0
 | extend previous g U A ih => exact ih+1

def directStoch {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : StochasticKernel Z Z := by
 induction T with
 | start f A => exact A
 | extend previous g U A ih => exact StochasticKernel.comp ih A

def stagedStoch {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : StochasticKernel Z Z := by
 induction T with
 | start f A => exact A
 | extend previous g U A ih =>
   exact StochasticKernel.comp (StochasticKernel.comp ih (projectionStoch _ U)) A

/-- Literal macro staging, with every intermediate macro return retained. -/
def macroRoute {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : StochasticKernel Z X := by
 induction T with
 | start f A => exact StochasticKernel.comp A f.stochasticKernel
 | extend previous g U A ih => exact macroStep ih g U A

theorem lower_direct {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : T.lower.direct=T.directStoch.val := by
 induction T with
 | start => rfl
 | extend previous g U A ih =>
   change kernelComp previous.lower.direct A.val=kernelComp previous.directStoch.val A.val
   rw [ih]

theorem lower_staged {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : T.lower.sequential=T.stagedStoch.val := by
 induction T with
 | start => rfl
 | extend previous g U A ih =>
   change kernelComp (kernelComp previous.lower.sequential (reconstructionProjection _ U)) A.val=
    kernelComp (kernelComp previous.stagedStoch.val (projectionStoch _ U).val) A.val
   rw [ih]
   rfl

theorem macroRoute_return {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) : T.macroRoute.val=T.lower.sequentialRoute f.qKernel := by
 induction T with
 | start f A => rfl
 | @extend X Y _ _ _ _ f previous g U A ih =>
   change (macroStep previous.macroRoute g U A).val=
    kernelComp (kernelComp (kernelComp previous.lower.sequential (reconstructionProjection f U)) A.val)
     (f.«then» g).qKernel
   simp only [macroStep,StochasticKernel.comp_val,ih,MultiRungPrefix.sequentialRoute]
   simp only [ReachedLens.stochasticKernel,reconstructionProjection,← ReachedLens.qKernel_then,kernelComp_assoc]

theorem local_terms_count {X : Type u} [Fintype X] [DecidableEq X] {f : ReachedLens Z X}
 (T : Tower Z f) {Y : Type v} (Q : Kernel Z Y) : (T.lower.localRouteTerms Q).length=T.insertionCount := by
 induction T with
 | start => rfl
 | extend previous g U A ih =>
   simpa [lower,MultiRungPrefix.localRouteTerms,MultiRungPrefix.localPrefixTerms,insertionCount] using ih

end Tower
end SixBirdsQGGR.Routes.NestedTower
