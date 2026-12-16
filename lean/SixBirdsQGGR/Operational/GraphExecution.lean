import SixBirdsQGGR.Operational.GraphCuts
import SixBirdsQGGR.Operational.FiniteReports

/-! Serial quantum execution and its exact interchange return. The abstract
swap theorem exposes its commuting premise; actual tensor interchange in
DisjointOperations proves that premise on disjoint local placements. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.Graph
open Process Process.LocalOperation
variable {V H:Type} [Fintype H] [DecidableEq H]

def execute (op:V → History H H) : List V → CMatrix H H → CMatrix H H
  | [],X => X
  | v::vs,X => execute op vs ((op v).output X)

theorem execute_append (op:V → History H H) (l m:List V) (X:CMatrix H H) :
    execute op (l++m) X=execute op m (execute op l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons v vs ih => exact ih _

def channel (op:V → History H H) : List V → History H H
  | [] => Controller.identityHistory H
  | v::vs => compose (channel op vs) (op v)

theorem channel_output (op:V → History H H) (l:List V) (X:CMatrix H H) :
    (channel op l).output X=execute op l X := by
  induction l generalizing X with
  | nil => exact Controller.identity_output X
  | cons v vs ih => rw [channel,compose_output,ih]; rfl

theorem channel_complete (op:V → History H H) (hc:∀ v,(op v).complete) (l:List V) :
    (channel op l).complete := by
  induction l with
  | nil => exact Controller.identity_complete (I:=H)
  | cons v vs ih => exact compose_complete _ _ ih (hc v)

theorem execute_congr (op f:V → History H H) (l:List V)
    (he:∀ v∈l,op v=f v) (X:CMatrix H H) : execute op l X=execute f l X := by
  induction l generalizing X with
  | nil => rfl
  | cons v vs ih =>
    simp only [execute,he v (by simp)]
    exact ih (fun w hw => he w (by simp [hw])) _

theorem Swaps.execute_return [PartialOrder V] (op:V → History H H)
    (hc:∀ a b,Independent a b → ∀ X,(op b).output ((op a).output X)=
      (op a).output ((op b).output X)) {l m:List V} (hs:Swaps l m) (X:CMatrix H H) :
    execute op l X=execute op m X := by
  induction hs generalizing X with
  | refl => rfl
  | swap a b l hi => simp only [execute,hc a b hi]
  | cons a h ih => exact ih _
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ X).trans (ih₂ X)

theorem Schedule.execute_return [Fintype V] [PartialOrder V]
    (T U:Schedule V) (op:V → History H H)
    (hc:∀ a b,Independent a b → ∀ X,(op b).output ((op a).output X)=
      (op a).output ((op b).output X)) (X:CMatrix H H) :
    execute op T.word X=execute op U.word X :=
  (T.connected U).execute_return op hc X

end SixBirdsQGGR.Operational.Graph
