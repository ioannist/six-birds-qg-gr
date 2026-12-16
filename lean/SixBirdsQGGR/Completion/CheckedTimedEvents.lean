import SixBirdsQGGR.Completion.CheckedEchoOperation

/-! Supply the time of each event from the clock readings. The old lab
and detector locations are kept. Late readouts allow the entire echo. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

def gatePoint (s : ForceSource) (c i j : Qubit) : Point :=
  (trigger s 1 c i j,fun k => if k = 0 then (clockSite i j).1 else 0)

def event (s : ForceSource) (c : Qubit) : Event → Point
  | .a1 => gatePoint s c 0 0
  | .b1 => gatePoint s c 0 1
  | .a2 => gatePoint s c 1 0
  | .b2 => gatePoint s c 1 1
  | .c1 => (finalTime s,fun k => if k = 0 then -10 else 0)
  | .c2 => (finalTime s,fun k => if k = 0 then 10 else 0)
  | .d => (finalTime s,fun _ => 0)

def retime (m : Model) : Model :=
  { m with temporal := { m.temporal with events := event m.force } }

theorem zych_return (m : Model) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) : ZychPrimitiveLaw (retime m).temporal := by
  obtain ⟨hop,hx,hxs,hy,hys,hj,hc,hl,_⟩ := hu
  refine ⟨hop,hx,hxs,hy,hys,hj,hc,hl,?_,?_,?_,?_⟩
  · intro c
    dsimp only [retime,CausalBefore]
    fin_cases c <;> norm_num [event,gatePoint,reversal hs,clockSite,Fin.sum_univ_three]
  · intro c e he
    have h := (transport hs).2.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    dsimp only [retime,CausalBefore]
    rcases he with rfl|rfl <;> fin_cases c <;>
      norm_num [event,gatePoint,reversal hs,clockSite,Fin.sum_univ_three] <;>
      constructor <;> first | linarith | positivity
  · intro c e he
    have h := (transport hs).2.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    dsimp only [retime,CausalBefore]
    rcases he with rfl|rfl <;> fin_cases c <;>
      norm_num [event,gatePoint,reversal hs,clockSite,Fin.sum_univ_three] <;>
      constructor <;> first | linarith | positivity
  · intro c
    dsimp only [retime,Spacelike]
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> fin_cases c <;>
        norm_num [event,gatePoint,reversal hs,clockSite,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
    all_goals norm_num [event,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]

end SixBirdsQGGR.Completion.Gravity
