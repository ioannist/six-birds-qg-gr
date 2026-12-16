import SixBirdsQGGR.Completion.TransportWindow

/-! The same laboratories and detector positions are used at every
strength. Time is measured from the arrival at the laboratories. At
zero strength equal times use the same local ordering convention. -/
noncomputable section
set_option smartUnfolding false
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

open Mediation.Classification

def firedAt (s : ForceSource) (b : ℝ) (c i : Qubit) (a d : LocalPrimitive) :=
  if instant s b c i 0 ≤ instant s b c i 1 then d.matrix * a.matrix
  else a.matrix * d.matrix

def byArrival (s : ForceSource) (b : ℝ) (u : TemporalSource) (c : Qubit) :=
  firedAt s b c 0 u.a1 u.b1 ⊗ₖ firedAt s b c 1 u.a2 u.b2

theorem same_sort (s : ForceSource) (b : ℝ) (u : TemporalSource) :
    byArrival s b u = byTime s b u := by
  funext c
  simp only [byArrival,firedAt,shifted,add_le_add_iff_right,byTime,fired]

def arrivalOp (s : ForceSource) (b : ℝ) (u : TemporalSource) :=
  ControlledSchur.controlled (byArrival s b u)

theorem at_arrival (s : ForceSource) (u : TemporalSource) :
    arrivalOp s 1 u = clockOp s u := by
  rw [arrivalOp,same_sort,clockOp]

theorem common_order (s : ForceSource) (u : TemporalSource) (c : Qubit) :
    byArrival s 0 u c = orderBranch u 0 := by
  rw [same_sort,off_order]

def atLab (s : ForceSource) (b : ℝ) (c i j : Qubit) : Point :=
  (instant s b c i j,fun k => if k = 0 then (clockSite i j).1 else 0)

def schedule (s : ForceSource) (b : ℝ) (c : Qubit) : Event → Point
  | .a1 => atLab s b c 0 0
  | .b1 => atLab s b c 0 1
  | .a2 => atLab s b c 1 0
  | .b2 => atLab s b c 1 1
  | .c1 => (finishTime s,fun k => if k = 0 then -10 else 0)
  | .c2 => (finishTime s,fun k => if k = 0 then 10 else 0)
  | .d => (finishTime s,fun _ => 0)

def delayed (m : Model) : Model :=
  { m with temporal := { m.temporal with events := schedule m.force 1 } }

def later (p : Point) : Point := (p.1 + 1,p.2)

theorem on_schedule (s : ForceSource) (c : Qubit) (e : Event) :
    schedule s 1 c e = later (event s c e) := by
  cases e <;> simp only [schedule,atLab,later,event,gatePoint,shifted,finishTime]

theorem shift_before (p q : Point) :
    CausalBefore (later p) (later q) ↔ CausalBefore p q := by
  simp only [CausalBefore,later,add_lt_add_iff_right,add_sub_add_right_eq_sub]

theorem shift_spacelike (p q : Point) :
    Spacelike (later p) (later q) ↔ Spacelike p q := by
  simp only [Spacelike,later,add_sub_add_right_eq_sub]

theorem delayed_zych (m : Model) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) : ZychPrimitiveLaw (delayed m).temporal := by
  obtain ⟨hop,hx,hxs,hy,hys,hj,hc,hl,hr,ha,hb,hp⟩ := zych_return m hs hu
  refine ⟨hop,hx,hxs,hy,hys,hj,hc,hl,?_,?_,?_,?_⟩
  · intro c
    simpa only [delayed,on_schedule,shift_before,retime] using hr c
  · intro c e he
    simpa only [delayed,on_schedule,shift_before,retime] using ha c e he
  · intro c e he
    simpa only [delayed,on_schedule,shift_before,retime] using hb c e he
  · intro c
    simpa only [delayed,on_schedule,shift_spacelike,retime] using hp c

/-- An ablation with simultaneous triggers cannot satisfy the strict
local ordering part of the on-source law. Its two local triggers have
one common location at each lab and feed the same detectors. -/
def OffEvents (s : ForceSource) (c : Qubit) : Prop :=
  let p := schedule s 0 c
  p .a1 = p .b1 ∧ p .a2 = p .b2 ∧
  3/8 < (p .a1).1 ∧ (p .a1).1 < 1 ∧ (p .a1).1 = (p .a2).1 ∧
  CausalBefore (p .a1) (p .c1) ∧ CausalBefore (p .a2) (p .c2) ∧
  Spacelike (p .a1) (p .a2) ∧ Spacelike (p .c1) (p .c2) ∧
  Spacelike (p .c1) (p .d) ∧ Spacelike (p .c2) (p .d)

theorem off_schedule {s : ForceSource} (hs : UnitSource s) (c : Qubit) : OffEvents s c := by
  obtain ⟨hl,hu⟩ := off_window hs
  have hd := (flight_window hs).2.2.2
  have ht : 1 - hold s * (1-fast s) < finishTime s := by linarith
  norm_num [OffEvents,schedule,atLab,clockSite,off_instant,CausalBefore,Spacelike,
    Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide,hl,hu,ht]
  all_goals repeat' first | constructor | positivity

/-- At the final common readout, include the free-ticking offsets
before, between and after the holds. Only the two stationary rates
depend on the clock label and source position. -/
def completeRecord (s : ForceSource) (b δ : ℝ) (c : Qubit) : Record :=
  fun i j => hold s * rate s b c i j + δ + hold s * rate s b (swapped c) i j

theorem equal_readings (s : ForceSource) (b δ : ℝ) (c : Qubit) :
    completeRecord s b δ c = fun _ _ => hold s * (lapse s b 26 + lapse s b 10) + δ := by
  funext i j
  simp only [completeRecord,rate,radii]
  fin_cases c <;> fin_cases j <;> norm_num [swapped] <;> ring

theorem preserves (s : ForceSource) (b δ : ℝ) (X : CMatrix Joint Joint) :
    discard (completeRecord s b δ) X = X := by
  ext i j
  rw [discard_entry,equal_readings,equal_readings,if_pos rfl]

theorem arrival_echo {s : ForceSource} (hs : UnitSource s)
    {u : TemporalSource} (hu : ZychPrimitiveLaw u) (δ : ℝ) (X : CMatrix Joint Joint) :
    discard (completeRecord s 1 δ)
        (arrivalOp s 1 u * X * (arrivalOp s 1 u)ᴴ) =
      u.operation * X * u.operationᴴ := by
  rw [preserves,at_arrival,at_power hs hu]

end SixBirdsQGGR.Completion.Gravity
