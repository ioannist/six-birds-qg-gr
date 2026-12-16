import SixBirdsQGGR.Completion.TransportEvents

/-! A common set point for the two laboratory interventions. The direct
pulse implementation at zero is the identity. In the clock ablation
the trusted laboratory gates are retained and fire in a common order.
Only the unit-strength implementations are identified with one another. -/
noncomputable section
set_option smartUnfolding false
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

structure Buffered (m : Model) : Prop where
  hs : UnitSource m.force
  potential : ∀ r : ℝ, 0 < r → m.force.potential r = -1/r
  pairEnergies : ∀ i j, energy m.force i j = if i && j then -1/100 else -1/300
  raw : ∀ (b : ℝ) (p : Pulse (Fin m.core.mediatorSize)) ρ,
    bare m.force b p * ρ * (bare m.force b p)ᴴ =
      runPulse m.force b p * ρ * (runPulse m.force b p)ᴴ
  implementedWords : ∃ l, Installed hs m.core.alphabet l ∧
    SharedImplementation m (hs := hs) l
  same : SharedWordLaw m
  legal : ZychPrimitiveLaw m.temporal
  timed : m.temporal.events = schedule m.force 1
  flight : (∀ i j, distance (clockSite i j) ((clockSite i j).1,0) < 100) ∧
    (∀ c, distance (location c) (location (swapped c)) < 100 ∧
          distance (location (swapped c)) (0,0) < 100) ∧
    2 + 100 + hold m.force + 100 < finishTime m.force ∧ 2 < finishTime m.force
  positive : 0 < slow m.force ∧ slow m.force < fast m.force ∧ fast m.force < 1
  exposureTime : 0 < hold m.force
  paths : ∀ c i j, radius c i j = if c = j then 26 else 10
  hits : ∀ b c i j t, hold m.force * rate m.force b c i j + 100 + t = threshold m.force + 1 ↔
    t = instant m.force b c i j
  early : ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c i j u δ, u ≤ hold m.force → δ ≤ 100 →
    u * rate m.force b c i j + δ < threshold m.force + 1
  window : ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c i j, 3/8 < instant m.force b c i j ∧
    instant m.force b c i j ≤ 2 ∧
    instant m.force b c i j + 100 + hold m.force + 100 < finishTime m.force
  delay : ∀ c i j, instant m.force 1 c i j = if c = j then 1 else 2
  ablated : ∀ c i j, instant m.force 0 c i j = 1 - hold m.force * (1-fast m.force)
  offEvents : ∀ c, OffEvents m.force c
  off : ∀ c, byArrival m.force 0 m.temporal c = orderBranch m.temporal 0
  on : arrivalOp m.force 1 m.temporal = m.temporal.operation
  installedOp : arrivalOp m.force 1 m.temporal = clockOp m.force m.temporal
  distinctClocks : Function.Injective (initialRecord m.force)
  commonClocks : ∀ b δ c, completeRecord m.force b δ c =
    fun _ _ => hold m.force * (lapse m.force b 26 + lapse m.force b 10) + δ
  physicalRecord : ∀ R, IsEncoding (imprint R)
  first : ∀ X i j, discard (initialRecord m.force) X i j =
    if i.1 = j.1 then X i j else 0
  noResidual : ∀ b δ X, discard (completeRecord m.force b δ) X = X
  echo : ∀ δ X, discard (completeRecord m.force 1 δ)
      (arrivalOp m.force 1 m.temporal * X * (arrivalOp m.force 1 m.temporal)ᴴ) =
      m.temporal.operation * X * m.temporal.operationᴴ

theorem buffered_implementation (m : Model) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) (hw : SharedWordLaw m) :
    Buffered (delayed m) := by
  have ht := delayed_zych m hs hu
  exact ⟨hs,fun _ => unit_potential hs,energy_law hs,shift_invisible m.force,
    shared_return (delayed m) hs ht hw,hw,ht,rfl,flight_window hs,rates hs,hold_pos hs,radii,
    crossing m.force,fun _ hb => before_arrival hs hb,fun _ hb => timing_window hs hb,
    on_instant hs,off_instant m.force,off_schedule hs,common_order m.force _,
    (at_arrival m.force _).trans (at_power hs ht),at_arrival m.force _,exposed hs,
    equal_readings m.force,imprint_valid,without_echo hs,preserves m.force,arrival_echo hs ht⟩

theorem delayed_cert (r : Row) (m : Model) (ell : Label) :
    certificate r ell (delayed m) ↔ certificate r ell m := by
  cases ell
  case join =>
    constructor
    · rintro ⟨h,a,d,t⟩
      exact ⟨h,⟨a.entries⟩,d,t⟩
    · rintro ⟨h,a,d,t⟩
      exact ⟨h,⟨a.entries⟩,d,t⟩
  all_goals exact Iff.rfl

theorem delayed_admission (r : Row) (m : Model) (h : m ∈ B r)
    (ht : ZychPrimitiveLaw (delayed m).temporal) : delayed m ∈ B r := by
  obtain ⟨ha,⟨hf,hn,hg,htm,hh⟩,ho⟩ := (compatible_return r m).mp h
  apply (compatible_return r (delayed m)).mpr
  exact ⟨ha,⟨hf,hn,hg,fun he => ⟨ht,(htm he).2⟩,hh⟩,ho⟩

theorem buffered_return (r : Row) (m : Model) (h : m ∈ B r) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) (hw : SharedWordLaw m) :
    Buffered (delayed m) ∧ delayed m ∈ B r ∧
      (∀ ell, certificate r ell (delayed m) ↔ certificate r ell m) ∧
      forceSignal (delayed m) = forceSignal m ∧
      entanglementSignal (delayed m) = entanglementSignal m ∧
      (∀ z : Fin 2, bellMass (delayed m) (delayed m).point z = bellMass m m.point z ∧
        bellScore (delayed m) (delayed m).point z = bellScore m m.point z) :=
  ⟨buffered_implementation m hs hu hw,delayed_admission r m h (delayed_zych m hs hu),delayed_cert r m,
    rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end SixBirdsQGGR.Completion.Gravity
