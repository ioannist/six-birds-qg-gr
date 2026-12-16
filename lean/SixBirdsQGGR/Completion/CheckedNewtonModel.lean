import SixBirdsQGGR.Completion.CheckedTimedEvents

/-! The two experiments live on the same finite model. The law below is
sufficient to realize the completed instructions with ideal local mode
sorting and isolated static holds. It does not infer a cause from a score
and does not introduce new queries at intermediate times. -/
noncomputable section
set_option smartUnfolding false
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

structure Sourced (m : Model) : Prop where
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
  timed : m.temporal.events = event m.force
  flight : (∀ i j, distance (clockSite i j) ((clockSite i j).1,0) < 100) ∧
    (∀ c, distance (location c) (location (swapped c)) < 100 ∧
          distance (location (swapped c)) (0,0) < 100) ∧
    1 + 100 + hold m.force + 100 < finalTime m.force ∧ 1 < finalTime m.force
  positive : 0 < slow m.force ∧ slow m.force < fast m.force ∧ fast m.force < 1
  exposureTime : 0 < hold m.force
  paths : ∀ c i j, radius c i j = if c = j then 26 else 10
  hits : ∀ c i j t, hold m.force * rate m.force 1 c i j + 100 + t = threshold m.force ↔
    t = trigger m.force 1 c i j
  delay : ∀ c i j, trigger m.force 1 c i j = if c = j then 0 else 1
  ablated : ∀ c i j, trigger m.force 0 c i j = threshold m.force - (hold m.force + 100)
  off : ∀ c, byTime m.force 0 m.temporal c = orderBranch m.temporal 0
  on : clockOp m.force m.temporal = m.temporal.operation
  distinctClocks : Function.Injective (initialRecord m.force)
  commonClocks : ∀ c, echoRecord m.force c =
    fun _ _ => hold m.force * (fast m.force + slow m.force)
  physicalRecord : ∀ R, IsEncoding (imprint R)
  first : ∀ X i j, discard (initialRecord m.force) X i j =
    if i.1 = j.1 then X i j else 0
  echo : ∀ X, discard (echoRecord m.force)
      (clockOp m.force m.temporal * X * (clockOp m.force m.temporal)ᴴ) =
      m.temporal.operation * X * m.temporal.operationᴴ

theorem implements (m : Model) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) (hw : SharedWordLaw m) :
    Sourced (retime m) := by
  have ht := zych_return m hs hu
  exact ⟨hs,fun _ => unit_potential hs,energy_law hs,shift_invisible m.force,
    shared_return (retime m) hs ht hw,hw,ht,rfl,transport hs,rates hs,hold_pos hs,radii,
    hit m.force 1,reversal hs,no_delay m.force,off_order m.force _,at_power hs ht,
    exposed hs,erased m.force,imprint_valid,without_echo hs,echo_action hs ht⟩

theorem same_cert (r : Row) (m : Model) (ell : Label) :
    certificate r ell (retime m) ↔ certificate r ell m := by
  cases ell
  case join =>
    constructor
    · rintro ⟨h,a,d,t⟩
      exact ⟨h,⟨a.entries⟩,d,t⟩
    · rintro ⟨h,a,d,t⟩
      exact ⟨h,⟨a.entries⟩,d,t⟩
  all_goals exact Iff.rfl

theorem retimed_admission (r : Row) (m : Model) (h : m ∈ B r)
    (ht : ZychPrimitiveLaw (retime m).temporal) : retime m ∈ B r := by
  obtain ⟨ha,⟨hf,hn,hg,htm,hh⟩,ho⟩ := (compatible_return r m).mp h
  apply (compatible_return r (retime m)).mpr
  exact ⟨ha,⟨hf,hn,hg,fun he => ⟨ht,(htm he).2⟩,hh⟩,ho⟩

theorem source_return (r : Row) (m : Model) (h : m ∈ B r) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) (hw : SharedWordLaw m) :
    Sourced (retime m) ∧ retime m ∈ B r ∧
      (∀ ell, certificate r ell (retime m) ↔ certificate r ell m) ∧
      forceSignal (retime m) = forceSignal m ∧
      entanglementSignal (retime m) = entanglementSignal m ∧
      (∀ z : Fin 2, bellMass (retime m) (retime m).point z = bellMass m m.point z ∧
        bellScore (retime m) (retime m).point z = bellScore m m.point z) :=
  ⟨implements m hs hu hw,retimed_admission r m h (zych_return m hs hu),same_cert r m,
    rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end SixBirdsQGGR.Completion.Gravity
