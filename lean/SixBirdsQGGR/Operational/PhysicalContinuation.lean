import SixBirdsQGGR.Operational.ExperimentFuture
import SixBirdsQGGR.Process.FinalTomographicInstrument
import SixBirdsQGGR.Process.TomographyFaithful

/-! Physical equivalence is defined by actual native event masses, before the
matrix representation of its quotient. Tests range over all trusted lab words
and their public outcomes, and every realized joint-final tomography report.
Raw protocol schedules are metadata of histories, not of physical classes.
The represented image here is only the generated image; independent image
recognition, native ancillary closure and full parent returns are separate. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical
open Process InstrumentTrees TrustedLab
set_option maxHeartbeats 400000

def retune (e : Experiment) (P Q : List Symbol) : Experiment :=
  { e with schedule := { e.schedule with left := P, right := Q } }

theorem retune_selected (e : Experiment) (P Q : List Symbol) (l : FinalReports e) :
    selected (retune e P Q) l = selected e l := rfl

def observe (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : ℝ :=
  History.Output.treeMass (FinalTomography.protocol r) (FinalTomography.leaf r o)
    (output (retune x.experiment P Q) w v x.report)

theorem observe_effect (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : observe x P Q w v r o =
      probability (retune x.experiment P Q) w v x.report (LocalFrame.finalEffect r o) :=
  FinalTomography.native_mass_return r o _

theorem observe_return (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : observe x P Q w v r o =
      (bornFinal (wordChoi P w) (wordChoi Q v) (LocalFrame.finalEffect r o) x.raw).re := by
  rw [observe_effect,probability_return]
  rfl

theorem observe_bounds (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : 0 ≤ observe x P Q w v r o ∧ observe x P Q w v r o ≤ 1 := by
  rw [observe_effect]
  exact probability_bounds (retune x.experiment P Q) (LocalFrame.finalEffect r)
    (LocalFrame.final_positive r) (LocalFrame.final_complete r) w v x.report o

theorem observe_normalized (e : Experiment) (P Q : List Symbol) (r : LocalFrame.Setting) :
    (∑ w : Outcomes P, ∑ v : Outcomes Q, ∑ l : FinalReports e, ∑ o : Qubit,
      observe ⟨e,l⟩ P Q w v r o) = 1 := by
  simp_rw [observe_effect]
  exact probability_normalized (retune e P Q) _ (LocalFrame.final_complete r)

theorem calibration_return (x : PublicState) (r : ProductFrame.Settings) (a b c : Qubit) :
    observe x [.tomography r.1] [.tomography r.2.1] (a,()) (b,()) r.2.2 c =
      (MeasurementReturn.probability r a b c x.raw).re := by
  rw [observe_return,singleton_choi,singleton_choi,tomography_choi,tomography_choi]
  rfl

def Equivalent (x y : PublicState) : Prop :=
  ∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit),
    observe x P Q w v r o = observe y P Q w v r o

theorem equivalent_iff_raw (x y : PublicState) : Equivalent x y ↔ x.raw = y.raw := by
  constructor
  · intro h
    apply (TomographyFaithful.selected_real_iff _ _ x.positive y.positive).mp
    intro r
    simpa only [calibration_return] using h [.tomography r.1] [.tomography r.2.1] (0,()) (0,()) r.2.2 0
  · intro h P Q w v r o
    rw [observe_return,observe_return,h]

def behaviour : Setoid PublicState where
  r := Equivalent
  iseqv := ⟨fun _ _ _ _ _ _ _ => rfl,
    fun h P Q w v r o => (h P Q w v r o).symm,
    fun h g P Q w v r o => (h P Q w v r o).trans (g P Q w v r o)⟩

abbrev State := Quotient behaviour
def state (x : PublicState) : State := Quotient.mk behaviour x

def matrix : State → CMatrix Wire Wire :=
  Quotient.lift PublicState.raw (fun x y h => (equivalent_iff_raw x y).mp h)

theorem matrix_state (x : PublicState) : matrix (state x) = x.raw := rfl

theorem state_eq_iff (x y : PublicState) : state x = state y ↔ Equivalent x y :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound PublicState behaviour x y h⟩

theorem matrix_injective : Function.Injective matrix := by
  intro s t
  induction s using Quotient.inductionOn with
  | h x =>
    induction t using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound ((equivalent_iff_raw x y).mpr h)

theorem matrix_positive (s : State) : (matrix s).PosSemidef := by
  induction s using Quotient.inductionOn with | h x => exact x.positive

def event (s : State) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : ℝ :=
  Quotient.lift (fun x => observe x P Q w v r o) (fun x y h => (show Equivalent x y from h) P Q w v r o) s

theorem event_state (x : PublicState) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : event (state x) P Q w v r o = observe x P Q w v r o := rfl

theorem event_return (s : State) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : event s P Q w v r o =
      (bornFinal (wordChoi P w) (wordChoi Q v) (LocalFrame.finalEffect r o) (matrix s)).re := by
  induction s using Quotient.inductionOn with | h x => exact observe_return x P Q w v r o

theorem event_bounds (s : State) (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : 0 ≤ event s P Q w v r o ∧ event s P Q w v r o ≤ 1 := by
  induction s using Quotient.inductionOn with | h x => exact observe_bounds x P Q w v r o

theorem events_faithful (s t : State) :
    (∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit),
      event s P Q w v r o = event t P Q w v r o) ↔ s = t := by
  constructor
  · induction s using Quotient.inductionOn with
    | h x =>
      induction t using Quotient.inductionOn with
      | h y =>
        intro h
        exact (state_eq_iff x y).mpr h
  · rintro rfl P Q w v r o
    rfl

def advance (s : State) (T : Protocol) (l : Leaves T) : State :=
  Quotient.lift (fun x : PublicState => state (x.advance (fun _ => T) l)) (by
    intro x y h
    apply Quotient.sound
    apply (equivalent_iff_raw _ _).mpr
    rw [PublicState.advance_raw,PublicState.advance_raw,(equivalent_iff_raw x y).mp h]) s

theorem advance_state (x : PublicState) (T : Protocol) (l : Leaves T) :
    advance (state x) T l = state (x.advance (fun _ => T) l) := rfl

theorem advance_return (s : State) (T : Protocol) (l : Leaves T) :
    matrix (advance s T l) = InstrumentTrees.branch T l (matrix s) := by
  induction s using Quotient.inductionOn with | h x => exact PublicState.advance_raw x (fun _ => T) l

theorem future_equivalent (x y : PublicState) (h : Equivalent x y) (T : Protocol) (l : Leaves T) :
    Equivalent (x.advance (fun _ => T) l) (y.advance (fun _ => T) l) := by
  apply (equivalent_iff_raw _ _).mpr
  rw [PublicState.advance_raw,PublicState.advance_raw,(equivalent_iff_raw x y).mp h]

theorem all_future_events_iff (x y : PublicState) :
    (∀ (T : Protocol) (l : Leaves T),
      Equivalent (x.advance (fun _ => T) l) (y.advance (fun _ => T) l)) ↔ Equivalent x y := by
  constructor
  · intro h
    apply (equivalent_iff_raw x y).mpr
    have he := (equivalent_iff_raw _ _).mp (h .stop ())
    simpa only [PublicState.advance_raw,branch_stop] using he
  · intro h T l
    exact future_equivalent x y h T l

end SixBirdsQGGR.Operational.Experiments.Physical
