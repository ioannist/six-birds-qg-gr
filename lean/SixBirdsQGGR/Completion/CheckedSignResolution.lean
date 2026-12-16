import SixBirdsQGGR.Completion.CheckedJointProtocol

/-! Pointwise consequences of the original power laws. A point mass tests
an arbitrary enclosed record. It is not the sampling law. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Adequacy
open Process

def StrongOrder (m : Model) : Prop :=
  bellMass m m.point 0 = 1/2 ∧ bellScore m m.point 0 = -2 * Real.sqrt 2

def WeakOrder (m : Model) : Prop :=
  bellMass m m.point 0 = 1 ∧ ∀ z, |bellScore m m.point z| ≤ 29/20

def psd (m : Model) := predictedPSD m.spectral HybridSpectralTest.testedFrequency

structure Separated (r : Row) (m : Model) : Prop where
  fp : r.med = .pos → forceSignal m = 1
  fn : r.med = .neg → forceSignal m = 1/100
  gp : r.gie = .pos → entanglementSignal m = 1/2
  gn : r.gie = .neg → entanglementSignal m = 0
  tp : r.order = .pos → StrongOrder m
  tn : r.order = .neg → WeakOrder m
  cp : r.hybrid = .pos → psd m = 3/10^8
  cn : r.hybrid = .neg → psd m = 0

def Recovered (r q : Row) : Prop :=
  (r.med ≠ .unknown → q.med = r.med) ∧ (r.gie ≠ .unknown → q.gie = r.gie) ∧
  (r.order ≠ .unknown → q.order = r.order) ∧ (r.hybrid ≠ .unknown → q.hybrid = r.hybrid)

private def atRecord (d : Records.RawRecord) (m : Model) : Protocol where
  Outcome := Unit
  measurable := inferInstanceAs (MeasurableSpace Unit)
  law := Measure.dirac ()
  raw _ := d
  model := m
  comparator := d.comparator
  alpha := declaredAlpha
  intendedRows := Set.univ

private theorem readPoint (d : Records.RawRecord) (m : Model) (q : Row)
    (hq : Records.classify d = .valid q) (P : Row → Prop)
    (h : 1 ≤ (atRecord d m).law {x | ∃ u,
      Records.classify ((atRecord d m).raw x) = .valid u ∧ P u}) : P q := by
  by_contra hn
  have he : {x : Unit | ∃ u, Records.classify ((atRecord d m).raw x) = .valid u ∧ P u} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨u,hu,hp⟩
    exact hn ((Records.valid_row_unique d u q hu hq) ▸ hp)
  change 1 ≤ Measure.dirac () {x : Unit | ∃ u, Records.classify ((atRecord d m).raw x) =
    .valid u ∧ P u} at h
  rw [he,measure_empty] at h
  exact not_lt_of_ge h zero_lt_one

theorem signs (r : Row) (m : Model) (sep : Separated r m) (d : Records.RawRecord)
    (tested : TestsPresent r d uniformResolution) (enclosed : Records.Encloses d m)
    (q : Row) (hq : Records.classify d = .valid q) : Recovered r q := by
  let p := atRecord d m
  have pr : 1 ≤ p.law (p.Acquired r uniformResolution) := by
    have hu : p.Acquired r uniformResolution = Set.univ :=
      Set.eq_univ_of_forall fun _ => ⟨⟨q,hq⟩,tested,enclosed⟩
    rw [hu]
    exact (measure_univ (μ := Measure.dirac ())).ge
  have em : p.model = m := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro test
    cases e : r.med with
    | unknown => exact (test e).elim
    | pos =>
      refine readPoint d m q hq (fun u => u.med = .pos) ?_
      refine force_positive_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em,sep.fp e]
      norm_num [uniformResolution]
    | neg =>
      refine readPoint d m q hq (fun u => u.med = .neg) ?_
      refine force_negative_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em,sep.fn e]
      norm_num [uniformResolution]
  · intro test
    cases e : r.gie with
    | unknown => exact (test e).elim
    | pos =>
      refine readPoint d m q hq (fun u => u.gie = .pos) ?_
      refine gie_positive_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em,sep.gp e]
      norm_num [uniformResolution]
    | neg =>
      refine readPoint d m q hq (fun u => u.gie = .neg) ?_
      refine gie_negative_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em,sep.gn e]
      norm_num [uniformResolution]
  · intro test
    cases e : r.order with
    | unknown => exact (test e).elim
    | pos =>
      refine readPoint d m q hq (fun u => u.order = .pos) ?_
      refine temporal_positive_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em]
      obtain ⟨hb,hs⟩ := sep.tp e
      refine ⟨0,?_,?_⟩
      · rw [hb]
        norm_num [uniformResolution]
      · rw [hs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        norm_num [uniformResolution]
        nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    | neg =>
      refine readPoint d m q hq (fun u => u.order = .neg) ?_
      refine temporal_negative_power_of_resolution p r uniformResolution test 1 pr ?_
      rw [em]
      obtain ⟨hb,hs⟩ := sep.tn e
      refine ⟨⟨0,?_⟩,fun z => Or.inr ?_⟩
      · rw [hb]
        norm_num [uniformResolution]
      · norm_num [uniformResolution]
        linarith [hs z]
  · intro test
    cases e : r.hybrid with
    | unknown => exact (test e).elim
    | pos =>
      refine readPoint d m q hq (fun u => u.hybrid = .pos) ?_
      refine cq_positive_power_of_resolution p r uniformResolution test 1 pr ?_
      have hb := sep.cp e
      unfold psd at hb
      rw [em,hb]
      norm_num [uniformResolution]
    | neg =>
      refine readPoint d m q hq (fun u => u.hybrid = .neg) ?_
      refine cq_negative_power_of_resolution p r uniformResolution test 1 pr ?_
      have hb := sep.cn e
      unfold psd at hb
      rw [em,hb]
      norm_num [uniformResolution]

end SixBirdsQGGR.Completion.Assay
