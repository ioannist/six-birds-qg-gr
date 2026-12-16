import SixBirdsQGGR.Process.CalibratedReconstruction

/-! Measurable probability kernels on actual physical feedback strategies.
The matrices' measurability is derived from real native event probabilities,
not supplied. All varying physical carriers and both orders remain admitted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Feedback.NativeSelector
open LocalOperation UnitaryPorts

variable {X : Type} [MeasurableSpace X]
  {A₀ A₁ B₀ B₁ F E D : X → Type}
  [∀ x,Fintype (A₀ x)] [∀ x,Fintype (A₁ x)] [∀ x,Fintype (B₀ x)] [∀ x,Fintype (B₁ x)]
  [∀ x,Fintype (F x)] [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (A₀ x)] [∀ x,DecidableEq (A₁ x)]
  [∀ x,DecidableEq (B₀ x)] [∀ x,DecidableEq (B₁ x)]
  [∀ x,DecidableEq (F x)] [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (C : ∀ x,Context (A₀ x) (A₁ x) (B₀ x) (B₁ x) (F x) (E x) (D x))
  (reverse : X → Bool)

variable (da : ∀ x,History Qubit Qubit → History (A₀ x) (A₁ x))
  (db : ∀ x,History Qubit Qubit → History (B₀ x) (B₁ x))
  (ha : ∀ x,DeclaredTrusted (C x).aIn (C x).aOut (da x))
  (hb : ∀ x,DeclaredTrusted (C x).bIn (C x).bOut (db x))


variable (hp : ∀ (r : ProductFrame.Settings) (a b : Qubit),
  Measurable (fun x => (orderedProbability (C x) (da x) (db x) (reverse x) r a b 0).re))
include ha hb hp

theorem family_measurable (a b : Qubit) : Measurable (Selector.family C reverse a b) := by
  apply (CalibratedObservation.measurable_iff_real_probabilities a b
    (Selector.family C reverse a b) (fun x => ordered_positive (C x) (reverse x) a b)).mpr
  intro r
  have he : (fun x => (orderedProbability (C x) (da x) (db x) (reverse x) r a b 0).re)=
      fun x => (MeasurementReturn.probability r a b 0 (Selector.family C reverse a b x)).re := by
    funext x
    rw [ordered_probability_return (C x) (da x) (db x) (ha x) (hb x)]
    rfl
  rw [← he]
  exact hp r a b

omit hp [MeasurableSpace X] in
theorem native_column_reconstruction (x : X) (a b : Qubit) :
    CalibratedObservation.reconstructReal a b
      (fun r => (orderedProbability (C x) (da x) (db x) (reverse x) r a b 0).re)=
        Selector.family C reverse a b x := by
  simp only [ordered_probability_return (C x) (da x) (db x) (ha x) (hb x)]
  exact CalibratedObservation.reconstruct_real_return a b _ (ordered_positive (C x) (reverse x) a b)

omit hp in
theorem family_measurable_iff_kernel :
    (∀ a b,Measurable (Selector.family C reverse a b)) ↔
      ∀ (r : ProductFrame.Settings) (a b : Qubit),
        Measurable (fun x => (orderedProbability (C x) (da x) (db x) (reverse x) r a b 0).re) := by
  constructor
  · intro hm r a b
    have h := (CalibratedObservation.measurable_iff_real_probabilities a b
      (Selector.family C reverse a b) (fun x => ordered_positive (C x) (reverse x) a b)).mp (hm a b) r
    simpa only [ordered_probability_return (C _) (da _) (db _) (ha _) (hb _)] using h
  · intro h a b
    exact family_measurable C reverse da db ha hb h a b

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem family_integrable (a b : Qubit) : Integrable (Selector.family C reverse a b) μ :=
  Selector.family_integrable (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) a b

theorem barycenter_positive (a b : Qubit) :
    (Comb.Selector.barycenter μ (Selector.family C reverse a b)).PosSemidef :=
  Selector.barycenter_positive (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) a b

theorem barycenter_cone (a b : Qubit) : CausalCone (Comb.Selector.barycenter μ (Selector.family C reverse a b)) :=
  Selector.barycenter_cone (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) a b

theorem barycenter_trace (a b : Qubit) : Matrix.trace (Comb.Selector.barycenter μ (Selector.family C reverse a b))=4 :=
  Selector.barycenter_trace (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) a b

theorem probability_integrable (r : ProductFrame.Settings) (a b f : Qubit) :
    Integrable (fun x => orderedProbability (C x) (da x) (db x) (reverse x) r a b f) μ :=
  Selector.probability_integrable (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb r a b f

theorem average_probability_return (r : ProductFrame.Settings) (a b f : Qubit) :
    Selector.averageProbability C reverse da db μ r a b f=
      MeasurementReturn.probability r a b f (Comb.Selector.barycenter μ (Selector.family C reverse a b)) :=
  Selector.average_probability_return (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb r a b f

theorem average_statistic_return (H : CMatrix Wire Wire) :
    Selector.averageStatistic C reverse da db μ H=
      MeasurementReturn.measured H (Comb.Selector.barycenter μ (Selector.family C reverse 0 0)) :=
  Selector.average_statistic_return (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb H

theorem average_probability_nonnegative (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ Selector.averageProbability C reverse da db μ r a b f :=
  Selector.average_probability_nonnegative (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb r a b f

theorem average_normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,Selector.averageProbability C reverse da db μ r a b f)=1 :=
  Selector.average_normalized (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb r

theorem average_probability_law (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ Selector.averageProbability C reverse da db μ r a b f ∧ Selector.averageProbability C reverse da db μ r a b f ≤ 1 :=
  Selector.average_probability_law (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb r a b f

theorem average_witness_integral : Selector.averageStatistic C reverse da db μ WitnessModel.witness=
    ∫ x,orderedStatistic (C x) (da x) (db x) (reverse x) WitnessModel.witness ∂μ :=
  Selector.average_witness_integral (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb 

theorem average_witness_nonnegative : 0 ≤ Selector.averageStatistic C reverse da db μ WitnessModel.witness :=
  Selector.average_witness_nonnegative (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb 

theorem no_reference_witness : Selector.averageStatistic C reverse da db μ WitnessModel.witness≠-(1/16:ℂ) :=
  Selector.no_reference_witness (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb 

theorem no_reference_table : ¬∀ (r : ProductFrame.Settings) (a b f : Qubit),
    Selector.averageProbability C reverse da db μ r a b f=
      MeasurementReturn.probability r a b f WitnessModel.coherent :=
  Selector.no_reference_table (μ:=μ) C reverse (family_measurable C reverse da db ha hb hp) da db ha hb 

end SixBirdsQGGR.Process.Feedback.NativeSelector
