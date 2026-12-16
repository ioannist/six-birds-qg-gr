import SixBirdsQGGR.Process.FeedbackNormalization

/-! Setting-independent probability selectors over actual physical feedback
strategies in both orders. All physical and memory carriers may vary with the
selector. A report-frozen barycenter returns each fixed outcome column; only
the 00 column is used by the witness, not the entire feedback table. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Feedback.Selector
open LocalOperation UnitaryPorts

def probabilityLinear (r : ProductFrame.Settings) (a b f : Qubit) :
    CMatrix Wire Wire →ₗ[ℂ] ℂ := Comb.Selector.traceProduct
      (ProductFrame.test (LocalFrame.instrument r.1 a) (LocalFrame.instrument r.2.1 b)
        (LocalFrame.finalEffect r.2.2 f))

theorem probability_linear_return (r : ProductFrame.Settings) (a b f : Qubit) (W : CMatrix Wire Wire) :
    probabilityLinear r a b f W=MeasurementReturn.probability r a b f W :=
  (ProductFrame.born_return _ _ _ _).symm

variable {X : Type} [MeasurableSpace X]
  {A₀ A₁ B₀ B₁ F E D : X → Type}
  [∀ x,Fintype (A₀ x)] [∀ x,Fintype (A₁ x)] [∀ x,Fintype (B₀ x)] [∀ x,Fintype (B₁ x)]
  [∀ x,Fintype (F x)] [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (A₀ x)] [∀ x,DecidableEq (A₁ x)]
  [∀ x,DecidableEq (B₀ x)] [∀ x,DecidableEq (B₁ x)]
  [∀ x,DecidableEq (F x)] [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (C : ∀ x,Context (A₀ x) (A₁ x) (B₀ x) (B₁ x) (F x) (E x) (D x))
  (reverse : X → Bool)

def family (a b : Qubit) : X → CMatrix Wire Wire := fun x => orderedMatrix (C x) (reverse x) a b

variable {μ : Measure X} [IsProbabilityMeasure μ]
  (hm : ∀ a b,Measurable (family C reverse a b))

include hm

theorem family_integrable (a b : Qubit) : Integrable (family C reverse a b) μ :=
  Comb.Selector.integrable (hm a b)
    (Filter.Eventually.of_forall fun x => ordered_positive (C x) (reverse x) a b)
    (Filter.Eventually.of_forall fun x => ordered_trace (C x) (reverse x) a b)

theorem barycenter_positive (a b : Qubit) :
    (Comb.Selector.barycenter μ (family C reverse a b)).PosSemidef :=
  Comb.Selector.barycenter_positive (family_integrable (μ:=μ) C reverse hm a b)
    (Filter.Eventually.of_forall fun x => ordered_positive (C x) (reverse x) a b)

theorem barycenter_cone (a b : Qubit) : CausalCone (Comb.Selector.barycenter μ (family C reverse a b)) :=
  Comb.Selector.probability_selector_cone (hm a b)
    (Filter.Eventually.of_forall fun x => ordered_positive (C x) (reverse x) a b)
    (Filter.Eventually.of_forall fun x => ordered_order (C x) (reverse x) a b)
    (Filter.Eventually.of_forall fun x => ordered_trace (C x) (reverse x) a b)

theorem barycenter_trace (a b : Qubit) : Matrix.trace (Comb.Selector.barycenter μ (family C reverse a b))=4 :=
  Comb.Selector.barycenter_trace (family_integrable (μ:=μ) C reverse hm a b)
    (Filter.Eventually.of_forall fun x => ordered_trace (C x) (reverse x) a b)

variable (da : ∀ x,History Qubit Qubit → History (A₀ x) (A₁ x))
  (db : ∀ x,History Qubit Qubit → History (B₀ x) (B₁ x))
  (ha : ∀ x,DeclaredTrusted (C x).aIn (C x).aOut (da x))
  (hb : ∀ x,DeclaredTrusted (C x).bIn (C x).bOut (db x))

def averageProbability (μ : Measure X) (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  ∫ x,orderedProbability (C x) (da x) (db x) (reverse x) r a b f ∂μ

def averageStatistic (μ : Measure X) (H : CMatrix Wire Wire) : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*averageProbability C reverse da db μ r 0 0 0

include ha hb

theorem probability_integrable (r : ProductFrame.Settings) (a b f : Qubit) :
    Integrable (fun x => orderedProbability (C x) (da x) (db x) (reverse x) r a b f) μ := by
  have hi := MatrixIntegral.linear_integrable (probabilityLinear r a b f)
    (family_integrable (μ:=μ) C reverse hm a b)
  apply hi.congr
  filter_upwards [] with x
  rw [probability_linear_return]
  exact (ordered_probability_return (C x) (da x) (db x) (ha x) (hb x) (reverse x) r a b f).symm

theorem average_probability_return (r : ProductFrame.Settings) (a b f : Qubit) :
    averageProbability C reverse da db μ r a b f=
      MeasurementReturn.probability r a b f (Comb.Selector.barycenter μ (family C reverse a b)) := by
  have h := MatrixIntegral.linear_return (probabilityLinear r a b f)
    (family_integrable (μ:=μ) C reverse hm a b)
  simp only [probability_linear_return] at h
  rw [averageProbability,Comb.Selector.barycenter,h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    ordered_probability_return (C x) (da x) (db x) (ha x) (hb x) (reverse x) r a b f

theorem average_statistic_return (H : CMatrix Wire Wire) :
    averageStatistic C reverse da db μ H=
      MeasurementReturn.measured H (Comb.Selector.barycenter μ (family C reverse 0 0)) := by
  simp only [averageStatistic,MeasurementReturn.measured,average_probability_return (μ:=μ) C reverse hm da db ha hb]

theorem average_probability_nonnegative (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ averageProbability C reverse da db μ r a b f := by
  rw [average_probability_return (μ:=μ) C reverse hm da db ha hb]
  exact MeasurementReturn.probability_nonnegative _ _ _ _ _ (barycenter_positive (μ:=μ) C reverse hm a b)

theorem average_normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,averageProbability C reverse da db μ r a b f)=1 := by
  let p : (Qubit×Qubit×Qubit) → X → ℂ := fun j x =>
    orderedProbability (C x) (da x) (db x) (reverse x) r j.1 j.2.1 j.2.2
  have hi (j : Qubit×Qubit×Qubit) : Integrable (p j) μ :=
    probability_integrable (μ:=μ) C reverse hm da db ha hb r _ _ _
  have he := integral_finset_sum Finset.univ (fun j _ => hi j)
  have hn : (fun x => ∑ j,p j x)=(fun _ : X => (1:ℂ)) := by
    funext x
    simpa only [p,Fintype.sum_prod_type] using
      ordered_probability_normalized (C x) (da x) (db x) (ha x) (hb x) (reverse x) r
  calc
    _ = ∑ j,∫ x,p j x ∂μ := by simp only [averageProbability,p,Fintype.sum_prod_type]
    _ = ∫ x,∑ j,p j x ∂μ := he.symm
    _ = 1 := by rw [hn]; simp

theorem average_probability_law (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ averageProbability C reverse da db μ r a b f ∧ averageProbability C reverse da db μ r a b f ≤ 1 := by
  have hp (p : Qubit×Qubit×Qubit) : 0 ≤ averageProbability C reverse da db μ r p.1 p.2.1 p.2.2 :=
    average_probability_nonnegative (μ:=μ) C reverse hm da db ha hb r _ _ _
  refine ⟨hp (a,b,f),?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (a,b,f))
  simpa only [Fintype.sum_prod_type,average_normalized (μ:=μ) C reverse hm da db ha hb] using h

theorem average_witness_integral : averageStatistic C reverse da db μ WitnessModel.witness=
    ∫ x,orderedStatistic (C x) (da x) (db x) (reverse x) WitnessModel.witness ∂μ := by
  rw [average_statistic_return (μ:=μ) C reverse hm da db ha hb,
    Comb.Selector.measured_return (family_integrable (μ:=μ) C reverse hm 0 0)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (ordered_statistic_return (C x) (da x) (db x) (ha x) (hb x) (reverse x) WitnessModel.witness).symm

theorem average_witness_nonnegative : 0 ≤ averageStatistic C reverse da db μ WitnessModel.witness := by
  rw [average_statistic_return (μ:=μ) C reverse hm da db ha hb]
  exact MeasurementReturn.measured_cone_bound _ (barycenter_cone (μ:=μ) C reverse hm 0 0)

theorem no_reference_witness : averageStatistic C reverse da db μ WitnessModel.witness≠-(1/16:ℂ) := by
  intro he
  have hp := average_witness_nonnegative (μ:=μ) C reverse hm da db ha hb
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

theorem no_reference_table : ¬∀ (r : ProductFrame.Settings) (a b f : Qubit),
    averageProbability C reverse da db μ r a b f=
      MeasurementReturn.probability r a b f WitnessModel.coherent := by
  intro ht
  apply no_reference_witness (μ:=μ) C reverse hm da db ha hb
  simp only [averageStatistic,ht]
  exact MeasurementReturn.measured_coherent

end SixBirdsQGGR.Process.Feedback.Selector
