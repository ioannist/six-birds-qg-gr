import Lean.Util.CollectAxioms
import NoiseDecoderComposition
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
SOURCE ONLY. Heterogeneous independent Bernoulli errors are dominated by an
iid-delta count through an actual finite monotone coupling. No binomial law
is asserted for the heterogeneous count. The same actual decoder event also
has the real Hoeffding bound, with its individual means derived from its laws.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P683Heterogeneous

variable {Ω : Type*} [MeasurableSpace Ω]

def couplingMass (δ p : ℝ≥0) (a : Fin 3) : ℝ≥0 :=
  if a = 0 then 1 - δ else if a = 1 then δ - p else p

theorem couplingMass_sum (δ p : ℝ≥0) (hδ : δ ≤ 1) (hp : p ≤ δ) :
    ∑ a : Fin 3, couplingMass δ p a = 1 := by
  simp [Fin.sum_univ_succ, couplingMass, tsub_add_cancel_of_le hp,
    tsub_add_cancel_of_le hδ]

def couplingPMF (δ p : ℝ≥0) (hδ : δ ≤ 1) (hp : p ≤ δ) : PMF (Fin 3) :=
  PMF.ofFintype (fun a => (couplingMass δ p a : ℝ≥0∞)) (by
    have hsum := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (couplingMass_sum δ p hδ hp)
    simpa only [ENNReal.coe_finset_sum, ENNReal.coe_one] using hsum)

def lowerBit (a : Fin 3) : Bool := decide (a = 2)

def upperBit (a : Fin 3) : Bool := decide (a ≠ 0)

theorem lowerBit_le_upperBit (a : Fin 3) : lowerBit a = true → upperBit a = true := by
  fin_cases a <;> simp [lowerBit, upperBit]

theorem bernoulli_mass (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    PMF.bernoulli p hp b = ((if b then p else 1 - p : ℝ≥0) : ℝ≥0∞) := by
  cases b <;> simp [PMF.bernoulli_apply]

/-- The finite PMF's lower marginal has the actual coordinate parameter p. -/
theorem lowerBit_law (δ p : ℝ≥0) (hδ : δ ≤ 1) (hp : p ≤ δ) :
    (couplingPMF δ p hδ hp).toMeasure.map lowerBit =
      (PMF.bernoulli p (hp.trans hδ)).toMeasure := by
  have hs : ((1 - δ : ℝ≥0) : ℝ≥0∞) + ((δ - p : ℝ≥0) : ℝ≥0∞) =
      ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, tsub_add_tsub_cancel hδ hp]
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite lowerBit) (measurableSet_singleton b),
    PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), bernoulli_mass]
  cases b <;> simp [Fin.sum_univ_succ, couplingPMF, PMF.ofFintype_apply,
    Set.indicator, couplingMass, lowerBit] <;>
    simpa only [ENNReal.coe_sub, ENNReal.coe_one] using hs

/-- The upper marginal is Bernoulli delta, including delta=0 and delta=1. -/
theorem upperBit_law (δ p : ℝ≥0) (hδ : δ ≤ 1) (hp : p ≤ δ) :
    (couplingPMF δ p hδ hp).toMeasure.map upperBit =
      (PMF.bernoulli δ hδ).toMeasure := by
  have hs : ((δ - p : ℝ≥0) : ℝ≥0∞) + (p : ℝ≥0∞) = (δ : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le hp]
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite upperBit) (measurableSet_singleton b),
    PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), bernoulli_mass]
  cases b <;> simp [Fin.sum_univ_succ, couplingPMF, PMF.ofFintype_apply,
    Set.indicator, couplingMass, upperBit] <;>
    simpa only [ENNReal.coe_sub, ENNReal.coe_one] using hs

abbrev CouplingOutcome (M : ℕ) := Fin M → Fin 3

def couplingMeasure (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) : Measure (CouplingOutcome M) :=
  Measure.pi (fun i => (couplingPMF δ (p i) hδ (hp i)).toMeasure)

instance couplingMeasure_probability (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) :
    IsProbabilityMeasure (couplingMeasure M δ hδ p hp) := by
  unfold couplingMeasure
  infer_instance

def lowerErrors (M : ℕ) (i : Fin M) (ω : CouplingOutcome M) : Bool := lowerBit (ω i)

def upperErrors (M : ℕ) (i : Fin M) (ω : CouplingOutcome M) : Bool := upperBit (ω i)

theorem lowerErrors_measurable (M : ℕ) (i : Fin M) : Measurable (lowerErrors M i) :=
  (measurable_of_finite lowerBit).comp (measurable_pi_apply i)

theorem upperErrors_measurable (M : ℕ) (i : Fin M) : Measurable (upperErrors M i) :=
  (measurable_of_finite upperBit).comp (measurable_pi_apply i)

theorem lowerErrors_independent (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) :
    iIndepFun (lowerErrors M) (couplingMeasure M δ hδ p hp) := by
  exact iIndepFun_pi (μ := fun i => (couplingPMF δ (p i) hδ (hp i)).toMeasure)
    (X := fun _ => lowerBit) (fun _ => (measurable_of_finite lowerBit).aemeasurable)

theorem upperErrors_independent (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) :
    iIndepFun (upperErrors M) (couplingMeasure M δ hδ p hp) := by
  exact iIndepFun_pi (μ := fun i => (couplingPMF δ (p i) hδ (hp i)).toMeasure)
    (X := fun _ => upperBit) (fun _ => (measurable_of_finite upperBit).aemeasurable)

theorem lowerErrors_marginal (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) (i : Fin M) :
    (couplingMeasure M δ hδ p hp).map (lowerErrors M i) =
      (PMF.bernoulli (p i) ((hp i).trans hδ)).toMeasure := by
  change (couplingMeasure M δ hδ p hp).map (lowerBit ∘ Function.eval i) = _
  rw [← Measure.map_map (measurable_of_finite lowerBit) (measurable_pi_apply i)]
  rw [show (couplingMeasure M δ hδ p hp).map (Function.eval i) =
    (couplingPMF δ (p i) hδ (hp i)).toMeasure from
      (measurePreserving_eval
        (fun j => (couplingPMF δ (p j) hδ (hp j)).toMeasure) i).map_eq]
  exact lowerBit_law δ (p i) hδ (hp i)

theorem upperErrors_marginal (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) (i : Fin M) :
    (couplingMeasure M δ hδ p hp).map (upperErrors M i) =
      (PMF.bernoulli δ hδ).toMeasure := by
  change (couplingMeasure M δ hδ p hp).map (upperBit ∘ Function.eval i) = _
  rw [← Measure.map_map (measurable_of_finite upperBit) (measurable_pi_apply i)]
  rw [show (couplingMeasure M δ hδ p hp).map (Function.eval i) =
    (couplingPMF δ (p i) hδ (hp i)).toMeasure from
      (measurePreserving_eval
        (fun j => (couplingPMF δ (p j) hδ (hp j)).toMeasure) i).map_eq]
  exact upperBit_law δ (p i) hδ (hp i)

/-- Finite independence plus individual laws derives the heterogeneous joint law. -/
theorem heterogeneous_joint_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ 1)
    (E : Fin M → Ω → Bool) (hindep : iIndepFun E μ)
    (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, μ.map (E i) = (PMF.bernoulli (p i) (hp i)).toMeasure) :
    μ.map (fun ω i => E i ω) =
      Measure.pi (fun i => (PMF.bernoulli (p i) (hp i)).toMeasure) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hmeas i).aemeasurable)).mp hindep
  simpa only [hlaw] using h

theorem lowerErrors_joint_law (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) :
    (couplingMeasure M δ hδ p hp).map (fun ω i => lowerErrors M i ω) =
      Measure.pi (fun i => (PMF.bernoulli (p i) ((hp i).trans hδ)).toMeasure) :=
  heterogeneous_joint_law p (fun i => (hp i).trans hδ) (lowerErrors M)
    (lowerErrors_independent M δ hδ p hp) (lowerErrors_measurable M)
    (lowerErrors_marginal M δ hδ p hp)

theorem upperErrors_joint_law (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) :
    (couplingMeasure M δ hδ p hp).map (fun ω i => upperErrors M i ω) =
      Measure.pi (fun _ : Fin M => (PMF.bernoulli δ hδ).toMeasure) :=
  P650Binomial.iid_joint_law δ hδ (upperErrors M)
    (upperErrors_independent M δ hδ p hp) (upperErrors_measurable M)
    (upperErrors_marginal M δ hδ p hp)

def countTail (M : ℕ) (x : Bool) : Set (Fin M → Bool) :=
  {v | P650Binomial.errorCountPredicate M x (P650Binomial.numberTrue v)}

theorem numberTrue_mono {M : ℕ} (v w : Fin M → Bool)
    (h : ∀ i, v i = true → w i = true) :
    P650Binomial.numberTrue v ≤ P650Binomial.numberTrue w := by
  apply Finset.card_le_card
  intro i hi
  simp only [P650Binomial.trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

theorem countTail_mono {M : ℕ} (x : Bool) (v w : Fin M → Bool)
    (h : ∀ i, v i = true → w i = true) : v ∈ countTail M x → w ∈ countTail M x := by
  have hc := numberTrue_mono v w h
  cases x
  · change M < 2 * P650Binomial.numberTrue v → M < 2 * P650Binomial.numberTrue w
    omega
  · change M ≤ 2 * P650Binomial.numberTrue v → M ≤ 2 * P650Binomial.numberTrue w
    omega

theorem coupling_tail_domination (M : ℕ) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ) (x : Bool) :
    (couplingMeasure M δ hδ p hp) {ω | (fun i => lowerErrors M i ω) ∈ countTail M x} ≤
      (couplingMeasure M δ hδ p hp) {ω | (fun i => upperErrors M i ω) ∈ countTail M x} := by
  apply measure_mono
  intro ω hω
  exact countTail_mono x _ _ (fun i => lowerBit_le_upperBit (ω i)) hω

theorem errorBit_involution (x b : Bool) :
    P650Binomial.errorBit x (P650Binomial.errorBit x b) = b := by
  cases x <;> cases b <;> simp [P650Binomial.errorBit]

/-- Exact iid upper count tail, reached through the accepted actual decoder theorem. -/
theorem iid_countTail_probability {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (E : Fin M → Ω → Bool) (hindep : iIndepFun E μ)
    (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, μ.map (E i) = (PMF.bernoulli δ hδ).toMeasure) :
    μ {ω | (fun i => E i ω) ∈ countTail M x} =
      P661NoiseComposition.binomialTail M x δ := by
  let V : Fin M → Ω → Bool := fun i ω => P650Binomial.errorBit x (E i ω)
  have hVm (i : Fin M) : Measurable (V i) :=
    (measurable_of_finite (P650Binomial.errorBit x)).comp (hmeas i)
  have hVi : iIndepFun V μ := by
    simpa only [V, Function.comp_def] using
      hindep.comp (fun _ => P650Binomial.errorBit x) (fun _ => measurable_of_finite _)
  have hVl (i : Fin M) : μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli δ hδ).toMeasure := by
    simpa only [V, errorBit_involution] using hlaw i
  have hevent : P661NoiseComposition.majorityError x V =
      {ω | (fun i => E i ω) ∈ countTail M x} := by
    ext ω
    change P650Binomial.majorityFalse (fun i => V i ω) ≠ x ↔ _
    rw [P650Binomial.majorityFalse_error_iff]
    have hvector : P650Binomial.errorVector x (fun i => V i ω) = (fun i => E i ω) := by
      funext i
      change P650Binomial.errorBit x (P650Binomial.errorBit x (E i ω)) = E i ω
      exact errorBit_involution x (E i ω)
    change P650Binomial.errorCountPredicate M x
        (P650Binomial.numberTrue (P650Binomial.errorVector x (fun i => V i ω))) ↔
      P650Binomial.errorCountPredicate M x (P650Binomial.numberTrue (fun i => E i ω))
    rw [hvector]
  rw [← hevent]
  exact P661NoiseComposition.majorityError_exact_tail hM x δ hδ V hVi hVm hVl

/-- Transfer the actual joint law to the lower coupling; then use pointwise order.
No count law or tail inequality is a supplied hypothesis. -/
theorem heterogeneous_countTail_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ)
    (E : Fin M → Ω → Bool) (hindep : iIndepFun E μ)
    (hmeas : ∀ i, Measurable (E i))
    (hlaw : ∀ i, μ.map (E i) = (PMF.bernoulli (p i) ((hp i).trans hδ)).toMeasure) :
    μ {ω | (fun i => E i ω) ∈ countTail M x} ≤
      P661NoiseComposition.binomialTail M x δ := by
  let couplingLaw := couplingMeasure M δ hδ p hp
  have hjoint : μ.map (fun ω i => E i ω) =
      couplingLaw.map (fun ω i => lowerErrors M i ω) := by
    rw [heterogeneous_joint_law p (fun i => (hp i).trans hδ) E hindep hmeas hlaw,
      lowerErrors_joint_law M δ hδ p hp]
  have hs : MeasurableSet (countTail M x) := (Set.toFinite (countTail M x)).measurableSet
  have htransfer : μ {ω | (fun i => E i ω) ∈ countTail M x} =
      couplingLaw {ω | (fun i => lowerErrors M i ω) ∈ countTail M x} := by
    have hh := congrArg (fun ν : Measure (Fin M → Bool) => ν (countTail M x)) hjoint
    simpa only [Measure.map_apply (P650Binomial.measurable_vector E hmeas) hs,
      Measure.map_apply (P650Binomial.measurable_vector (lowerErrors M)
        (lowerErrors_measurable M)) hs] using hh
  calc
    μ {ω | (fun i => E i ω) ∈ countTail M x} =
        couplingLaw {ω | (fun i => lowerErrors M i ω) ∈ countTail M x} := htransfer
    _ ≤ couplingLaw {ω | (fun i => upperErrors M i ω) ∈ countTail M x} :=
      coupling_tail_domination M δ hδ p hp x
    _ = P661NoiseComposition.binomialTail M x δ :=
      iid_countTail_probability hM x δ hδ (upperErrors M)
        (upperErrors_independent M δ hδ p hp) (upperErrors_measurable M)
        (upperErrors_marginal M δ hδ p hp)

/-- Arbitrary supplied experiment: the actual majority error is bounded by the
iid-delta binomial upper envelope, for either target and the false-tie decoder. -/
theorem majorityError_le_binomialTail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli (p i) ((hp i).trans hδ)).toMeasure) :
    μ (P661NoiseComposition.majorityError x V) ≤
      P661NoiseComposition.binomialTail M x δ := by
  let E : Fin M → Ω → Bool := fun i ω => P650Binomial.errorBit x (V i ω)
  have hEi : iIndepFun E μ := by
    simpa only [E, Function.comp_def] using
      hindep.comp (fun _ => P650Binomial.errorBit x) (fun _ => measurable_of_finite _)
  have hEm (i : Fin M) : Measurable (E i) :=
    (measurable_of_finite (P650Binomial.errorBit x)).comp (hmeas i)
  have hevent : P661NoiseComposition.majorityError x V =
      {ω | (fun i => E i ω) ∈ countTail M x} := by
    ext ω
    exact P650Binomial.majorityFalse_error_iff x (fun i => V i ω)
  rw [hevent]
  exact heterogeneous_countTail_le hM x δ hδ p hp E hEi hEm hlaw

/-- Same actual event: individual Bernoulli laws pay every mean bound. -/
theorem binomial_envelope_and_hoeffding {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (x : Bool) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (hhalf : (δ : ℝ) < 1 / 2) (p : Fin M → ℝ≥0) (hp : ∀ i, p i ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hlaw : ∀ i, μ.map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli (p i) ((hp i).trans hδ)).toMeasure) :
    μ (P661NoiseComposition.majorityError x V) ≤ P661NoiseComposition.binomialTail M x δ ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - (δ : ℝ)) ^ 2) := by
  constructor
  · exact majorityError_le_binomialTail hM x δ hδ p hp V hindep hmeas hlaw
  · apply P661NoiseComposition.majorityError_hoeffding_of_means hM
      δ.coe_nonneg hhalf x V hindep (fun i => (hmeas i).aemeasurable)
    intro i
    rw [P661NoiseComposition.expected_error_of_bernoulli x (p i) ((hp i).trans hδ)
      (V i) (hmeas i) (hlaw i)]
    exact_mod_cast hp i

/-- One common target-independent protocol V on one outcome carrier, under
separate supplied target probability measures and coordinatewise error caps. -/
theorem perTarget_binomial_envelope_and_hoeffding {M : ℕ} (hM : 0 < M)
    (δ : ℝ≥0) (hδ : δ ≤ 1) (hhalf : (δ : ℝ) < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (p : Bool → Fin M → ℝ≥0) (hp : ∀ x i, p x i ≤ δ)
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hlaw : ∀ x i, (μx x).map (fun ω => P650Binomial.errorBit x (V i ω)) =
      (PMF.bernoulli (p x i) ((hp x i).trans hδ)).toMeasure) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x δ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - (δ : ℝ)) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact binomial_envelope_and_hoeffding hM x δ hδ hhalf (p x) (hp x) V
    (hindep x) hmeas (hlaw x)

end SixBirdsQGGR.P683Heterogeneous

#print axioms SixBirdsQGGR.P683Heterogeneous.lowerBit_law
#print axioms SixBirdsQGGR.P683Heterogeneous.upperErrors_joint_law
#print axioms SixBirdsQGGR.P683Heterogeneous.heterogeneous_countTail_le
#print axioms SixBirdsQGGR.P683Heterogeneous.perTarget_binomial_envelope_and_hoeffding

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P683Heterogeneous.couplingMass, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.couplingMass_sum, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.couplingPMF, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerBit, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.upperBit, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerBit_le_upperBit, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.bernoulli_mass, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerBit_law, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.upperBit_law, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.CouplingOutcome, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.couplingMeasure, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.couplingMeasure_probability, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerErrors, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.upperErrors, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerErrors_measurable, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.upperErrors_measurable, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerErrors_independent, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.upperErrors_independent, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerErrors_marginal, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.upperErrors_marginal, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.heterogeneous_joint_law, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.lowerErrors_joint_law, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.upperErrors_joint_law, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.countTail, "DEFINITION"),
    (`SixBirdsQGGR.P683Heterogeneous.numberTrue_mono, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.countTail_mono, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.coupling_tail_domination, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.errorBit_involution, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.iid_countTail_probability, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.heterogeneous_countTail_le, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.majorityError_le_binomialTail, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.binomial_envelope_and_hoeffding, "THEOREM"),
    (`SixBirdsQGGR.P683Heterogeneous.perTarget_binomial_envelope_and_hoeffding, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P700 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P700 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P700 unsafe/partial {n}"
    logInfo m!"P700_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P700 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P700 unexpected axiom {n}"
  logInfo m!"P700_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P700_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
