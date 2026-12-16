import Lean.Util.CollectAxioms
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
SOURCE candidate for the exact-count half of T9.NOISE.  No compiler receipt
or axiom-audit claim is made by this file's source worker.

The count law below is proved for any supplied probability space and any
finite independent Bool family whose coordinate pushforwards are Bernoulli p.
The joint law, vector-atom masses, count-fiber sum, and equality to the binomial
measure are conclusions, not premises.  M=0 is included in the count law.

The specified majority decoder is true iff M < 2*numberTrue, and ties are
false.  Its exact error tail uses error counts: strict at target false,
nonstrict at target true.  This distinction is separate from true-vote counts.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P650Binomial

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A binary vector is represented by its actual true-coordinate subset. -/
def trueSet {M : ℕ} (v : Fin M → Bool) : Finset (Fin M) :=
  Finset.univ.filter (fun i => v i = true)

/-- The exact binary vector associated to a coordinate subset. -/
def ofTrueSet {M : ℕ} (s : Finset (Fin M)) : Fin M → Bool :=
  fun i => decide (i ∈ s)

@[simp] theorem trueSet_ofTrueSet {M : ℕ} (s : Finset (Fin M)) :
    trueSet (ofTrueSet s) = s := by
  ext i
  simp [trueSet, ofTrueSet]

@[simp] theorem ofTrueSet_trueSet {M : ℕ} (v : Fin M → Bool) :
    ofTrueSet (trueSet v) = v := by
  funext i
  cases hv : v i <;> simp [ofTrueSet, trueSet, hv]

theorem trueSet_eq_iff {M : ℕ} (v : Fin M → Bool) (s : Finset (Fin M)) :
    trueSet v = s ↔ v = ofTrueSet s := by
  constructor
  · intro h
    rw [← ofTrueSet_trueSet v, h]
  · intro h
    rw [h, trueSet_ofTrueSet]

def numberTrue {M : ℕ} (v : Fin M → Bool) : ℕ := (trueSet v).card

theorem numberTrue_le {M : ℕ} (v : Fin M → Bool) : numberTrue v ≤ M := by
  simpa [numberTrue, trueSet] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin M)) (fun i => v i = true))

/-- Count map to the actual carrier used by Mathlib's binomial PMF. -/
def countFin {M : ℕ} (v : Fin M → Bool) : Fin (M + 1) :=
  ⟨numberTrue v, Nat.lt_succ_of_le (numberTrue_le v)⟩

theorem measurable_vector {M : ℕ} (E : Fin M → Ω → Bool)
    (hmeas : ∀ i, Measurable (E i)) :
    Measurable (fun ω i => E i ω) :=
  measurable_pi_iff.mpr hmeas

theorem measurable_count {M : ℕ} (E : Fin M → Ω → Bool)
    (hmeas : ∀ i, Measurable (E i)) :
    Measurable (fun ω => countFin (fun i => E i ω)) :=
  (measurable_of_finite countFin).comp (measurable_vector E hmeas)

/-- Finite independence and the supplied one-coordinate laws derive the full
joint product law.  In particular, a count law is not assumed here. -/
theorem iid_joint_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (E : Fin M → Ω → Bool)
    (hindep : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hmarginal : ∀ i, μ.map (E i) = (PMF.bernoulli p hp).toMeasure) :
    μ.map (fun ω i => E i ω) =
      Measure.pi (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure) := by
  have hjoint :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hmeas i).aemeasurable)).mp hindep
  simpa only [hmarginal] using hjoint

/-- The mass of a specified vector is derived from the joint product law. -/
theorem iid_vector_atom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (E : Fin M → Ω → Bool)
    (hindep : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hmarginal : ∀ i, μ.map (E i) = (PMF.bernoulli p hp).toMeasure)
    (v : Fin M → Bool) :
    μ {ω | (fun i => E i ω) = v} = ∏ i, (PMF.bernoulli p hp) (v i) := by
  have hvec := measurable_vector E hmeas
  calc
    μ {ω | (fun i => E i ω) = v} = (μ.map (fun ω i => E i ω)) {v} := by
      rw [Measure.map_apply hvec (measurableSet_singleton v)]
      rfl
    _ = (Measure.pi (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure)) {v} := by
      rw [iid_joint_law p hp E hindep hmeas hmarginal]
    _ = ∏ i, (PMF.bernoulli p hp).toMeasure {v i} := Measure.pi_singleton _ v
    _ = ∏ i, (PMF.bernoulli p hp) (v i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- Explicit probability weight of the vector belonging to a coordinate subset. -/
theorem bernoulli_subset_weight {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (s : Finset (Fin M)) :
    (∏ i, (PMF.bernoulli p hp) (ofTrueSet s i)) =
      (p : ℝ≥0∞) ^ s.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - s.card) := by
  have hfactor (i : Fin M) : (PMF.bernoulli p hp) (ofTrueSet s i) =
      if i ∈ s then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    by_cases hi : i ∈ s <;> simp [ofTrueSet, hi, PMF.bernoulli_apply]
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  have hyes : (Finset.univ.filter (fun i : Fin M => i ∈ s)) = s := by
    ext i
    simp
  have hno : (Finset.univ.filter (fun i : Fin M => i ∉ s)) = Finset.univ \ s := by
    ext i
    simp
  rw [hyes, hno]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ s)]

theorem measurable_trueSet_fiber {M : ℕ} (E : Fin M → Ω → Bool)
    (hmeas : ∀ i, Measurable (E i)) (s : Finset (Fin M)) :
    MeasurableSet {ω | trueSet (fun i => E i ω) = s} := by
  have heq : {ω | trueSet (fun i => E i ω) = s} =
      (fun ω i => E i ω) ⁻¹' {ofTrueSet s} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, trueSet_eq_iff]
  rw [heq]
  exact (measurableSet_singleton _).preimage (measurable_vector E hmeas)

theorem iid_trueSet_atom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (E : Fin M → Ω → Bool)
    (hindep : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hmarginal : ∀ i, μ.map (E i) = (PMF.bernoulli p hp).toMeasure)
    (s : Finset (Fin M)) :
    μ {ω | trueSet (fun i => E i ω) = s} =
      (p : ℝ≥0∞) ^ s.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - s.card) := by
  have heq : {ω | trueSet (fun i => E i ω) = s} =
      {ω | (fun i => E i ω) = ofTrueSet s} := by
    ext ω
    exact trueSet_eq_iff _ _
  rw [heq, iid_vector_atom p hp E hindep hmeas hmarginal,
    bernoulli_subset_weight p hp s]

/-- Universal finite iid Bernoulli count mass, proved by summing actual
subset fibers.  No count-to-binomial law occurs in the assumptions.  k and M
are arbitrary natural numbers, including k>M and M=0. -/
theorem iid_count_mass {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (E : Fin M → Ω → Bool)
    (hindep : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hmarginal : ∀ i, μ.map (E i) = (PMF.bernoulli p hp).toMeasure)
    (k : ℕ) :
    μ {ω | numberTrue (fun i => E i ω) = k} =
      (p : ℝ≥0∞) ^ k * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - k) * (M.choose k : ℝ≥0∞) := by
  let F : Ω → Finset (Fin M) := fun ω => trueSet (fun i => E i ω)
  let S : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  have hsum := MeasureTheory.sum_measure_preimage_singleton (μ := μ) S (f := F)
    (fun s _ => measurable_trueSet_fiber E hmeas s)
  have hpre : F ⁻¹' (↑S : Set (Finset (Fin M))) =
      {ω | numberTrue (fun i => E i ω) = k} := by
    ext ω
    simp [F, S, numberTrue, Finset.mem_powersetCard]
  rw [hpre] at hsum
  calc
    μ {ω | numberTrue (fun i => E i ω) = k} = ∑ s ∈ S, μ (F ⁻¹' {s}) := hsum.symm
    _ = ∑ _s ∈ S, ((p : ℝ≥0∞) ^ k * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - k)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      change μ {ω | trueSet (fun i => E i ω) = s} = _
      rw [iid_trueSet_atom p hp E hindep hmeas hmarginal, hcard]
    _ = (M.choose k : ℝ≥0∞) *
        ((p : ℝ≥0∞) ^ k * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - k)) := by
      simp [S, nsmul_eq_mul]
    _ = _ := by ac_rfl

theorem binomial_mass_explicit {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (k : Fin (M + 1)) :
    PMF.binomial p hp M k =
      (p : ℝ≥0∞) ^ (k : ℕ) * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - (k : ℕ)) *
        (M.choose (k : ℕ) : ℝ≥0∞) := by
  simpa only [Fin.val_last, ENNReal.coe_sub, ENNReal.coe_one] using
    (PMF.binomial_apply p hp M k)

/-- The actual count pushforward equals the binomial measure for every M.
This is the missing iid law-identification bridge, not a PMF mass assumption. -/
theorem iid_countMap_eq_binomial {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (E : Fin M → Ω → Bool)
    (hindep : iIndepFun E μ) (hmeas : ∀ i, Measurable (E i))
    (hmarginal : ∀ i, μ.map (E i) = (PMF.bernoulli p hp).toMeasure) :
    μ.map (fun ω => countFin (fun i => E i ω)) = (PMF.binomial p hp M).toMeasure := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_count E hmeas) (measurableSet_singleton k),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  have hpre : (fun ω => countFin (fun i => E i ω)) ⁻¹' {k} =
      {ω | numberTrue (fun i => E i ω) = (k : ℕ)} := by
    ext ω
    simp [countFin, Fin.ext_iff]
  rw [hpre, iid_count_mass p hp E hindep hmeas hmarginal, binomial_mass_explicit]

/-- A constructed canonical experiment as well as the universal iid adapter.
The input law is the genuine product of Bernoulli coordinate measures. -/
theorem canonical_countMap_eq_binomial {M : ℕ} (p : ℝ≥0) (hp : p ≤ 1) :
    (Measure.pi (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure)).map countFin =
      (PMF.binomial p hp M).toMeasure := by
  have hindep : iIndepFun (fun (i : Fin M) (v : Fin M → Bool) => v i)
      (Measure.pi (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure)) := by
    simpa using (ProbabilityTheory.iIndepFun_pi
      (μ := fun _i : Fin M => (PMF.bernoulli p hp).toMeasure)
      (X := fun _i => (id : Bool → Bool)) (fun _i => measurable_id.aemeasurable))
  have hmarginal (i : Fin M) :
      (Measure.pi (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure)).map
        (fun v => v i) = (PMF.bernoulli p hp).toMeasure :=
    (measurePreserving_eval (fun _i : Fin M => (PMF.bernoulli p hp).toMeasure) i).map_eq
  exact iid_countMap_eq_binomial p hp _ hindep (fun i => measurable_pi_apply i) hmarginal

/-- Nat presentation of strict majority, equivalent to numberTrue > M/2 in R.
This decoder is computable on the finite binary transcript and ties to false. -/
def majorityFalse {M : ℕ} (v : Fin M → Bool) : Bool := decide (M < 2 * numberTrue v)

theorem numberTrue_cast_eq_sum {M : ℕ} (v : Fin M → Bool) :
    (numberTrue v : ℝ) = ∑ i, if v i then (1 : ℝ) else 0 := by
  change (((Finset.univ.filter (fun i : Fin M => v i = true)).card : ℕ) : ℝ) = _
  rw [Finset.natCast_card_filter]

/-- Exact return to the real indicator-sum majority convention used in P644.
This is a semantic equality of decisions, with no approximation. -/
theorem majorityFalse_true_iff_real {M : ℕ} (v : Fin M → Bool) :
    majorityFalse v = true ↔ (M : ℝ) / 2 < ∑ i, if v i then (1 : ℝ) else 0 := by
  rw [← numberTrue_cast_eq_sum v]
  have hdec : majorityFalse v = true ↔ M < 2 * numberTrue v := by
    simp [majorityFalse]
  rw [hdec]
  constructor
  · intro h
    have hr : (M : ℝ) < 2 * (numberTrue v : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hr : (M : ℝ) < 2 * (numberTrue v : ℝ) := by linarith
    exact_mod_cast hr

theorem majorityFalse_tie {M : ℕ} (v : Fin M → Bool)
    (htie : M = 2 * numberTrue v) : majorityFalse v = false := by
  simp [majorityFalse, htie]

/-- Per-trial error Bool, derived from the actual vote and target. -/
def errorBit (x b : Bool) : Bool := decide (b ≠ x)
def errorVector {M : ℕ} (x : Bool) (v : Fin M → Bool) : Fin M → Bool :=
  fun i => errorBit x (v i)

theorem errorVector_false {M : ℕ} (v : Fin M → Bool) : errorVector false v = v := by
  funext i
  cases hv : v i <;> simp [errorVector, errorBit, hv]

theorem errorVector_true {M : ℕ} (v : Fin M → Bool) :
    errorVector true v = fun i => !(v i) := by
  funext i
  cases hv : v i <;> simp [errorVector, errorBit, hv]

theorem numberTrue_complement {M : ℕ} (v : Fin M → Bool) :
    numberTrue v + numberTrue (fun i => !(v i)) = M := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M))) (fun i => v i = true)
  have heq : (Finset.univ.filter (fun i : Fin M => ¬v i = true)) =
      trueSet (fun i => !(v i)) := by
    ext i
    cases hv : v i <;> simp [trueSet, hv]
  rw [heq] at h
  simpa [numberTrue, trueSet] using h

/-- Exact error-count predicate; the strictness depends on the fixed target. -/
def errorCountPredicate (M : ℕ) (x : Bool) (k : ℕ) : Prop :=
  if x then M ≤ 2 * k else M < 2 * k

theorem majorityFalse_error_iff {M : ℕ} (x : Bool) (v : Fin M → Bool) :
    majorityFalse v ≠ x ↔ errorCountPredicate M x (numberTrue (errorVector x v)) := by
  cases x with
  | false => simp [errorCountPredicate, errorVector_false, majorityFalse]
  | true =>
      rw [errorVector_true]
      have hcomp := numberTrue_complement v
      have hdec : majorityFalse v ≠ true ↔ ¬M < 2 * numberTrue v := by
        simp [majorityFalse]
      rw [hdec]
      change (¬M < 2 * numberTrue v) ↔ M ≤ 2 * numberTrue (fun i => !(v i))
      omega

def tailIndices (M : ℕ) (x : Bool) : Finset (Fin (M + 1)) := by
  classical
  exact Finset.univ.filter (fun k => errorCountPredicate M x (k : ℕ))

theorem mem_tailIndices_false {M : ℕ} (k : Fin (M + 1)) :
    k ∈ tailIndices M false ↔ M / 2 + 1 ≤ (k : ℕ) := by
  simp only [tailIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  change (M < 2 * (k : ℕ)) ↔ M / 2 + 1 ≤ (k : ℕ)
  omega

theorem mem_tailIndices_true {M : ℕ} (k : Fin (M + 1)) :
    k ∈ tailIndices M true ↔ (M + 1) / 2 ≤ (k : ℕ) := by
  simp only [tailIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  change (M ≤ 2 * (k : ℕ)) ↔ (M + 1) / 2 ≤ (k : ℕ)
  omega

/-- Exact finite tail for the specified decoder under an arbitrary iid error
experiment.  Independence of error bits is proved from independence of votes;
the actual Bernoulli marginal law of those error bits remains a hypothesis.
-/
theorem majorityFalse_exact_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (_hM : 0 < M) (x : Bool) (p : ℝ≥0) (hp : p ≤ 1)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ i, μ.map (fun ω => errorBit x (V i ω)) =
      (PMF.bernoulli p hp).toMeasure) :
    μ {ω | majorityFalse (fun i => V i ω) ≠ x} =
      ∑ k ∈ tailIndices M x,
        ((p : ℝ≥0∞) ^ (k : ℕ) * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (M - (k : ℕ)) *
          (M.choose (k : ℕ) : ℝ≥0∞)) := by
  let E : Fin M → Ω → Bool := fun i ω => errorBit x (V i ω)
  have hEindep : iIndepFun E μ := by
    simpa only [E, Function.comp_def] using
      (hindep.comp (fun _i => errorBit x) (fun _i => measurable_of_finite _))
  have hEmeas (i : Fin M) : Measurable (E i) :=
    (measurable_of_finite (errorBit x)).comp (hmeas i)
  have hcountlaw := iid_countMap_eq_binomial p hp E hEindep hEmeas herrorlaw
  have hpre : (fun ω => countFin (fun i => E i ω)) ⁻¹'
      (↑(tailIndices M x) : Set (Fin (M + 1))) =
      {ω | majorityFalse (fun i => V i ω) ≠ x} := by
    ext ω
    simp only [Set.mem_preimage, Finset.mem_coe, tailIndices, Finset.mem_filter,
      Finset.mem_univ, true_and, countFin]
    exact (majorityFalse_error_iff x (fun i => V i ω)).symm
  calc
    μ {ω | majorityFalse (fun i => V i ω) ≠ x} =
        μ ((fun ω => countFin (fun i => E i ω)) ⁻¹'
          (↑(tailIndices M x) : Set (Fin (M + 1)))) := by rw [hpre]
    _ = (μ.map (fun ω => countFin (fun i => E i ω))) (tailIndices M x) := by
      rw [Measure.map_apply (measurable_count E hEmeas) (tailIndices M x).measurableSet]
    _ = (PMF.binomial p hp M).toMeasure (tailIndices M x) := by rw [hcountlaw]
    _ = ∑ k ∈ tailIndices M x, PMF.binomial p hp M k :=
      PMF.toMeasure_apply_finset _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact binomial_mass_explicit p hp k

/-- Per-target exact return: one shared vote protocol, separate supplied
conditioned probability measures, and the actual iid error parameter p_x.
This does not infer those premises from average Helstrom error or from XIV.
-/
theorem perTarget_majorityFalse_exact_tail {M : ℕ} (hM : 0 < M)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1)
    (V : Fin M → Ω → Bool)
    (hindep : ∀ x, iIndepFun V (μx x)) (hmeas : ∀ i, Measurable (V i))
    (herrorlaw : ∀ x i, (μx x).map (fun ω => errorBit x (V i ω)) =
      (PMF.bernoulli (p x) (hp x)).toMeasure) :
    ∀ x, (μx x) {ω | majorityFalse (fun i => V i ω) ≠ x} =
      ∑ k ∈ tailIndices M x,
        (((p x : ℝ≥0) : ℝ≥0∞) ^ (k : ℕ) *
          ((1 - p x : ℝ≥0) : ℝ≥0∞) ^ (M - (k : ℕ)) *
            (M.choose (k : ℕ) : ℝ≥0∞)) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact majorityFalse_exact_tail hM x (p x) (hp x) V (hindep x) hmeas (herrorlaw x)

end SixBirdsQGGR.P650Binomial

#print axioms SixBirdsQGGR.P650Binomial.iid_vector_atom
#print axioms SixBirdsQGGR.P650Binomial.iid_count_mass
#print axioms SixBirdsQGGR.P650Binomial.iid_countMap_eq_binomial
#print axioms SixBirdsQGGR.P650Binomial.canonical_countMap_eq_binomial
#print axioms SixBirdsQGGR.P650Binomial.majorityFalse_error_iff
#print axioms SixBirdsQGGR.P650Binomial.perTarget_majorityFalse_exact_tail

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P650Binomial.trueSet, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.ofTrueSet, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.trueSet_ofTrueSet, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.ofTrueSet_trueSet, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.trueSet_eq_iff, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.numberTrue, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.numberTrue_le, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.countFin, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.measurable_vector, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.measurable_count, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.iid_joint_law, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.iid_vector_atom, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.bernoulli_subset_weight, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.measurable_trueSet_fiber, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.iid_trueSet_atom, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.iid_count_mass, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.binomial_mass_explicit, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.iid_countMap_eq_binomial, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.canonical_countMap_eq_binomial, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.majorityFalse, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.numberTrue_cast_eq_sum, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.majorityFalse_true_iff_real, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.majorityFalse_tie, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.errorBit, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.errorVector, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.errorVector_false, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.errorVector_true, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.numberTrue_complement, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.errorCountPredicate, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.majorityFalse_error_iff, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.tailIndices, "DEFINITION"),
    (`SixBirdsQGGR.P650Binomial.mem_tailIndices_false, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.mem_tailIndices_true, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.majorityFalse_exact_tail, "THEOREM"),
    (`SixBirdsQGGR.P650Binomial.perTarget_majorityFalse_exact_tail, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P655 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P655 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P655 unsafe/partial {n}"
    logInfo m!"P655_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P655 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P655 unexpected axiom {n}"
  logInfo m!"P655_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P655_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
