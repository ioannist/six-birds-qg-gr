import Lean.Util.CollectAxioms
import GeneralNoiseCapComposition
import NoiseDecoderComposition

/-!
SOURCE ONLY: add M=0 to the accepted actual-cap composition. This new logical
consumer uses genuine accepted parent objects; it never rebuilds either parent.
Empty votes decode false, so the target-false error event is empty and the
target-true error event is universal. Both are the existing binomialTail at 0.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace SixBirdsQGGR.P716EmptyNoise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The specified decoder's empty transcript is a false tie. -/
theorem majorityFalse_zero (v : Fin 0 → Bool) :
    P650Binomial.majorityFalse v = false := by
  have hcount : P650Binomial.numberTrue v = 0 := by
    have hle := P650Binomial.numberTrue_le v
    omega
  simp [P650Binomial.majorityFalse, hcount]

theorem majorityError_zero_false (V : Fin 0 → Ω → Bool) :
    P661NoiseComposition.majorityError false V = ∅ := by
  ext ω
  simp [P661NoiseComposition.majorityError, majorityFalse_zero]

theorem majorityError_zero_true (V : Fin 0 → Ω → Bool) :
    P661NoiseComposition.majorityError true V = Set.univ := by
  ext ω
  simp [P661NoiseComposition.majorityError, majorityFalse_zero]

theorem tailIndices_zero_false :
    P650Binomial.tailIndices 0 false = ∅ := by
  classical
  ext k
  have hk : (k : ℕ) = 0 := by omega
  simp [P650Binomial.tailIndices, P650Binomial.errorCountPredicate, hk]

theorem tailIndices_zero_true :
    P650Binomial.tailIndices 0 true = Finset.univ := by
  classical
  ext k
  simp [P650Binomial.tailIndices, P650Binomial.errorCountPredicate]

/-- No parameter restriction is needed: all zero exponents are genuinely 0. -/
theorem binomialTail_zero_false (p : ℝ≥0) :
    P661NoiseComposition.binomialTail 0 false p = 0 := by
  simp [P661NoiseComposition.binomialTail, tailIndices_zero_false]

theorem binomialTail_zero_true (p : ℝ≥0) :
    P661NoiseComposition.binomialTail 0 true p = 1 := by
  simp [P661NoiseComposition.binomialTail, tailIndices_zero_true, Fin.sum_univ_one]

/-- Exact native probability return, without independence or coordinate laws. -/
theorem majorityError_zero_exact_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Bool)
    (V : Fin 0 → Ω → Bool) (p : ℝ≥0) :
    μ (P661NoiseComposition.majorityError x V) =
      P661NoiseComposition.binomialTail 0 x p := by
  cases x <;> simp [majorityError_zero_false, majorityError_zero_true,
    binomialTail_zero_false, binomialTail_zero_true]

/-- The actual real error is 0 at false and 1 at true, on the same carrier. -/
theorem majorityError_zero_real
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Bool)
    (V : Fin 0 → Ω → Bool) :
    μ.real (P661NoiseComposition.majorityError x V) =
      if x then (1 : ℝ) else 0 := by
  cases x <;> simp [majorityError_zero_false, majorityError_zero_true,
    measureReal_def]

/-- Zero needs no coordinate estimates: its exponential bound is exactly 1.
The real exponent and original majorityError event are retained literally. -/
theorem zero_exact_tail_and_hoeffding
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ) (x : Bool)
    (V : Fin 0 → Ω → Bool) (p : ℝ≥0) :
    μ (P661NoiseComposition.majorityError x V) =
        P661NoiseComposition.binomialTail 0 x p ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * ((0 : ℕ) : ℝ) * (1 / 2 - δ) ^ 2) := by
  constructor
  · exact majorityError_zero_exact_tail μ x V p
  · simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero] using
      (measureReal_le_one (μ := μ)
        (s := P661NoiseComposition.majorityError x V))

/-- All natural repetition counts, using only actual individual probability
caps. The same premises as P692 are kept uniformly, with no positivity premise. -/
theorem binomial_envelope_and_hoeffding_of_probability_caps
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (x : Bool)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ i, μ.real {ω | V i ω ≠ x} ≤ δ) :
    μ (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  cases M with
  | zero =>
      have hz := zero_exact_tail_and_hoeffding μ δ x V ⟨δ, hδ0⟩
      exact ⟨hz.1.le, hz.2⟩
  | succ n =>
      exact P692GeneralNoise.binomial_envelope_and_hoeffding_of_probability_caps
        μ (Nat.succ_pos n) hδ0 hδ x V hindep hmeas hcap

theorem binomial_envelope_and_hoeffding_of_mean_caps
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (x : Bool)
    (V : Fin M → Ω → Bool) (hindep : iIndepFun V μ)
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ i, (∫ ω, P644Noise.errorScore x (V i ω) ∂μ) ≤ δ) :
    μ (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      μ.real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  cases M with
  | zero =>
      have hz := zero_exact_tail_and_hoeffding μ δ x V ⟨δ, hδ0⟩
      exact ⟨hz.1.le, hz.2⟩
  | succ n =>
      exact P692GeneralNoise.binomial_envelope_and_hoeffding_of_mean_caps
        μ (Nat.succ_pos n) hδ0 hδ x V hindep hmeas hcap

/-- One common target-independent V under separately supplied target laws. -/
theorem perTarget_binomial_envelope_and_hoeffding_of_probability_caps
    {M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (μx x).real {ω | V i ω ≠ x} ≤ δ) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact binomial_envelope_and_hoeffding_of_probability_caps (μx x) hδ0 hδ x V
    (hindep x) hmeas (hcap x)

theorem perTarget_binomial_envelope_and_hoeffding_of_mean_caps
    {M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (∫ ω, P644Noise.errorScore x (V i ω) ∂(μx x)) ≤ δ) :
    ∀ x, (μx x) (P661NoiseComposition.majorityError x V) ≤
        P661NoiseComposition.binomialTail M x ⟨δ, hδ0⟩ ∧
      (μx x).real (P661NoiseComposition.majorityError x V) ≤
        Real.exp (-2 * (M : ℝ) * (1 / 2 - δ) ^ 2) := by
  intro x
  letI : IsProbabilityMeasure (μx x) := hprob x
  exact binomial_envelope_and_hoeffding_of_mean_caps (μx x) hδ0 hδ x V
    (hindep x) hmeas (hcap x)

end SixBirdsQGGR.P716EmptyNoise

#print axioms SixBirdsQGGR.P716EmptyNoise.majorityError_zero_exact_tail
#print axioms SixBirdsQGGR.P716EmptyNoise.zero_exact_tail_and_hoeffding
#print axioms SixBirdsQGGR.P716EmptyNoise.binomial_envelope_and_hoeffding_of_probability_caps
#print axioms SixBirdsQGGR.P716EmptyNoise.binomial_envelope_and_hoeffding_of_mean_caps
#print axioms SixBirdsQGGR.P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps
#print axioms SixBirdsQGGR.P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_mean_caps

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let inventory : Array (Name × String) := #[(`SixBirdsQGGR.P716EmptyNoise.majorityFalse_zero, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.majorityError_zero_false, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.majorityError_zero_true, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.tailIndices_zero_false, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.tailIndices_zero_true, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.binomialTail_zero_false, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.binomialTail_zero_true, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.majorityError_zero_exact_tail, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.majorityError_zero_real, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.zero_exact_tail_and_hoeffding, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.binomial_envelope_and_hoeffding_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.binomial_envelope_and_hoeffding_of_mean_caps, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_probability_caps, "THEOREM"),
    (`SixBirdsQGGR.P716EmptyNoise.perTarget_binomial_envelope_and_hoeffding_of_mean_caps, "THEOREM")]
  let env ← getEnv
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P720 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | _ => "OTHER"
    unless actual == wanted do throwError "P720 wrong kind {n}"
    if info.isUnsafe || info.isPartial then throwError "P720 unsafe/partial {n}"
    logInfo m!"P720_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P720 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P720 unexpected axiom {n}"
  logInfo m!"P720_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P720_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
