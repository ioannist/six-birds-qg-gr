import Lean.Util.CollectAxioms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Scalar analytic component for the fixed binary overlap model.
No state, measurement, fragment or physical-independence bridge is assumed.
SOURCE candidate only: no compilation or axiom check has been performed. -/

noncomputable section

namespace SixBirdsQGGR.P734LogarithmicBlocks

def tolerance (δ : ℝ) : ℝ := 4 * δ * (1 - δ)

def logarithmicSize (r δ : ℝ) : ℝ :=
  Real.log (tolerance δ) / (2 * Real.log r)

def blockThreshold (r δ : ℝ) : ℕ := Nat.ceil (logarithmicSize r δ)

def scalarError (s : ℝ) : ℝ := (1 - Real.sqrt (1 - s)) / 2

def blockError (r : ℝ) (k : ℕ) : ℝ := scalarError (r ^ (2 * k))

theorem tolerance_pos {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    0 < tolerance δ := by
  unfold tolerance
  exact mul_pos (mul_pos (by norm_num) hδ0) (by linarith)

theorem tolerance_lt_one {δ : ℝ} (hδhalf : δ < 1 / 2) :
    tolerance δ < 1 := by
  have hgap : 0 < 1 - 2 * δ := by linarith
  have hsq := sq_pos_of_pos hgap
  unfold tolerance
  nlinarith

theorem logarithmic_denominator_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * Real.log r < 0 := by
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hr0 hr1)

theorem logarithmicSize_pos {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) : 0 < logarithmicSize r δ := by
  unfold logarithmicSize
  exact div_pos_of_neg_of_neg
    (Real.log_neg (tolerance_pos hδ0 hδhalf) (tolerance_lt_one hδhalf))
    (logarithmic_denominator_neg hr0 hr1)

theorem blockThreshold_pos {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) : 0 < blockThreshold r δ := by
  exact Nat.ceil_pos.mpr (logarithmicSize_pos hr0 hr1 hδ0 hδhalf)

theorem power_le_iff_logarithmicSize_le {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) : r ^ (2 * k) ≤ tolerance δ ↔ logarithmicSize r δ ≤ (k : ℝ) := by
  have hlogpow : Real.log (r ^ (2 * k)) = (k : ℝ) * (2 * Real.log r) := by
    simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  calc
    r ^ (2 * k) ≤ tolerance δ ↔ Real.log (r ^ (2 * k)) ≤ Real.log (tolerance δ) :=
      (Real.log_le_log_iff (pow_pos hr0 _) (tolerance_pos hδ0 hδhalf)).symm
    _ ↔ (k : ℝ) * (2 * Real.log r) ≤ Real.log (tolerance δ) := by rw [hlogpow]
    _ ↔ logarithmicSize r δ ≤ (k : ℝ) := by
      unfold logarithmicSize
      exact (div_le_iff_of_neg (logarithmic_denominator_neg hr0 hr1)).symm

theorem power_le_iff_blockThreshold_le {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) : r ^ (2 * k) ≤ tolerance δ ↔ blockThreshold r δ ≤ k := by
  unfold blockThreshold
  exact (power_le_iff_logarithmicSize_le hr0 hr1 hδ0 hδhalf k).trans Nat.ceil_le.symm

theorem power_le_iff_natural_ceiling {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) : r ^ (2 * k) ≤ 4 * δ * (1 - δ) ↔
      Nat.ceil (Real.log (4 * δ * (1 - δ)) / (2 * Real.log r)) ≤ k := by
  exact power_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf k

theorem blockThreshold_power_attained {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    r ^ (2 * blockThreshold r δ) ≤ tolerance δ := by
  exact (power_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf _).mpr le_rfl

theorem power_strictly_fails_below_threshold {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) (hk : k < blockThreshold r δ) : tolerance δ < r ^ (2 * k) := by
  apply lt_of_not_ge
  intro hp
  exact (Nat.not_le_of_lt hk)
    ((power_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf k).mp hp)

theorem scalarError_le_iff {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) :
    scalarError s ≤ δ ↔ s ≤ tolerance δ := by
  have hleft : 0 ≤ 1 - 2 * δ := by linarith
  have hright : 0 ≤ 1 - s := by linarith
  calc
    scalarError s ≤ δ ↔ 1 - 2 * δ ≤ Real.sqrt (1 - s) := by
      unfold scalarError
      constructor <;> intro h <;> linarith
    _ ↔ (1 - 2 * δ) ^ 2 ≤ 1 - s := Real.le_sqrt hleft hright
    _ ↔ s ≤ tolerance δ := by
      unfold tolerance
      constructor <;> intro h <;> nlinarith

theorem blockError_le_iff_power {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (k : ℕ) :
    blockError r k ≤ δ ↔ r ^ (2 * k) ≤ tolerance δ := by
  exact scalarError_le_iff (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1) hδ0 hδhalf

theorem scalar_block_formula_le_iff {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (k : ℕ) :
    (1 - Real.sqrt (1 - r ^ (2 * k))) / 2 ≤ δ ↔
      r ^ (2 * k) ≤ 4 * δ * (1 - δ) := by
  exact blockError_le_iff_power hr0 hr1 hδ0 hδhalf k

theorem blockError_le_iff_blockThreshold_le {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) : blockError r k ≤ δ ↔ blockThreshold r δ ≤ k := by
  exact (blockError_le_iff_power hr0.le hr1.le hδ0.le hδhalf.le k).trans
    (power_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf k)

theorem blockThreshold_error_attained {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    blockError r (blockThreshold r δ) ≤ δ := by
  exact (blockError_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf _).mpr le_rfl

theorem blockThreshold_minimal {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) (hk : blockError r k ≤ δ) : blockThreshold r δ ≤ k := by
  exact (blockError_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf k).mp hk

theorem blockThreshold_isLeast {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    IsLeast {k : ℕ | blockError r k ≤ δ} (blockThreshold r δ) := by
  exact ⟨blockThreshold_error_attained hr0 hr1 hδ0 hδhalf,
    fun {k} hk => blockThreshold_minimal hr0 hr1 hδ0 hδhalf k hk⟩

theorem empty_block_error (r : ℝ) : blockError r 0 = 1 / 2 := by
  norm_num [blockError, scalarError]

theorem zero_overlap_positive_block (k : ℕ) (hk : 0 < k) : blockError 0 k = 0 := by
  have hexp : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hk)
  norm_num [blockError, scalarError, zero_pow hexp]

theorem one_overlap_error (k : ℕ) : blockError 1 k = 1 / 2 := by
  norm_num [blockError, scalarError]

theorem zero_overlap_eligible_iff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) : blockError 0 k ≤ δ ↔ 0 < k := by
  by_cases hk : k = 0
  · subst k
    rw [empty_block_error]
    constructor
    · intro h
      exact (not_le_of_gt hδhalf h).elim
    · intro h
      omega
  · rw [zero_overlap_positive_block k (Nat.pos_of_ne_zero hk)]
    exact ⟨fun _ => Nat.pos_of_ne_zero hk, fun _ => hδ0⟩

theorem one_overlap_no_eligible_block {δ : ℝ} (hδhalf : δ < 1 / 2) (k : ℕ) :
    ¬ blockError 1 k ≤ δ := by
  rw [one_overlap_error]
  exact not_le_of_gt hδhalf

theorem interior_no_zero_error_block {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    ¬ blockError r k ≤ 0 := by
  intro h
  have hp := (blockError_le_iff_power hr0.le hr1.le
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) k).mp h
  have hp0 : r ^ (2 * k) ≤ 0 := by simpa [tolerance] using hp
  exact (not_le_of_gt (pow_pos hr0 (2 * k))) hp0

theorem control_delta_twentieth_fail7 :
    tolerance (1 / 20) < (9 / 10 : ℝ) ^ (2 * 7) := by
  norm_num [tolerance]

theorem control_delta_twentieth_pass8 :
    (9 / 10 : ℝ) ^ (2 * 8) ≤ tolerance (1 / 20) := by
  norm_num [tolerance]

theorem control_delta_twentieth_threshold8 : blockThreshold (9 / 10) (1 / 20) = 8 := by
  have h8 : blockThreshold (9 / 10) (1 / 20) ≤ 8 :=
    (power_le_iff_blockThreshold_le (r := (9 / 10 : ℝ)) (δ := (1 / 20 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 8).mp control_delta_twentieth_pass8
  have hnot7 : ¬ blockThreshold (9 / 10) (1 / 20) ≤ 7 := by
    intro h7
    have hp := (power_le_iff_blockThreshold_le (r := (9 / 10 : ℝ)) (δ := (1 / 20 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 7).mpr h7
    exact (not_le_of_gt control_delta_twentieth_fail7) hp
  omega

theorem control_delta_hundredth_fail15 :
    tolerance (1 / 100) < (9 / 10 : ℝ) ^ (2 * 15) := by
  norm_num [tolerance]

theorem control_delta_hundredth_pass16 :
    (9 / 10 : ℝ) ^ (2 * 16) ≤ tolerance (1 / 100) := by
  norm_num [tolerance]

theorem control_delta_hundredth_threshold16 : blockThreshold (9 / 10) (1 / 100) = 16 := by
  have h16 : blockThreshold (9 / 10) (1 / 100) ≤ 16 :=
    (power_le_iff_blockThreshold_le (r := (9 / 10 : ℝ)) (δ := (1 / 100 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 16).mp control_delta_hundredth_pass16
  have hnot15 : ¬ blockThreshold (9 / 10) (1 / 100) ≤ 15 := by
    intro h15
    have hp := (power_le_iff_blockThreshold_le (r := (9 / 10 : ℝ)) (δ := (1 / 100 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 15).mpr h15
    exact (not_le_of_gt control_delta_hundredth_fail15) hp
  omega

end SixBirdsQGGR.P734LogarithmicBlocks

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `LogarithmicBlockThreshold do throwError "P741 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P734LogarithmicBlocks.tolerance, "DEFINITION"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.logarithmicSize, "DEFINITION"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold, "DEFINITION"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.scalarError, "DEFINITION"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockError, "DEFINITION"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.tolerance_pos, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.tolerance_lt_one, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.logarithmic_denominator_neg, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.logarithmicSize_pos, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_pos, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.power_le_iff_logarithmicSize_le, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.power_le_iff_blockThreshold_le, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.power_le_iff_natural_ceiling, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_power_attained, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.power_strictly_fails_below_threshold, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.scalarError_le_iff, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockError_le_iff_power, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.scalar_block_formula_le_iff, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockError_le_iff_blockThreshold_le, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_error_attained, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_minimal, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_isLeast, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.empty_block_error, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.zero_overlap_positive_block, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.one_overlap_error, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.zero_overlap_eligible_iff, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.one_overlap_no_eligible_block, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.interior_no_zero_error_block, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_twentieth_fail7, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_twentieth_pass8, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_twentieth_threshold8, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_hundredth_fail15, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_hundredth_pass16, "THEOREM"),
    (`SixBirdsQGGR.P734LogarithmicBlocks.control_delta_hundredth_threshold16, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P741 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P741 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P741 unsafe/partial {n}"
    logInfo m!"P741_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P741 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P741 unexpected axiom {n}"
  logInfo m!"P741_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P741_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"


#print axioms SixBirdsQGGR.P734LogarithmicBlocks.power_le_iff_natural_ceiling
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.scalar_block_formula_le_iff
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.blockThreshold_isLeast
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.empty_block_error
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.zero_overlap_eligible_iff
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.one_overlap_no_eligible_block
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.control_delta_twentieth_threshold8
#print axioms SixBirdsQGGR.P734LogarithmicBlocks.control_delta_hundredth_threshold16
