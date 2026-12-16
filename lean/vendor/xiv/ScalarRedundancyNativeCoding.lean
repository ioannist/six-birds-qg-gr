import Lean.Util.CollectAxioms
import DisjointBlockPacking
import LogarithmicBlockThreshold
import XIVIdealRepetition

/-! Scalar eligibility and its derived maximum index a SEPARATE ideal Bool code.
No measurement of a scalar-eligible subset is asserted to return the ideal bit.
SOURCE candidate only; genuine accepted producer closure and this consumer's
actual types/axioms/import/object checks remain separate execution gates. -/

noncomputable section

open PublicObjectivity PublicObjectivity.General
open SixBirdsQGGR.P731DisjointBlocks
open SixBirdsQGGR.P734LogarithmicBlocks
open SixBirdsQGGR.P674XIVIdeal

namespace SixBirdsQGGR.P752ScalarRedundancy

def scalarEligible {n : ℕ} (r δ : ℝ) (S : Finset (Fin n)) : Prop :=
  blockError r S.card ≤ δ

def scalarRedundancy (n : ℕ) (r δ : ℝ) : ℕ := n / blockThreshold r δ

/-- The actual global packing construction, indexed by the computed count. -/
def maximumBlocks (n : ℕ) (r δ : ℝ) :
    Fin (scalarRedundancy n r δ) → Finset (Fin n) :=
  canonicalBlocks (Nat.div_mul_le_self n (blockThreshold r δ))

theorem scalarEligible_iff_size {n : ℕ} {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (S : Finset (Fin n)) : scalarEligible r δ S ↔ blockThreshold r δ ≤ S.card := by
  exact blockError_le_iff_blockThreshold_le hr0 hr1 hδ0 hδhalf S.card

theorem scalar_count_le {n m : ℕ} {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (B : Fin m → Finset (Fin n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (he : ∀ i, scalarEligible r δ (B i)) : m ≤ scalarRedundancy n r δ := by
  exact count_le_div (blockThreshold_pos hr0 hr1 hδ0 hδhalf) B hd
    (fun i => (scalarEligible_iff_size hr0 hr1 hδ0 hδhalf (B i)).mp (he i))

theorem maximumBlocks_card (n : ℕ) (r δ : ℝ)
    (i : Fin (scalarRedundancy n r δ)) :
    (maximumBlocks n r δ i).card = blockThreshold r δ := by
  exact canonicalBlocks_card (Nat.div_mul_le_self n (blockThreshold r δ)) i

theorem maximumBlocks_disjoint (n : ℕ) (r δ : ℝ) :
    Pairwise (fun i j => Disjoint (maximumBlocks n r δ i) (maximumBlocks n r δ j)) := by
  exact canonicalBlocks_disjoint (Nat.div_mul_le_self n (blockThreshold r δ))

theorem maximumBlocks_eligible (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (i : Fin (scalarRedundancy n r δ)) : scalarEligible r δ (maximumBlocks n r δ i) := by
  unfold scalarEligible
  rw [maximumBlocks_card]
  exact blockThreshold_error_attained hr0 hr1 hδ0 hδhalf

theorem exists_scalar_blocks_iff_count_le {n m : ℕ} {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, scalarEligible r δ (B i)) ↔
      m ≤ scalarRedundancy n r δ := by
  constructor
  · rintro ⟨B, hd, he⟩
    exact scalar_count_le hr0 hr1 hδ0 hδhalf B hd he
  · intro hm
    change m ≤ n / blockThreshold r δ at hm
    have hfit : m * blockThreshold r δ ≤ n :=
      (Nat.le_div_iff_mul_le (blockThreshold_pos hr0 hr1 hδ0 hδhalf)).mp hm
    obtain ⟨B, hd, hs⟩ := exists_exact_blocks_of_mul_le hfit
    refine ⟨B, hd, fun i => ?_⟩
    exact (scalarEligible_iff_size hr0 hr1 hδ0 hδhalf (B i)).mpr (hs i).symm.le

theorem scalar_redundancy_attained_maximum (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ B : Fin (scalarRedundancy n r δ) → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (B i).card = blockThreshold r δ) ∧
      (∀ i, scalarEligible r δ (B i)) ∧
      ∀ (m : ℕ) (C : Fin m → Finset (Fin n)),
        Pairwise (fun i j => Disjoint (C i) (C j)) →
        (∀ i, scalarEligible r δ (C i)) → m ≤ scalarRedundancy n r δ := by
  exact ⟨maximumBlocks n r δ, maximumBlocks_disjoint n r δ,
    maximumBlocks_card n r δ, maximumBlocks_eligible n hr0 hr1 hδ0 hδhalf,
    fun m C hd he => scalar_count_le hr0 hr1 hδ0 hδhalf C hd he⟩

theorem scalarRedundancy_zero_carrier (r δ : ℝ) : scalarRedundancy 0 r δ = 0 := by
  simp [scalarRedundancy]

theorem scalar_count_zero_carrier {m : ℕ} {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (B : Fin m → Finset (Fin 0))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (he : ∀ i, scalarEligible r δ (B i)) : m = 0 := by
  have h := scalar_count_le hr0 hr1 hδ0 hδhalf B hd he
  have hm0 : m ≤ 0 := by simpa [scalarRedundancy] using h
  exact Nat.eq_zero_of_le_zero hm0

/-- The very same Fin R labels index the actual constructed ideal tests.
The tests read the ideal world bit; they are not measurements on the subsets. -/
theorem derived_publicTests_card (n : ℕ) (r δ : ℝ) :
    (publicTests (scalarRedundancy n r δ)).tests.card = scalarRedundancy n r δ := by
  exact publicTests_card (scalarRedundancy n r δ)

theorem derived_codeword_is_repetition (n : ℕ) (r δ : ℝ) (world : Bool) :
    distinctTranscriptReadout (scalarRedundancy n r δ)
      (codeword (publicTests (scalarRedundancy n r δ))
        (distinctGroup (scalarRedundancy n r δ)) world) = (fun _ => world) := by
  exact distinct_codeword_is_repetition (scalarRedundancy n r δ) world

theorem derived_groupDistance (n : ℕ) (r δ : ℝ) (a b : Bool) (hab : a ≠ b) :
    groupDistance (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) a b = scalarRedundancy n r δ := by
  exact distinct_groupDistance (scalarRedundancy n r δ) a b hab

theorem derived_targetDistance (n : ℕ) (r δ : ℝ) :
    targetDistance (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) (id : Bool → Bool) =
      (scalarRedundancy n r δ : ℕ∞) := by
  exact distinct_targetDistance (scalarRedundancy n r δ)

theorem derived_robust_erasure_iff (n : ℕ) (r δ : ℝ) (b : ℕ) :
    RobustIdentifiable (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) (id : Bool → Bool)
      (cardinalScope (Fin (scalarRedundancy n r δ)) b) ↔ b + 1 ≤ scalarRedundancy n r δ := by
  exact distinct_robust_erasure_iff (scalarRedundancy n r δ) b

theorem derived_known_erasure_decoder_iff (n : ℕ) (r δ : ℝ) (b : ℕ) :
    ErasureDecodable (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) (id : Bool → Bool)
      (cardinalScope (Fin (scalarRedundancy n r δ)) b) ↔ b + 1 ≤ scalarRedundancy n r δ := by
  exact distinct_known_erasure_decoder_iff (scalarRedundancy n r δ) b

theorem derived_unknown_corruption_decoder_iff (n : ℕ) (r δ : ℝ) (b : ℕ) :
    corruptionDecodable (scalarRedundancy n r δ) (distinctGroup (scalarRedundancy n r δ)) b ↔
      2 * b + 1 ≤ scalarRedundancy n r δ := by
  exact distinct_unknown_corruption_decoder_iff (scalarRedundancy n r δ) b

theorem zero_carrier_no_erasure_decoder (r δ : ℝ) (b : ℕ) :
    ¬ ErasureDecodable (publicTests (scalarRedundancy 0 r δ))
      (distinctGroup (scalarRedundancy 0 r δ)) (id : Bool → Bool)
      (cardinalScope (Fin (scalarRedundancy 0 r δ)) b) := by
  rw [scalarRedundancy_zero_carrier]
  exact zero_repetition_no_erasure_decoder b

theorem zero_carrier_no_corruption_decoder (r δ : ℝ) (b : ℕ) :
    ¬ corruptionDecodable (scalarRedundancy 0 r δ) (distinctGroup (scalarRedundancy 0 r δ)) b := by
  rw [scalarRedundancy_zero_carrier]
  exact zero_repetition_no_corruption_decoder b

theorem derived_commonRoot_targetDistance (n : ℕ) (r δ : ℝ)
    (hR : 0 < scalarRedundancy n r δ) :
    targetDistance (publicTests (scalarRedundancy n r δ))
      (commonRootGroup (scalarRedundancy n r δ)) (id : Bool → Bool) = 1 := by
  exact commonRoot_targetDistance (scalarRedundancy n r δ) hR

theorem derived_commonRoot_cannot_correct_one_group (n : ℕ) (r δ : ℝ)
    (hR : 0 < scalarRedundancy n r δ) :
    ¬ corruptionDecodable (scalarRedundancy n r δ) (commonRootGroup (scalarRedundancy n r δ)) 1 := by
  exact commonRoot_cannot_correct_one_group (scalarRedundancy n r δ) hR

theorem control11_twentieth : scalarRedundancy 11 (9 / 10) (1 / 20) = 1 := by
  norm_num [scalarRedundancy, control_delta_twentieth_threshold8]

theorem control22_twentieth : scalarRedundancy 22 (9 / 10) (1 / 20) = 2 := by
  norm_num [scalarRedundancy, control_delta_twentieth_threshold8]

theorem control11_hundredth : scalarRedundancy 11 (9 / 10) (1 / 100) = 0 := by
  norm_num [scalarRedundancy, control_delta_hundredth_threshold16]

theorem control22_hundredth : scalarRedundancy 22 (9 / 10) (1 / 100) = 1 := by
  norm_num [scalarRedundancy, control_delta_hundredth_threshold16]

/-- One computed count simultaneously indexes an attained scalar packing and
a separately constructed ideal code. There is no supplied hsize:M=R premise. -/
theorem scalar_maximum_and_ideal_code (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (b : ℕ) :
    (∃ B : Fin (scalarRedundancy n r δ) → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (B i).card = blockThreshold r δ) ∧
      (∀ i, scalarEligible r δ (B i)) ∧
      ∀ (m : ℕ) (C : Fin m → Finset (Fin n)),
        Pairwise (fun i j => Disjoint (C i) (C j)) →
        (∀ i, scalarEligible r δ (C i)) → m ≤ scalarRedundancy n r δ) ∧
    targetDistance (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) (id : Bool → Bool) =
      (scalarRedundancy n r δ : ℕ∞) ∧
    (ErasureDecodable (publicTests (scalarRedundancy n r δ))
      (distinctGroup (scalarRedundancy n r δ)) (id : Bool → Bool)
      (cardinalScope (Fin (scalarRedundancy n r δ)) b) ↔ b + 1 ≤ scalarRedundancy n r δ) ∧
    (corruptionDecodable (scalarRedundancy n r δ) (distinctGroup (scalarRedundancy n r δ)) b ↔
      2 * b + 1 ≤ scalarRedundancy n r δ) := by
  exact ⟨scalar_redundancy_attained_maximum n hr0 hr1 hδ0 hδhalf,
    derived_targetDistance n r δ, derived_known_erasure_decoder_iff n r δ b,
    derived_unknown_corruption_decoder_iff n r δ b⟩

end SixBirdsQGGR.P752ScalarRedundancy

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `ScalarRedundancyNativeCoding do throwError "P757 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P752ScalarRedundancy.scalarEligible, "DEFINITION"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalarRedundancy, "DEFINITION"),
    (`SixBirdsQGGR.P752ScalarRedundancy.maximumBlocks, "DEFINITION"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalarEligible_iff_size, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalar_count_le, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.maximumBlocks_card, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.maximumBlocks_disjoint, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.maximumBlocks_eligible, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.exists_scalar_blocks_iff_count_le, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalar_redundancy_attained_maximum, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalarRedundancy_zero_carrier, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalar_count_zero_carrier, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_publicTests_card, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_codeword_is_repetition, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_groupDistance, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_robust_erasure_iff, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_known_erasure_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_unknown_corruption_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.zero_carrier_no_erasure_decoder, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.zero_carrier_no_corruption_decoder, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_commonRoot_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.derived_commonRoot_cannot_correct_one_group, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.control11_twentieth, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.control22_twentieth, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.control11_hundredth, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.control22_hundredth, "THEOREM"),
    (`SixBirdsQGGR.P752ScalarRedundancy.scalar_maximum_and_ideal_code, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P757 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P757 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P757 unsafe/partial {n}"
    logInfo m!"P757_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P757 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P757 unexpected axiom {n}"
  logInfo m!"P757_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P757_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"


#print axioms SixBirdsQGGR.P752ScalarRedundancy.scalarEligible_iff_size
#print axioms SixBirdsQGGR.P752ScalarRedundancy.exists_scalar_blocks_iff_count_le
#print axioms SixBirdsQGGR.P752ScalarRedundancy.scalar_redundancy_attained_maximum
#print axioms SixBirdsQGGR.P752ScalarRedundancy.derived_targetDistance
#print axioms SixBirdsQGGR.P752ScalarRedundancy.derived_known_erasure_decoder_iff
#print axioms SixBirdsQGGR.P752ScalarRedundancy.derived_unknown_corruption_decoder_iff
#print axioms SixBirdsQGGR.P752ScalarRedundancy.derived_commonRoot_cannot_correct_one_group
#print axioms SixBirdsQGGR.P752ScalarRedundancy.scalar_maximum_and_ideal_code
