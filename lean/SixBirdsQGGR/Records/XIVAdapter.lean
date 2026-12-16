import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.PureBinaryDiscrimination
import Mathlib.Data.Nat.Find
import PureTensorBlockOverlap
import ScalarRedundancyNativeCoding
import Mathlib.Data.Fintype.Powerset

/-! SOURCE ONLY. A fixed ORIGINAL four-path binary pair, actual selected product
kets, sharp overlap-eligible block packing, and failures grouped by those exact
nonempty subsets. No scalar comparison is redefined as measured error. The
optimal-POVM identification needed for physical R_delta remains explicit. -/
noncomputable section
open scoped BigOperators
open PublicObjectivity PublicObjectivity.General
namespace SixBirdsQGGR.Records.XIVFragmentApplication
open SixBirdsQGGR.P751PureTensorBlocks
open SixBirdsQGGR.P752ScalarRedundancy
open SixBirdsQGGR.P734LogarithmicBlocks
open SixBirdsQGGR.P674XIVIdeal

/-- The two ideal worlds name a FIXED original pointer-label pair, not four-label recovery. -/
def pathLabel (x y : Fin 2 × Fin 2) : Bool → Fin 2 × Fin 2
  | false => x
  | true => y

theorem pathLabel_injective (x y : Fin 2 × Fin 2) (hxy : x ≠ y) :
    Function.Injective (pathLabel x y) := by
  intro u v he
  cases u <;> cases v
  · rfl
  · exact False.elim (hxy he)
  · exact False.elim (hxy he.symm)
  · rfl

universe v
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)]

/-- Literal amplitudes on the selected fragment product basis for that world. -/
def fragmentKet (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) (world : Bool) :
    ((i : S) → F i.val) → ℂ :=
  selectedKet S (fun i => a i (pathLabel x y world))

def overlapEligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) (S : Finset (Fin n)) : Prop :=
  scalarComparison (fragmentKet a x y S false) (fragmentKet a x y S true) ≤ δ

theorem fragmentKet_normalized (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    (S : Finset (Fin n)) (world : Bool) : normalized (fragmentKet a x y S world) :=
  normalized_selected S _ (fun i _ => ha i (pathLabel x y world))

theorem fragment_pairing (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) (r : ℝ)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r) :
    ‖pairing (fragmentKet a x y S false) (fragmentKet a x y S true)‖ = r ^ S.card :=
  pairing_selected_norm S (fun i => a i x) (fun i => a i y) r (fun i _ => hr i)

/-- Exact scalar identity of the SAME actual selected states; not a Born theorem. -/
theorem fragment_comparison (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) (r : ℝ)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r) :
    scalarComparison (fragmentKet a x y S false) (fragmentKet a x y S true) =
      blockError r S.card :=
  selected_comparison_eq_blockError S (fun i => a i x) (fun i => a i y) r
    (fun i _ => hr i)

theorem eligible_iff_scalar (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) (r δ : ℝ)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r) :
    overlapEligible a x y δ S ↔ scalarEligible r δ S := by
  unfold overlapEligible scalarEligible
  rw [fragment_comparison a x y S r hr]

theorem eligible_iff_size (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) {r δ : ℝ}
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    overlapEligible a x y δ S ↔ blockThreshold r δ ≤ S.card :=
  (eligible_iff_scalar a x y S r δ hr).trans
    (scalarEligible_iff_size hr0 hr1 hδ0 hδhalf S)

/-- Universal maximum now concerns actual ket-overlap eligibility, not size alone. -/
theorem actual_overlap_count_le (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) {r δ : ℝ}
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    {m : ℕ} (B : Fin m → Finset (Fin n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (he : ∀ i, overlapEligible a x y δ (B i)) : m ≤ scalarRedundancy n r δ :=
  scalar_count_le hr0 hr1 hδ0 hδhalf B hd
    (fun i => (eligible_iff_scalar a x y (B i) r δ hr).mp (he i))

theorem canonical_ket_blocks_eligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) {r δ : ℝ}
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (i : Fin (scalarRedundancy n r δ)) :
    overlapEligible a x y δ (maximumBlocks n r δ i) :=
  (eligible_iff_scalar a x y _ r δ hr).mpr
    (maximumBlocks_eligible n hr0 hr1 hδ0 hδhalf i)

/-- Both directions of the feasible-count theorem on the actual same kets. -/
theorem actual_overlap_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) {r δ : ℝ}
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (m : ℕ) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, overlapEligible a x y δ (B i)) ↔ m ≤ scalarRedundancy n r δ := by
  constructor
  · rintro ⟨B,hd,he⟩
    exact actual_overlap_count_le a x y hr hr0 hr1 hδ0 hδhalf B hd he
  · intro hm
    obtain ⟨B,hd,he⟩ := (exists_scalar_blocks_iff_count_le hr0 hr1 hδ0 hδhalf).mpr hm
    exact ⟨B,hd,fun i => (eligible_iff_scalar a x y _ r δ hr).mpr (he i)⟩

/-- Failure coordinates are the actual selected subsets, not fresh occurrence labels. -/
def blockGroup (n : ℕ) (r δ : ℝ) :
    Fin (scalarRedundancy n r δ) → Finset (Fin n) := maximumBlocks n r δ

/-- M counts the used actual subset-valued groups; its size is proved below. -/
def usedBlockCount (n : ℕ) (r δ : ℝ) : ℕ :=
  (Finset.univ.image (blockGroup n r δ)).card

theorem blockGroup_disjoint (n : ℕ) (r δ : ℝ) :
    Pairwise (fun i j => Disjoint (blockGroup n r δ i) (blockGroup n r δ j)) :=
  maximumBlocks_disjoint n r δ

theorem blockGroup_nonempty (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (i : Fin (scalarRedundancy n r δ)) : (blockGroup n r δ i).Nonempty := by
  apply Finset.card_pos.mp
  change 0 < (maximumBlocks n r δ i).card
  rw [maximumBlocks_card]
  exact blockThreshold_pos hr0 hr1 hδ0 hδhalf

/-- Distinctness follows from disjoint nonempty actual blocks, not ancestry labels. -/
theorem blockGroup_injective (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    Function.Injective (blockGroup n r δ) := by
  intro i j he
  by_contra hij
  have hd := blockGroup_disjoint n r δ hij
  change Disjoint (blockGroup n r δ i) (blockGroup n r δ j) at hd
  rw [he] at hd
  have hz := (Finset.disjoint_self_iff_empty _).mp hd
  exact (blockGroup_nonempty n hr0 hr1 hδ0 hδhalf j).ne_empty hz

theorem usedBlockCount_eq_maximum (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    usedBlockCount n r δ = scalarRedundancy n r δ :=
  injective_usedGroups_card _ (blockGroup n r δ)
    (blockGroup_injective n hr0 hr1 hδ0 hδhalf)

theorem usedBlockCount_eq_div (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    usedBlockCount n r δ = n / blockThreshold r δ :=
  usedBlockCount_eq_maximum n hr0 hr1 hδ0 hδhalf

/-- Lawful native tests are attached to the actual selected blocks and same pair-world. -/
theorem block_codeword_reading (n : ℕ) (r δ : ℝ) (world : Bool)
    (g : Finset (Fin n))
    (t : {t : Fin (scalarRedundancy n r δ) //
      t ∈ (publicTests (scalarRedundancy n r δ)).tests ∧ blockGroup n r δ t = g}) :
    codeword (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) world g t = world :=
  codeword_reading _ _ world g t

theorem actual_groupDistance (n : ℕ) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (a b : Bool) (hab : a ≠ b) :
    groupDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) a b =
      usedBlockCount n r δ := groupDistance_eq_usedGroups _ _ a b hab

theorem actual_targetDistance (n : ℕ) (r δ : ℝ) :
    targetDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
      (id : Bool → Bool) = (usedBlockCount n r δ : ℕ∞) :=
  targetDistance_eq_usedGroups _ _

theorem actual_erasure_threshold (n : ℕ) (r δ : ℝ) (b : ℕ) :
    ErasureDecodable (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
      (id : Bool → Bool) (cardinalScope (Finset (Fin n)) b) ↔ b + 1 ≤ usedBlockCount n r δ :=
  known_erasure_decoder_iff_usedGroups _ _ b

theorem actual_corruption_threshold (n : ℕ) (r δ : ℝ) (b : ℕ) :
    corruptionDecodable (scalarRedundancy n r δ) (blockGroup n r δ) b ↔
      2 * b + 1 ≤ usedBlockCount n r δ := unknown_corruption_decoder_iff_usedGroups _ _ b

/-- Return to the ORIGINAL pointer-label target, not merely an unrelated Bool task. -/
theorem pointer_targetDistance (n : ℕ) (r δ : ℝ)
    (x y : Fin 2 × Fin 2) (hxy : x ≠ y) :
    targetDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
      (pathLabel x y) = (usedBlockCount n r δ : ℕ∞) := by
  apply le_antisymm
  · change sInf {d : ℕ∞ | ∃ u v : Bool, pathLabel x y u ≠ pathLabel x y v ∧
        d = groupDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) u v} ≤ _
    apply sInf_le
    refine ⟨false,true,hxy,?_⟩
    exact congrArg (fun k : ℕ => (k : ℕ∞))
      (groupDistance_eq_usedGroups _ _ false true (by decide)).symm
  · apply (T1_2_le_targetDistance_iff _ _ (pathLabel x y) _).mpr
    intro u v huv
    have hne : u ≠ v := fun he => huv (congrArg (pathLabel x y) he)
    simpa only [groupDistance_eq_usedGroups _ _ u v hne] using
      (le_refl (usedBlockCount n r δ : ℕ∞))

theorem pointer_erasure_threshold (n : ℕ) (r δ : ℝ)
    (x y : Fin 2 × Fin 2) (hxy : x ≠ y) (b : ℕ) :
    ErasureDecodable (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
      (pathLabel x y) (cardinalScope (Finset (Fin n)) b) ↔ b + 1 ≤ usedBlockCount n r δ := by
  have h := T2_2_erasure_decoder_iff_distance
    (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) (pathLabel x y) b
  rw [pointer_targetDistance n r δ x y hxy] at h
  exact_mod_cast h

theorem pointer_corruption_threshold (n : ℕ) (r δ : ℝ)
    (x y : Fin 2 × Fin 2) (hxy : x ≠ y) (b : ℕ) :
    (∃ dec : ((g : Finset (Fin n)) →
        Transcript (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) g) → Fin 2 × Fin 2,
      ∀ (world : Bool) report,
        Corruption b (codeword (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) world)
          report → dec report = pathLabel x y world) ↔
      2 * b + 1 ≤ usedBlockCount n r δ := by
  have h := T2_1_corruption_decoder_iff
    (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) (pathLabel x y) b
  rw [pointer_targetDistance n r δ x y hxy] at h
  exact_mod_cast h

/-- Exact joint application return; no hsize:M=R assumption and no measurement claim. -/
theorem overlap_maximum_grouped_ideal_return
    (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ) (x y : Fin 2 × Fin 2)
    (ha : ∀ i z, normalized (a i z)) (hxy : x ≠ y)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (b : ℕ) :
    Function.Injective (pathLabel x y) ∧
      (∀ (i : Fin (scalarRedundancy n r δ)) (world : Bool),
        normalized (fragmentKet a x y (blockGroup n r δ i) world)) ∧
      (∀ i : Fin (scalarRedundancy n r δ), overlapEligible a x y δ (blockGroup n r δ i)) ∧
      (∀ m, (∃ B : Fin m → Finset (Fin n),
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
          ∀ i, overlapEligible a x y δ (B i)) ↔ m ≤ usedBlockCount n r δ) ∧
      targetDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
        (pathLabel x y) = (usedBlockCount n r δ : ℕ∞) ∧
      (ErasureDecodable (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
        (pathLabel x y) (cardinalScope (Finset (Fin n)) b) ↔ b + 1 ≤ usedBlockCount n r δ) ∧
      (corruptionDecodable (scalarRedundancy n r δ) (blockGroup n r δ) b ↔
        2 * b + 1 ≤ usedBlockCount n r δ) := by
  refine ⟨pathLabel_injective x y hxy,
    (fun i world => fragmentKet_normalized a ha x y (blockGroup n r δ i) world),
    canonical_ket_blocks_eligible a x y hr hr0 hr1 hδ0 hδhalf, ?_,
    pointer_targetDistance n r δ x y hxy, pointer_erasure_threshold n r δ x y hxy b,
    actual_corruption_threshold n r δ b⟩
  intro m
  rw [usedBlockCount_eq_maximum n hr0 hr1 hδ0 hδhalf]
  exact actual_overlap_feasible_iff a x y hr hr0 hr1 hδ0 hδhalf m

theorem empty_overlap_ineligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ overlapEligible a x y δ ∅ := by
  unfold overlapEligible fragmentKet
  rw [empty_scalar_comparison]
  exact not_le.mpr hδ

/-- Many fragment blocks can still be declared to fail at one common root. -/
theorem common_root_control (n : ℕ) {r δ : ℝ}
    (hR : 0 < scalarRedundancy n r δ) :
    targetDistance (publicTests (scalarRedundancy n r δ))
      (commonRootGroup (scalarRedundancy n r δ)) (id : Bool → Bool) = 1 ∧
      ¬ corruptionDecodable (scalarRedundancy n r δ)
        (commonRootGroup (scalarRedundancy n r δ)) 1 :=
  ⟨commonRoot_targetDistance _ hR, commonRoot_cannot_correct_one_group _ hR⟩

end SixBirdsQGGR.Records.XIVFragmentApplication

#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.fragmentKet_normalized
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.fragment_comparison
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.actual_overlap_feasible_iff
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.blockGroup_injective
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.usedBlockCount_eq_div
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.actual_targetDistance
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.actual_erasure_threshold
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.actual_corruption_threshold
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.pointer_targetDistance
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.pointer_erasure_threshold
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.pointer_corruption_threshold
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.overlap_maximum_grouped_ideal_return
#print axioms SixBirdsQGGR.Records.XIVFragmentApplication.common_root_control

/-! NEW P1014 extension. The imported optimality theorem must come from the
exact genuine recovered P630 producer; no axiom or assumed optimality field
stands in for that presently pending artifact. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Records.FragmentPOVMEligibility
open SixBirdsQGGR.P751PureTensorBlocks
open SixBirdsQGGR.P752ScalarRedundancy
open SixBirdsQGGR.P734LogarithmicBlocks
open SixBirdsQGGR.P674XIVIdeal
open SixBirdsQGGR.Records.XIVFragmentApplication
open PublicObjectivity PublicObjectivity.General

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Ordinary two-outcome Born error, equal priors; E guesses the false/left state. -/
def effectError (E : Matrix A A ℂ) (u v : A → ℂ) : ℝ :=
  ((Matrix.trace ((1 - E) * SixBirdsQGGR.P579.pure u)).re +
    (Matrix.trace (E * SixBirdsQGGR.P579.pure v)).re) / 2

def povmEligible (u v : A → ℂ) (δ : ℝ) : Prop :=
  ∃ E : Matrix A A ℂ, SixBirdsQGGR.P579.LegalEffect E ∧ effectError E u v ≤ δ

theorem error_eq_one_sub_success (E : Matrix A A ℂ) (u v : A → ℂ)
    (hu : normalized u) (hv : normalized v) :
    effectError E u v = 1 - SixBirdsQGGR.P579.success E u v := by
  simp only [effectError, SixBirdsQGGR.P579.success, SixBirdsQGGR.P579.correctLeft,
    SixBirdsQGGR.P579.correctRight, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    SixBirdsQGGR.P579.trace_pure u hu, SixBirdsQGGR.P579.trace_pure v hv,
    Complex.sub_re, Complex.one_re]
  ring

theorem minimumError_eq_comparison (u v : A → ℂ) :
    SixBirdsQGGR.P579.minimumError u v = scalarComparison u v := by
  unfold SixBirdsQGGR.P579.minimumError SixBirdsQGGR.P579.gap
    SixBirdsQGGR.P579.overlapSq scalarComparison
  simp only [Complex.normSq_eq_norm_sq, SixBirdsQGGR.P579.pairing, pairing]

/-- Actual attaining legal effect, not a presumed value of a minimum. -/
theorem optimal_effect_error (u v : A → ℂ) (hu : normalized u) (hv : normalized v) :
    SixBirdsQGGR.P579.LegalEffect (SixBirdsQGGR.P579.optimalEffect u v) ∧
      effectError (SixBirdsQGGR.P579.optimalEffect u v) u v = scalarComparison u v := by
  have h := SixBirdsQGGR.P579.pure_binary_optimality u v hu hv
  refine ⟨h.1, ?_⟩
  rw [error_eq_one_sub_success _ u v hu hv, h.2.1]
  change 1 - (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 =
    (1 - Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2
  ring

/-- The converse uses the universal legal-effect bound, not only attainment. -/
theorem every_effect_error_lower_bound (E : Matrix A A ℂ)
    (hE : SixBirdsQGGR.P579.LegalEffect E) (u v : A → ℂ)
    (hu : normalized u) (hv : normalized v) : scalarComparison u v ≤ effectError E u v := by
  have h := (SixBirdsQGGR.P579.pure_binary_optimality u v hu hv).2.2 E hE
  rw [error_eq_one_sub_success E u v hu hv]
  change (1 - Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 ≤
    1 - SixBirdsQGGR.P579.success E u v
  change SixBirdsQGGR.P579.success E u v ≤
    (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 at h
  linarith

/-- The missing eligibility equation holds at every real tolerance. -/
theorem povmEligible_iff_comparison (u v : A → ℂ)
    (hu : normalized u) (hv : normalized v) (δ : ℝ) :
    povmEligible u v δ ↔ scalarComparison u v ≤ δ := by
  constructor
  · rintro ⟨E,hE,he⟩
    exact (every_effect_error_lower_bound E hE u v hu hv).trans he
  · intro hδ
    have h := optimal_effect_error u v hu hv
    exact ⟨SixBirdsQGGR.P579.optimalEffect u v,h.1,h.2.le.trans hδ⟩

/-- Balanced attainment is DERIVED for this effect; it is not inferred from an
arbitrary average-error guarantee and implies no independence of outcomes. -/
theorem optimal_per_target_errors (u v : A → ℂ) (hu : normalized u) (hv : normalized v) :
    (Matrix.trace ((1 - SixBirdsQGGR.P579.optimalEffect u v) * SixBirdsQGGR.P579.pure u)).re =
        scalarComparison u v ∧
      (Matrix.trace (SixBirdsQGGR.P579.optimalEffect u v * SixBirdsQGGR.P579.pure v)).re =
        scalarComparison u v := by
  have h := SixBirdsQGGR.P579.optimalEffect_per_target_errors u v hu hv
  simp only [minimumError_eq_comparison] at h
  constructor
  · calc
      _ = 1 - SixBirdsQGGR.P579.correctLeft (SixBirdsQGGR.P579.optimalEffect u v) u := by
        simp only [SixBirdsQGGR.P579.correctLeft, Matrix.sub_mul, Matrix.one_mul,
          Matrix.trace_sub, SixBirdsQGGR.P579.trace_pure u hu, Complex.sub_re, Complex.one_re]
      _ = _ := h.1
  · calc
      _ = 1 - SixBirdsQGGR.P579.correctRight (SixBirdsQGGR.P579.optimalEffect u v) v := by
        simp only [SixBirdsQGGR.P579.correctRight, Matrix.sub_mul, Matrix.one_mul,
          Matrix.trace_sub, SixBirdsQGGR.P579.trace_pure v hv, Complex.sub_re, Complex.one_re]
        ring
      _ = _ := h.2

universe v
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

theorem selected_povm_iff_overlap (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2) (S : Finset (Fin n)) (δ : ℝ) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ ↔
      overlapEligible a x y δ S :=
  povmEligible_iff_comparison _ _ (fragmentKet_normalized a ha x y S false)
    (fragmentKet_normalized a ha x y S true) δ

theorem selected_povm_iff_size (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2) (S : Finset (Fin n))
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ ↔
      blockThreshold r δ ≤ S.card :=
  (selected_povm_iff_overlap a ha x y S δ).trans
    (eligible_iff_size a x y S hr hr0 hr1 hδ0 hδhalf)

theorem canonical_blocks_povm_eligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (i : Fin (scalarRedundancy n r δ)) :
    povmEligible (fragmentKet a x y (blockGroup n r δ i) false)
      (fragmentKet a x y (blockGroup n r δ i) true) δ :=
  (selected_povm_iff_overlap a ha x y _ δ).mpr
    (canonical_ket_blocks_eligible a x y hr hr0 hr1 hδ0 hδhalf i)

theorem measured_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (m : ℕ) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, povmEligible (fragmentKet a x y (B i) false) (fragmentKet a x y (B i) true) δ) ↔
      m ≤ scalarRedundancy n r δ := by
  constructor
  · rintro ⟨B,hd,he⟩
    exact (actual_overlap_feasible_iff a x y hr hr0 hr1 hδ0 hδhalf m).mp
      ⟨B,hd,fun i => (selected_povm_iff_overlap a ha x y _ δ).mp (he i)⟩
  · intro hm
    obtain ⟨B,hd,he⟩ := (actual_overlap_feasible_iff a x y hr hr0 hr1 hδ0 hδhalf m).mpr hm
    exact ⟨B,hd,fun i => (selected_povm_iff_overlap a ha x y _ δ).mpr (he i)⟩

/-- Defined from actual legal-POVM feasible families, not from n/k. Only the
strict-interior theorem below identifies this bounded search with a global maximum. -/
def measuredRedundancy (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ B : Fin m → Finset (Fin n),
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, povmEligible (fragmentKet a x y (B i) false) (fragmentKet a x y (B i) true) δ) n

theorem measuredRedundancy_eq_div (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    measuredRedundancy a x y δ = n / blockThreshold r δ := by
  classical
  unfold measuredRedundancy
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.div_le_self _ _, ?_, ?_⟩
  · intro _
    exact (measured_feasible_iff a ha x y hr hr0 hr1 hδ0 hδhalf _).mpr le_rfl
  · intro m hlt _hm hfeasible
    exact (not_le_of_gt hlt)
      ((measured_feasible_iff a ha x y hr hr0 hr1 hδ0 hδhalf m).mp hfeasible)

theorem used_count_eq_measuredRedundancy (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    usedBlockCount n r δ = measuredRedundancy a x y δ :=
  (usedBlockCount_eq_div n hr0 hr1 hδ0 hδhalf).trans
    (measuredRedundancy_eq_div a ha x y hr hr0 hr1 hδ0 hδhalf).symm

/-- The bounded definition is a GLOBAL attained maximal feasible count in the
original strict-interior regime; taking m=R gives actual attainment. -/
theorem measured_global_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (m : ℕ) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, povmEligible (fragmentKet a x y (B i) false) (fragmentKet a x y (B i) true) δ) ↔
      m ≤ measuredRedundancy a x y δ := by
  rw [measuredRedundancy_eq_div a ha x y hr hr0 hr1 hδ0 hδhalf]
  exact measured_feasible_iff a ha x y hr hr0 hr1 hδ0 hδhalf m

/-- Same measured R_delta, actual declared subset groups, original pointer task.
It does not identify those support groups with an external ancestry/fault model. -/
theorem measured_pointer_thresholds (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2) (hxy : x ≠ y)
    {r δ : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (b : ℕ) :
    targetDistance (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) (pathLabel x y) =
        (measuredRedundancy a x y δ : ℕ∞) ∧
      (ErasureDecodable (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ)
        (pathLabel x y) (cardinalScope (Finset (Fin n)) b) ↔
          b + 1 ≤ measuredRedundancy a x y δ) ∧
      ((∃ dec : ((g : Finset (Fin n)) →
          Transcript (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) g) → Fin 2 × Fin 2,
        ∀ (world : Bool) report,
          Corruption b (codeword (publicTests (scalarRedundancy n r δ)) (blockGroup n r δ) world)
            report → dec report = pathLabel x y world) ↔
        2 * b + 1 ≤ measuredRedundancy a x y δ) := by
  simp only [← used_count_eq_measuredRedundancy a ha x y hr hr0 hr1 hδ0 hδhalf]
  exact ⟨pointer_targetDistance n r δ x y hxy, pointer_erasure_threshold n r δ x y hxy b,
    pointer_corruption_threshold n r δ x y hxy b⟩

/-- Empty selected basis is one-dimensional; no informative record below half error. -/
theorem empty_povm_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2) (δ : ℝ) :
    povmEligible (fragmentKet a x y ∅ false) (fragmentKet a x y ∅ true) δ ↔ 1 / 2 ≤ δ := by
  rw [selected_povm_iff_overlap a ha x y ∅ δ]
  unfold overlapEligible fragmentKet
  rw [empty_scalar_comparison]

/-- Endpoint r=0 is treated directly, never by the interior logarithmic formula. -/
theorem orthogonal_nonempty_povm (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 0) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) 0 := by
  apply (povmEligible_iff_comparison _ _ (fragmentKet_normalized a ha x y S false)
    (fragmentKet_normalized a ha x y S true) 0).mpr
  rw [fragment_comparison a x y S 0 hr]
  have hp : 0 < 2 * S.card := Nat.mul_pos (by decide) (Finset.card_pos.mpr hS)
  norm_num [blockError, scalarError, zero_pow (ne_of_gt hp)]

/-- Endpoint r=1 has half error for every subset, with no log denominator used. -/
theorem unit_overlap_povm_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    (S : Finset (Fin n)) (δ : ℝ) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 1) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ ↔ 1 / 2 ≤ δ := by
  rw [selected_povm_iff_overlap a ha x y S δ]
  unfold overlapEligible
  rw [fragment_comparison a x y S 1 hr]
  norm_num [blockError, scalarError]

end SixBirdsQGGR.Records.FragmentPOVMEligibility

#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.error_eq_one_sub_success
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.optimal_effect_error
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.every_effect_error_lower_bound
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.povmEligible_iff_comparison
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.optimal_per_target_errors
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.selected_povm_iff_size
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.measuredRedundancy_eq_div
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.used_count_eq_measuredRedundancy
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_global_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_pointer_thresholds
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.empty_povm_iff
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.orthogonal_nonempty_povm
#print axioms SixBirdsQGGR.Records.FragmentPOVMEligibility.unit_overlap_povm_iff

/-! P1019 SOURCE ONLY: endpoint maxima for the same actual POVM feasible
families. No logarithmic formula is evaluated at r=0 or r=1. -/
noncomputable section
namespace SixBirdsQGGR.Records.FragmentEndpointMaxima
open SixBirdsQGGR.P751PureTensorBlocks
open SixBirdsQGGR.P734LogarithmicBlocks
open SixBirdsQGGR.P731DisjointBlocks
open SixBirdsQGGR.Records.XIVFragmentApplication
open SixBirdsQGGR.Records.FragmentPOVMEligibility

universe v
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- A name for precisely the predicate searched by measuredRedundancy. -/
def measuredFeasible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin n),
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, povmEligible (fragmentKet a x y (B i) false) (fragmentKet a x y (B i) true) δ

theorem selected_povm_iff_blockError (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    (S : Finset (Fin n)) (r δ : ℝ) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ ↔
      blockError r S.card ≤ δ := by
  rw [selected_povm_iff_overlap a ha x y S δ]
  unfold overlapEligible
  rw [fragment_comparison a x y S r hr]

/-- The zero-count witness exists even for n=0 and every real tolerance. -/
theorem measuredFeasible_zero (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) : measuredFeasible a x y δ 0 := by
  refine ⟨(fun i => Fin.elim0 i), ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

theorem orthogonal_povm_iff_nonempty (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    (S : Finset (Fin n)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 0) :
    povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ ↔ S.Nonempty :=
  (selected_povm_iff_blockError a ha x y S 0 δ hr).trans
    ((zero_overlap_eligible_iff hδ0 hδhalf S.card).trans Finset.card_pos)

/-- Every m≤n is attained by the k=1 canonical family; all eligible blocks
are nonempty, so disjoint union counting bounds every natural m globally. -/
theorem orthogonal_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 0) (m : ℕ) :
    measuredFeasible a x y δ m ↔ m ≤ n := by
  constructor
  · rintro ⟨B,hd,he⟩
    have hs : ∀ i, 1 ≤ (B i).card := fun i => Finset.card_pos.mpr
      ((orthogonal_povm_iff_nonempty a ha x y (B i) hδ0 hδhalf hr).mp (he i))
    simpa only [Nat.mul_one] using count_mul_le B hd hs
  · intro hm
    have hfit : m * 1 ≤ n := by simpa only [Nat.mul_one] using hm
    refine ⟨canonicalBlocks hfit, canonicalBlocks_disjoint hfit, fun i => ?_⟩
    apply (orthogonal_povm_iff_nonempty a ha x y _ hδ0 hδhalf hr).mpr
    apply Finset.card_pos.mp
    rw [canonicalBlocks_card]
    exact Nat.zero_lt_one

theorem orthogonal_measuredRedundancy (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 0) :
    measuredRedundancy a x y δ = n := by
  classical
  unfold measuredRedundancy
  apply Nat.findGreatest_eq
  exact (orthogonal_feasible_iff a ha x y hδ0 hδhalf hr n).mpr le_rfl

/-- An actual exclusion proof pays both nonexistence and the empty-family
attainment; the hypothesis is supplied by endpoint analysis below. -/
theorem feasible_iff_zero_of_no_eligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ)
    (hne : ∀ S, ¬ povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ)
    (m : ℕ) : measuredFeasible a x y δ m ↔ m = 0 := by
  constructor
  · rintro ⟨B,_hd,he⟩
    by_contra hm
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    exact hne (B i) (he i)
  · rintro rfl
    exact measuredFeasible_zero a x y δ

theorem measuredRedundancy_zero_of_no_eligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ)
    (hne : ∀ S, ¬ povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ) :
    measuredRedundancy a x y δ = 0 := by
  classical
  unfold measuredRedundancy
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · intro h
    exact (h rfl).elim
  · intro m hm _hbound hfeasible
    exact (Nat.ne_of_gt hm)
      ((feasible_iff_zero_of_no_eligible a x y δ hne m).mp hfeasible)

theorem unit_overlap_no_povm (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδhalf : δ < 1 / 2) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 1)
    (S : Finset (Fin n)) :
    ¬ povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ := by
  intro he
  exact not_le_of_gt hδhalf ((unit_overlap_povm_iff a ha x y S δ hr).mp he)

theorem unit_overlap_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδhalf : δ < 1 / 2) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 1)
    (m : ℕ) : measuredFeasible a x y δ m ↔ m = 0 :=
  feasible_iff_zero_of_no_eligible a x y δ (unit_overlap_no_povm a ha x y hδhalf hr) m

theorem unit_overlap_measuredRedundancy (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδhalf : δ < 1 / 2) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 1) :
    measuredRedundancy a x y δ = 0 :=
  measuredRedundancy_zero_of_no_eligible a x y δ (unit_overlap_no_povm a ha x y hδhalf hr)

theorem interior_zero_no_povm (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (S : Finset (Fin n)) :
    ¬ povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) 0 := by
  intro he
  exact interior_no_zero_error_block hr0 hr1 S.card
    ((selected_povm_iff_blockError a ha x y S r 0 hr).mp he)

theorem interior_zero_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    measuredFeasible a x y 0 m ↔ m = 0 :=
  feasible_iff_zero_of_no_eligible a x y 0 (interior_zero_no_povm a ha x y hr hr0 hr1) m

theorem interior_zero_measuredRedundancy (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) : measuredRedundancy a x y 0 = 0 :=
  measuredRedundancy_zero_of_no_eligible a x y 0 (interior_zero_no_povm a ha x y hr hr0 hr1)

end SixBirdsQGGR.Records.FragmentEndpointMaxima

#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.selected_povm_iff_blockError
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.measuredFeasible_zero
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_povm_iff_nonempty
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_measuredRedundancy
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.feasible_iff_zero_of_no_eligible
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.measuredRedundancy_zero_of_no_eligible
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_no_povm
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_measuredRedundancy
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_no_povm
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_measuredRedundancy

namespace SixBirdsQGGR.Records.FragmentEndpointMaxima
open SixBirdsQGGR.P751PureTensorBlocks
open SixBirdsQGGR.Records.FragmentPOVMEligibility
universe v
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Taking m=measuredRedundancy proves attainment; all larger counts fail. -/
theorem orthogonal_global_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 0) (m : ℕ) :
    measuredFeasible a x y δ m ↔ m ≤ measuredRedundancy a x y δ := by
  rw [orthogonal_measuredRedundancy a ha x y hδ0 hδhalf hr]
  exact orthogonal_feasible_iff a ha x y hδ0 hδhalf hr m

theorem unit_overlap_global_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδhalf : δ < 1 / 2) (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = 1)
    (m : ℕ) : measuredFeasible a x y δ m ↔ m ≤ measuredRedundancy a x y δ := by
  rw [unit_overlap_measuredRedundancy a ha x y hδhalf hr, Nat.le_zero]
  exact unit_overlap_feasible_iff a ha x y hδhalf hr m

theorem interior_zero_global_feasible_iff (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {r : ℝ} (hr : ∀ i, ‖pairing (a i x) (a i y)‖ = r)
    (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    measuredFeasible a x y 0 m ↔ m ≤ measuredRedundancy a x y 0 := by
  rw [interior_zero_measuredRedundancy a ha x y hr hr0 hr1, Nat.le_zero]
  exact interior_zero_feasible_iff a ha x y hr hr0 hr1 m

end SixBirdsQGGR.Records.FragmentEndpointMaxima
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_global_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_global_feasible_iff
#print axioms SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_global_feasible_iff

/-! P1021 SOURCE ONLY. A finite IDEAL reference-register model attached to an
actually maximal legal-POVM eligible family. Identity raw readings are ideal
model data, never an assertion about realizations of noisy Born measurements.
Owners are the actual selected fragment subsets, obtained from instrument kinds.
No decoder, distance, injectivity or fault equivalence is a record assumption. -/
noncomputable section
namespace SixBirdsQGGR.Records.XIVConcreteFragmentFault
open PublicObjectivity PublicObjectivity.General
open SixBirdsQGGR.P751PureTensorBlocks
open SixBirdsQGGR.P731DisjointBlocks
open SixBirdsQGGR.Records.XIVFragmentApplication
open SixBirdsQGGR.Records.FragmentPOVMEligibility
open SixBirdsQGGR.Records.FragmentEndpointMaxima

universe v
variable {n : ℕ} {F : Fin n → Type v} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Attainment follows from the zero-family witness, even when the maximum is 0.
No interchangeability or interior logarithmic formula is needed here. -/
theorem measured_attained (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) :
    measuredFeasible a x y δ (measuredRedundancy a x y δ) := by
  classical
  unfold measuredRedundancy
  exact Nat.findGreatest_spec (Nat.zero_le n) (measuredFeasible_zero a x y δ)

/-- Below half error every eligible block is nonempty, independent of overlap. -/
theorem eligible_nonempty (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ : δ < 1 / 2) (S : Finset (Fin n))
    (he : povmEligible (fragmentKet a x y S false) (fragmentKet a x y S true) δ) :
    S.Nonempty := by
  by_contra hn
  have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  rw [hz] at he
  exact not_le_of_gt hδ ((empty_povm_iff a ha x y δ).mp he)

/-- The bounded definition is globally maximal for the actual measured task.
All natural family counts are bounded by n by nonempty disjoint union counting. -/
theorem measured_global_bound (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ : δ < 1 / 2) {m : ℕ} (hm : measuredFeasible a x y δ m) :
    m ≤ measuredRedundancy a x y δ := by
  classical
  rcases hm with ⟨B, hd, he⟩
  have hmn : m ≤ n := by
    have hs : ∀ i, 1 ≤ (B i).card := fun i =>
      Finset.card_pos.mpr (eligible_nonempty a ha x y hδ (B i) (he i))
    simpa only [Nat.mul_one] using count_mul_le B hd hs
  unfold measuredRedundancy
  exact Nat.le_findGreatest hmn ⟨B, hd, he⟩

/-- A chosen attaining family; selection supplies actual subsets and actual
legal two-effect POVM eligibility, rather than an assumed M=R field. -/
def selectedBlocks (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) :
    Fin (measuredRedundancy a x y δ) → Finset (Fin n) :=
  Classical.choose (measured_attained a x y δ)

theorem selectedBlocks_disjoint (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) :
    Pairwise (fun i j => Disjoint (selectedBlocks a x y δ i) (selectedBlocks a x y δ j)) :=
  (Classical.choose_spec (measured_attained a x y δ)).1

theorem selectedBlocks_eligible (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (x y : Fin 2 × Fin 2) (δ : ℝ) (i : Fin (measuredRedundancy a x y δ)) :
    povmEligible (fragmentKet a x y (selectedBlocks a x y δ i) false)
      (fragmentKet a x y (selectedBlocks a x y δ i) true) δ :=
  (Classical.choose_spec (measured_attained a x y δ)).2 i

theorem selectedBlocks_nonempty (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ : δ < 1 / 2) (i : Fin (measuredRedundancy a x y δ)) :
    (selectedBlocks a x y δ i).Nonempty :=
  eligible_nonempty a ha x y hδ _ (selectedBlocks_eligible a x y δ i)

theorem selectedBlocks_injective (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ : δ < 1 / 2) : Function.Injective (selectedBlocks a x y δ) := by
  intro i j heq
  by_contra hij
  have hd := selectedBlocks_disjoint a x y δ hij
  change Disjoint (selectedBlocks a x y δ i) (selectedBlocks a x y δ j) at hd
  rw [heq] at hd
  exact (selectedBlocks_nonempty a ha x y hδ j).ne_empty
    ((Finset.disjoint_self_iff_empty _).mp hd)

section Registers
variable {M : ℕ}

/-- The instrument token IS its actual fragment footprint; each occurrence
has one Unit intervention, one Bool raw reference reading, one public field. -/
def registerTests (B : Fin M → Finset (Fin n)) :
    LawfulTests Bool (Finset (Fin n)) (fun _ => Unit) (Fin M) where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions := fun _ => inferInstance
  kind t := ⟨B t, ()⟩
  Report _ := Bool
  Value _ := Bool
  raw _ world := world
  measurand _ world := world
  decode _ report := report
  calibrated _ _ := rfl
  record := { count := M, fieldType := fun _ => Bool }
  field t := t
  fieldIdentification _ := rfl
  bridge _ report := report
  export_agrees _ _ := rfl

def registerPublic (B : Fin M → Finset (Fin n)) : PublicTestSet (registerTests B) :=
  ⟨Finset.univ⟩

/-- The authoritative owner assignment for this constructed apparatus is
obtained from the actual instrument kind, not supplied independently. -/
def owner (B : Fin M → Finset (Fin n)) (t : Fin M) : Finset (Fin n) :=
  ((registerTests B).kind t).1

theorem owner_footprint (B : Fin M → Finset (Fin n)) (t : Fin M) : owner B t = B t := rfl

def RegisterRecord (M : ℕ) := Fin M → Bool

def RegisterTranscript (B : Fin M → Finset (Fin n)) :=
  (g : Finset (Fin n)) → Transcript (registerPublic B) (owner B) g

/-- Public records assembled into the actual native dependent group transcript. -/
def assemble (B : Fin M → Finset (Fin n)) (s : RegisterRecord M) : RegisterTranscript B :=
  fun _ t => s t.val

def disassemble (B : Fin M → Finset (Fin n)) (r : RegisterTranscript B) : RegisterRecord M :=
  fun t => r (owner B t) ⟨t, Finset.mem_univ _, rfl⟩

theorem disassemble_assemble (B : Fin M → Finset (Fin n)) (s : RegisterRecord M) :
    disassemble B (assemble B s) = s := rfl

theorem assemble_disassemble (B : Fin M → Finset (Fin n)) (r : RegisterTranscript B) :
    assemble B (disassemble B r) = r := by
  funext g t
  rcases t with ⟨t, ht, htg⟩
  subst g
  rfl

theorem codeword_assembled (B : Fin M → Finset (Fin n)) (world : Bool) :
    codeword (registerPublic B) (owner B) world = assemble B (fun _ => world) := rfl

/-- Whole-owner overwrite on the PUBLIC RECORD: every field of a failed owner
can be replaced, and every field of every other owner is retained. -/
def overwriteFields (B : Fin M → Finset (Fin n)) (failed : Finset (Finset (Fin n)))
    (replacement original : RegisterRecord M) : RegisterRecord M :=
  fun t => if owner B t ∈ failed then replacement t else original t

/-- The matching whole-owner operation on native group transcripts. -/
def overwrite (B : Fin M → Finset (Fin n)) (failed : Finset (Finset (Fin n)))
    (replacement original : RegisterTranscript B) : RegisterTranscript B :=
  fun g => if g ∈ failed then replacement g else original g

theorem overwrite_field_frame (B : Fin M → Finset (Fin n))
    (failed : Finset (Finset (Fin n))) (replacement original : RegisterRecord M)
    (t : Fin M) (ht : owner B t ∉ failed) :
    overwriteFields B failed replacement original t = original t := by
  simp [overwriteFields, ht]

theorem overwrite_group_frame (B : Fin M → Finset (Fin n))
    (failed : Finset (Finset (Fin n))) (replacement original : RegisterTranscript B)
    (g : Finset (Fin n)) (hg : g ∉ failed) :
    overwrite B failed replacement original g = original g := by
  simp [overwrite, hg]

/-- Exact operation-level ownership bridge, including groups with empty fibers. -/
theorem assemble_overwrite (B : Fin M → Finset (Fin n))
    (failed : Finset (Finset (Fin n))) (replacement original : RegisterRecord M) :
    assemble B (overwriteFields B failed replacement original) =
      overwrite B failed (assemble B replacement) (assemble B original) := by
  funext g t
  have ht := t.property.2
  change (if owner B t.val ∈ failed then replacement t.val else original t.val) =
    (if g ∈ failed then (assemble B replacement) g else (assemble B original) g) t
  rw [ht]
  by_cases hg : g ∈ failed <;> simp [hg, assemble]

/-- Both chosen distinct owners can be varied arbitrarily in one program,
while all other owners retain every public field. -/
theorem independent_owner_variation (B : Fin M → Finset (Fin n))
    (hinj : Function.Injective B) (i j : Fin M) (hij : i ≠ j)
    (u v : Bool) (s : RegisterRecord M) :
    ∃ s' : RegisterRecord M, s' i = u ∧ s' j = v ∧
      (∀ t, t ≠ i → t ≠ j → s' t = s t) ∧
      s' = overwriteFields B {owner B i, owner B j}
        (fun t => if t = i then u else v) s := by
  classical
  refine ⟨overwriteFields B {owner B i, owner B j}
    (fun t => if t = i then u else v) s, ?_, ?_, ?_, rfl⟩
  · simp [overwriteFields]
  · simp [overwriteFields, Ne.symm hij]
  · intro t hti htj
    apply overwrite_field_frame
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => hti (hinj he), fun he => htj (hinj he)⟩

/-- Programs contain only concrete failed-owner sets, budget proofs and arbitrary
replacement data; they contain no desired decoding or fault-correctness fields. -/
structure OverwriteProgram (B : Fin M → Finset (Fin n)) (b : ℕ) where
  failed : Finset (Finset (Fin n))
  budget : failed.card ≤ b
  replacement : RegisterTranscript B

def OverwriteProgram.eval {B : Fin M → Finset (Fin n)} {b : ℕ}
    (P : OverwriteProgram B b) (original : RegisterTranscript B) : RegisterTranscript B :=
  overwrite B P.failed P.replacement original

/-- SOUNDNESS AND COVERAGE: native arbitrary unknown corruption is exactly the
reports generated by the primitive programs. The failed set is existential. -/
theorem corruption_iff_program (B : Fin M → Finset (Fin n)) (b : ℕ)
    (original report : RegisterTranscript B) :
    Corruption b original report ↔
      ∃ P : OverwriteProgram B b, P.eval original = report := by
  constructor
  · rintro ⟨failed, hb, hf⟩
    refine ⟨⟨failed, hb, report⟩, ?_⟩
    funext g
    by_cases hg : g ∈ failed
    · simp [OverwriteProgram.eval, overwrite, hg]
    · simpa [OverwriteProgram.eval, overwrite, hg] using (hf g hg).symm
  · rintro ⟨P, rfl⟩
    exact ⟨P.failed, P.budget, fun g hg => overwrite_group_frame B _ _ _ g hg⟩

/-- Every program on a native transcript is realized by the public-record
primitive, with arbitrary replacement fields reconstructed from its report. -/
theorem program_public_realization (B : Fin M → Finset (Fin n)) (b : ℕ)
    (P : OverwriteProgram B b) (s : RegisterRecord M) :
    P.eval (assemble B s) =
      assemble B (overwriteFields B P.failed (disassemble B P.replacement) s) := by
  simpa only [assemble_disassemble, OverwriteProgram.eval] using
    (assemble_overwrite B P.failed (disassemble B P.replacement) s).symm

/-- Native failure scope and concrete erasure program use the identical budget. -/
structure EraseProgram (B : Fin M → Finset (Fin n)) (b : ℕ) where
  failed : Finset (Finset (Fin n))
  budget : failed.card ≤ b

def EraseProgram.native {B : Fin M → Finset (Fin n)} {b : ℕ}
    (P : EraseProgram B b) : Erasure (cardinalScope (Finset (Fin n)) b) :=
  ⟨P.failed, P.budget⟩

def EraseProgram.eval {B : Fin M → Finset (Fin n)} {b : ℕ}
    (P : EraseProgram B b) (original : RegisterTranscript B)
    (g : Finset (Fin n)) : Option (Transcript (registerPublic B) (owner B) g) :=
  if g ∈ P.failed then none else some (original g)

def eraseFields (B : Fin M → Finset (Fin n)) (failed : Finset (Finset (Fin n)))
    (s : RegisterRecord M) : Fin M → Option Bool :=
  fun t => if owner B t ∈ failed then none else some (s t)

theorem erasure_marker_iff (B : Fin M → Finset (Fin n)) (b : ℕ)
    (P : EraseProgram B b) (s : RegisterTranscript B) (g : Finset (Fin n)) :
    P.eval s g = none ↔ g ∈ P.failed := by
  by_cases hg : g ∈ P.failed <;> simp [EraseProgram.eval, hg]

theorem erasure_frame (B : Fin M → Finset (Fin n)) (b : ℕ)
    (P : EraseProgram B b) (s : RegisterTranscript B) (g : Finset (Fin n))
    (hg : g ∉ P.failed) : P.eval s g = some (s g) := by
  simp [EraseProgram.eval, hg]

/-- The marker at a public field is exactly its owner's marker in the native
transcript, with Option.map reading that field from a surviving transcript. -/
theorem erasure_public_field (B : Fin M → Finset (Fin n)) (b : ℕ)
    (P : EraseProgram B b) (s : RegisterRecord M) (t : Fin M) :
    eraseFields B P.failed s t =
      (P.eval (assemble B s) (owner B t)).map
        (fun z => z ⟨t, Finset.mem_univ _, rfl⟩) := by
  by_cases ht : owner B t ∈ P.failed <;>
    simp [eraseFields, EraseProgram.eval, ht, assemble]

theorem erasure_native_eq (B : Fin M → Finset (Fin n)) (b : ℕ)
    (P : EraseProgram B b) (s : RegisterTranscript B) :
    P.eval s = P.native.report s := rfl

/-- SOUNDNESS AND COVERAGE for known erasure locations and their reports. -/
theorem erasure_iff_program (B : Fin M → Finset (Fin n)) (b : ℕ)
    (s : RegisterTranscript B) (failed : Finset (Finset (Fin n)))
    (report : (g : Finset (Fin n)) →
      Option (Transcript (registerPublic B) (owner B) g)) :
    (∃ E : Erasure (cardinalScope (Finset (Fin n)) b),
      E.failed = failed ∧ E.report s = report) ↔
    (∃ P : EraseProgram B b, P.failed = failed ∧ P.eval s = report) := by
  constructor
  · rintro ⟨E, hf, hr⟩
    exact ⟨⟨E.failed, E.allowed⟩, hf, hr⟩
  · rintro ⟨P, hf, hr⟩
    exact ⟨P.native, hf, hr⟩

/-- The decoder gets only the report, never the unknown failed-owner set. -/
def ProgramCorruptionDecodable (B : Fin M → Finset (Fin n))
    (p : Bool → Fin 2 × Fin 2) (b : ℕ) : Prop :=
  ∃ dec : RegisterTranscript B → Fin 2 × Fin 2,
    ∀ (world : Bool) (P : OverwriteProgram B b),
      dec (P.eval (codeword (registerPublic B) (owner B) world)) = p world

theorem program_corruption_decoder_iff_native (B : Fin M → Finset (Fin n))
    (p : Bool → Fin 2 × Fin 2) (b : ℕ) :
    ProgramCorruptionDecodable B p b ↔
      (∃ dec : RegisterTranscript B → Fin 2 × Fin 2,
        ∀ (world : Bool) report,
          Corruption b (codeword (registerPublic B) (owner B) world) report →
            dec report = p world) := by
  constructor
  · rintro ⟨dec, hd⟩
    refine ⟨dec, fun world report hr => ?_⟩
    obtain ⟨P, he⟩ := (corruption_iff_program B b _ report).mp hr
    rw [← he]
    exact hd world P
  · rintro ⟨dec, hd⟩
    refine ⟨dec, fun world P => hd world _ ?_⟩
    exact (corruption_iff_program B b _ _).mpr ⟨P, rfl⟩

/-- Known erasure receives its locations and Option-valued transcripts. -/
def ProgramErasureDecodable (B : Fin M → Finset (Fin n))
    (p : Bool → Fin 2 × Fin 2) (b : ℕ) : Prop :=
  ∃ dec : (P : EraseProgram B b) →
      ((g : Finset (Fin n)) → Option (Transcript (registerPublic B) (owner B) g)) →
        Fin 2 × Fin 2,
    ∀ (P : EraseProgram B b) (world : Bool),
      dec P (P.eval (codeword (registerPublic B) (owner B) world)) = p world

theorem program_erasure_decoder_iff_native (B : Fin M → Finset (Fin n))
    (p : Bool → Fin 2 × Fin 2) (b : ℕ) :
    ProgramErasureDecodable B p b ↔
      ErasureDecodable (registerPublic B) (owner B) p
        (cardinalScope (Finset (Fin n)) b) := by
  constructor
  · rintro ⟨dec, hd⟩
    refine ⟨fun E r => dec ⟨E.failed, E.allowed⟩ r, fun E world => ?_⟩
    exact hd ⟨E.failed, E.allowed⟩ world
  · rintro ⟨dec, hd⟩
    exact ⟨fun P r => dec P.native r, fun P world => hd P.native world⟩

/-- Distance counts the actual owned register fibers. -/
theorem groupDistance_owned (B : Fin M → Finset (Fin n))
    (hinj : Function.Injective B) (u w : Bool) (huw : u ≠ w) :
    groupDistance (registerPublic B) (owner B) u w = M := by
  classical
  rw [T1_2_groupDistance_eq_GSep_card]
  have hs : TSep (registerPublic B) u w = (Finset.univ : Finset (Fin M)) := by
    simp [TSep, registerPublic, registerTests, huw]
  rw [GSep, hs]
  simpa only [owner, registerTests, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_of_injective (Finset.univ : Finset (Fin M)) hinj

theorem pointer_distance_owned (B : Fin M → Finset (Fin n))
    (hinj : Function.Injective B) (x y : Fin 2 × Fin 2) (hxy : x ≠ y) :
    targetDistance (registerPublic B) (owner B) (pathLabel x y) = (M : ℕ∞) := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨false, true, hxy, ?_⟩
    exact congrArg (fun k : ℕ => (k : ℕ∞))
      (groupDistance_owned B hinj false true (by decide)).symm
  · apply (T1_2_le_targetDistance_iff _ _ (pathLabel x y) _).mpr
    intro u w huw
    have hne : u ≠ w := fun he => huw (congrArg (pathLabel x y) he)
    rw [groupDistance_owned B hinj u w hne]

theorem owned_program_thresholds (B : Fin M → Finset (Fin n))
    (hinj : Function.Injective B) (x y : Fin 2 × Fin 2) (hxy : x ≠ y) (b : ℕ) :
    (ProgramErasureDecodable B (pathLabel x y) b ↔ b + 1 ≤ M) ∧
      (ProgramCorruptionDecodable B (pathLabel x y) b ↔ 2 * b + 1 ≤ M) := by
  constructor
  · rw [program_erasure_decoder_iff_native]
    have h := T2_2_erasure_decoder_iff_distance (registerPublic B) (owner B) (pathLabel x y) b
    rw [pointer_distance_owned B hinj x y hxy] at h
    exact_mod_cast h
  · rw [program_corruption_decoder_iff_native]
    have h := T2_1_corruption_decoder_iff (registerPublic B) (owner B) (pathLabel x y) b
    rw [pointer_distance_owned B hinj x y hxy] at h
    exact_mod_cast h

/-- SAME tests, fields and supports, different common-source fault semantics. -/
theorem common_source_control (B : Fin M → Finset (Fin n))
    (hM : 0 < M) (x y : Fin 2 × Fin 2) (hxy : x ≠ y) :
    targetDistance (registerPublic B) (fun _ : Fin M => ()) (pathLabel x y) = 1 := by
  have hg : ∀ u w : Bool, u ≠ w →
      groupDistance (registerPublic B) (fun _ : Fin M => ()) u w = 1 := by
    intro u w huw
    rw [T1_2_groupDistance_eq_GSep_card]
    have hs : TSep (registerPublic B) u w = (Finset.univ : Finset (Fin M)) := by
      simp [TSep, registerPublic, registerTests, huw]
    rw [GSep, hs]
    have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    simp [Finset.image_const hn ()]
  apply le_antisymm
  · apply sInf_le
    refine ⟨false, true, hxy, ?_⟩
    simpa only [Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ℕ∞)) (hg false true (by decide)).symm
  · apply (T1_2_le_targetDistance_iff _ _ (pathLabel x y) _).mpr
    intro u w huw
    simpa only [hg u w (fun he => huw (congrArg (pathLabel x y) he))] using
      (le_refl (1 : ℕ∞))

/-- Under the shared-root alternative, one allowed native root fault really
can replace every public field simultaneously, regardless of disjoint support. -/
theorem common_source_one_fault (B : Fin M → Finset (Fin n))
    (world : Bool) (replacement : RegisterRecord M) :
    Corruption 1 (codeword (registerPublic B) (fun _ : Fin M => ()) world)
      (fun (_ : Unit) t => replacement t.val) := by
  refine ⟨{()}, by simp, ?_⟩
  intro g hg
  exact False.elim (hg (by simp))

end Registers

theorem selected_owner_count (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2)
    {δ : ℝ} (hδ : δ < 1 / 2) :
    (Finset.univ.image (owner (selectedBlocks a x y δ))).card =
      measuredRedundancy a x y δ := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_of_injective
      (Finset.univ : Finset (Fin (measuredRedundancy a x y δ)))
      (show Function.Injective (owner (selectedBlocks a x y δ)) from
        selectedBlocks_injective a ha x y hδ)

/-- Original T9.XIV application for the declared ideal finite source model.
M is DEFINITIONALLY the measured global maximum on the actual selected states.
All overlap endpoints and n=0 are included; only normalization and delta<1/2
are needed. Neither independence of Born outcomes nor hardware ancestry is asserted. -/
theorem measured_concrete_ideal_return
    (a : ∀ i, (Fin 2 × Fin 2) → F i → ℂ)
    (ha : ∀ i z, normalized (a i z)) (x y : Fin 2 × Fin 2) (hxy : x ≠ y)
    {δ : ℝ} (hδ : δ < 1 / 2) (b : ℕ) :
    (∀ m, measuredFeasible a x y δ m → m ≤ measuredRedundancy a x y δ) ∧
      (∀ i : Fin (measuredRedundancy a x y δ),
        (selectedBlocks a x y δ i).Nonempty ∧
        (∀ world, normalized (fragmentKet a x y (selectedBlocks a x y δ i) world)) ∧
        povmEligible (fragmentKet a x y (selectedBlocks a x y δ i) false)
          (fragmentKet a x y (selectedBlocks a x y δ i) true) δ) ∧
      Pairwise (fun i j => Disjoint (selectedBlocks a x y δ i) (selectedBlocks a x y δ j)) ∧
      Function.Injective (owner (selectedBlocks a x y δ)) ∧
      targetDistance (registerPublic (selectedBlocks a x y δ))
        (owner (selectedBlocks a x y δ)) (pathLabel x y) =
          (measuredRedundancy a x y δ : ℕ∞) ∧
      (ProgramErasureDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
        b + 1 ≤ measuredRedundancy a x y δ) ∧
      (ProgramCorruptionDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
        2 * b + 1 ≤ measuredRedundancy a x y δ) := by
  have hi := selectedBlocks_injective a ha x y hδ
  have ht := owned_program_thresholds (selectedBlocks a x y δ) hi x y hxy b
  refine ⟨fun _ hm => measured_global_bound a ha x y hδ hm, ?_,
    selectedBlocks_disjoint a x y δ, hi,
    pointer_distance_owned (selectedBlocks a x y δ) hi x y hxy, ht.1, ht.2⟩
  intro i
  exact ⟨selectedBlocks_nonempty a ha x y hδ i,
    fun world => fragmentKet_normalized a ha x y _ world,
    selectedBlocks_eligible a x y δ i⟩

end SixBirdsQGGR.Records.XIVConcreteFragmentFault

#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_attained
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_global_bound
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks_injective
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.assemble_disassemble
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.assemble_overwrite
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.independent_owner_variation
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.corruption_iff_program
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_public_realization
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_iff_program
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_corruption_decoder_iff_native
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_erasure_decoder_iff_native
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.pointer_distance_owned
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.owned_program_thresholds
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.common_source_control
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.common_source_one_fault
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.selected_owner_count
#print axioms SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_concrete_ideal_return

-- Instrumentation only. The preceding entire 1207-line science is literal.
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Records.XIVAdapter do
    throwError "P1027 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Records.XIVFragmentApplication.pathLabel, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.pathLabel_injective, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.fragmentKet, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.overlapEligible, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.fragmentKet_normalized, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.fragment_pairing, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.fragment_comparison, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.eligible_iff_scalar, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.eligible_iff_size, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_overlap_count_le, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.canonical_ket_blocks_eligible, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_overlap_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.blockGroup, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.usedBlockCount, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.blockGroup_disjoint, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.blockGroup_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.blockGroup_injective, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.usedBlockCount_eq_maximum, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.usedBlockCount_eq_div, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.block_codeword_reading, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_groupDistance, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_erasure_threshold, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.actual_corruption_threshold, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.pointer_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.pointer_erasure_threshold, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.pointer_corruption_threshold, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.overlap_maximum_grouped_ideal_return, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.empty_overlap_ineligible, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVFragmentApplication.common_root_control, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.effectError, "DEFINITION"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.povmEligible, "DEFINITION"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.error_eq_one_sub_success, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.minimumError_eq_comparison, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.optimal_effect_error, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.every_effect_error_lower_bound, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.povmEligible_iff_comparison, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.optimal_per_target_errors, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.selected_povm_iff_overlap, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.selected_povm_iff_size, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.canonical_blocks_povm_eligible, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.measuredRedundancy, "DEFINITION"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.measuredRedundancy_eq_div, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.used_count_eq_measuredRedundancy, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_global_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.measured_pointer_thresholds, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.empty_povm_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.orthogonal_nonempty_povm, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentPOVMEligibility.unit_overlap_povm_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.measuredFeasible, "DEFINITION"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.selected_povm_iff_blockError, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.measuredFeasible_zero, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_povm_iff_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_measuredRedundancy, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.feasible_iff_zero_of_no_eligible, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.measuredRedundancy_zero_of_no_eligible, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_no_povm, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_measuredRedundancy, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_no_povm, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_measuredRedundancy, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.orthogonal_global_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.unit_overlap_global_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.FragmentEndpointMaxima.interior_zero_global_feasible_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_attained, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.eligible_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_global_bound, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks_disjoint, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks_eligible, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selectedBlocks_injective, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.registerTests, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.registerPublic, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.owner, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.owner_footprint, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.RegisterRecord, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.RegisterTranscript, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.assemble, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.disassemble, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.disassemble_assemble, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.assemble_disassemble, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.codeword_assembled, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.overwriteFields, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.overwrite, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.overwrite_field_frame, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.overwrite_group_frame, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.assemble_overwrite, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.independent_owner_variation, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.OverwriteProgram, "INDUCTIVE"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.OverwriteProgram.eval, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.corruption_iff_program, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_public_realization, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.EraseProgram, "INDUCTIVE"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.EraseProgram.native, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.EraseProgram.eval, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.eraseFields, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_marker_iff, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_frame, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_public_field, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_native_eq, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.erasure_iff_program, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.ProgramCorruptionDecodable, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_corruption_decoder_iff_native, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.ProgramErasureDecodable, "DEFINITION"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.program_erasure_decoder_iff_native, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.groupDistance_owned, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.pointer_distance_owned, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.owned_program_thresholds, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.common_source_control, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.common_source_one_fault, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.selected_owner_count, "THEOREM"),
    (`SixBirdsQGGR.Records.XIVConcreteFragmentFault.measured_concrete_ideal_return, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1027 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1027 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1027 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.Records." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1027 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1027 unsafe/partial export {n}"
      let fullType ← Lean.Elab.Command.liftTermElabM do
        let f ← Lean.Meta.ppExpr info.type
        pure f.pretty
      roots := roots.push n
      logInfo m!"P1027_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("module_idx_none",toJson true),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1027 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1027 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1027 unexpected axiom {n}"
  logInfo m!"P1027_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1027_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1027_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
