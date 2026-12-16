import Lean.Util.CollectAxioms
import NativeXIVSourcePort

/-!
SOURCE ONLY.  These are the actual PublicObjectivity logical modules, not
substitute records or axioms.  Root must supply the exact complete native
source/object dependency closure and check imports/types/axioms before this
consumer can be accepted.  No live sibling import or object alias is supplied.

The admitted worlds and target are Bool and identity.  M distinct occurrence
identities read that same bit with identity raw decoding and lawful public
export.  Failure groups are declared separately from occurrence identities.
All distances below are derived from the actual grouped transcript code.
This is deterministic ideal coding, not a probability or ancestry theorem.
-/

open PublicObjectivity PublicObjectivity.General

noncomputable section

namespace SixBirdsQGGR.P674XIVIdeal

/-- M actual lawful binary test occurrences with one Unit intervention per
instrument and one public Bool field per occurrence.  This also exists at M=0. -/
def lawfulTests (M : ℕ) : LawfulTests Bool (Fin M) (fun _ => Unit) (Fin M) where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions := fun _ => inferInstance
  kind t := ⟨t, ()⟩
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

def publicTests (M : ℕ) : PublicTestSet (lawfulTests M) := ⟨Finset.univ⟩

def distinctGroup (M : ℕ) : Fin M → Fin M := id
def commonRootGroup (M : ℕ) : Fin M → Unit := fun _ => ()

theorem publicTests_card (M : ℕ) : (publicTests M).tests.card = M := by
  simp [publicTests]

theorem calibrated_bit (M : ℕ) (t : Fin M) (world : Bool) :
    (lawfulTests M).decode t ((lawfulTests M).raw t world) = world := rfl

theorem exported_bit (M : ℕ) (t : Fin M) (world : Bool) :
    Eq.mp ((lawfulTests M).fieldIdentification t)
      ((lawfulTests M).bridge t ((lawfulTests M).raw t world)) = world := rfl

/-- The actual dependent group transcript consists of the ideal target bit
at every admitted test occurrence belonging to that group. -/
theorem codeword_reading (M : ℕ) {G : Type*} [DecidableEq G]
    (group : Fin M → G) (world : Bool) (g : G)
    (t : {t : Fin M // t ∈ (publicTests M).tests ∧ group t = g}) :
    codeword (publicTests M) group world g t = world := rfl

/-- Read the actual one-occurrence transcript of each distinct group. -/
def distinctTranscriptReadout (M : ℕ)
    (report : (g : Fin M) → Transcript (publicTests M) (distinctGroup M) g) :
    Fin M → Bool :=
  fun g => report g ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩

theorem distinct_codeword_is_repetition (M : ℕ) (world : Bool) :
    distinctTranscriptReadout M (codeword (publicTests M) (distinctGroup M) world) =
      fun _ => world := rfl

/-- Every unequal admitted pair is separated by all M actual occurrences. -/
theorem testSeparators_unequal (M : ℕ) (a b : Bool) (hab : a ≠ b) :
    TSep (publicTests M) a b = (Finset.univ : Finset (Fin M)) := by
  classical
  simp [TSep, publicTests, lawfulTests, hab]

/-- Distinct group separators are the actual image of the occurrence set;
the map need not be injective or surjective. -/
theorem groupSeparators_unequal (M : ℕ) {G : Type*} [DecidableEq G]
    (group : Fin M → G) (a b : Bool) (hab : a ≠ b) :
    GSep (publicTests M) group a b = Finset.univ.image group := by
  rw [GSep, testSeparators_unequal M a b hab]

/-- Apply the actual XIV group-distance/separator bridge. -/
theorem groupDistance_eq_usedGroups (M : ℕ) {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin M → G) (a b : Bool) (hab : a ≠ b) :
    groupDistance (publicTests M) group a b = (Finset.univ.image group).card := by
  rw [T1_2_groupDistance_eq_GSep_card, groupSeparators_unequal M group a b hab]

/-- The Boolean target is genuinely nonconstant, even with no tests.  The
explicit false/true witness makes its distance the finite used-group count,
not the top distance reserved for constant targets. -/
theorem targetDistance_eq_usedGroups (M : ℕ) {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin M → G) :
    targetDistance (publicTests M) group (id : Bool → Bool) =
      ((Finset.univ.image group).card : ℕ∞) := by
  apply le_antisymm
  · change sInf {d : ℕ∞ | ∃ a b : Bool, (id : Bool → Bool) a ≠ id b ∧
        d = groupDistance (publicTests M) group a b} ≤ _
    apply sInf_le
    refine ⟨false, true, by decide, ?_⟩
    rw [groupDistance_eq_usedGroups M group false true (by decide)]
  · apply (T1_2_le_targetDistance_iff (publicTests M) group (id : Bool → Bool) _).mpr
    intro a b hab
    simpa only [groupDistance_eq_usedGroups M group a b hab] using
      (le_refl ((Finset.univ.image group).card : ℕ∞))

/-- The exact unknown-corruption decoder predicate on the actual dependent
group transcripts.  The failed group locations are not decoder inputs. -/
def corruptionDecodable (M : ℕ) {G : Type*} [DecidableEq G]
    (group : Fin M → G) (b : ℕ) : Prop :=
  ∃ dec : ((g : G) → Transcript (publicTests M) group g) → Bool,
    ∀ (world : Bool) (report : (g : G) → Transcript (publicTests M) group g),
      Corruption b (codeword (publicTests M) group world) report → dec report = world

/-- Robust identifiability after every declared known erasure of <=b groups. -/
theorem robust_erasure_iff_usedGroups (M : ℕ) {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin M → G) (b : ℕ) :
    RobustIdentifiable (publicTests M) group (id : Bool → Bool) (cardinalScope G b) ↔
      b + 1 ≤ (Finset.univ.image group).card := by
  have h := T1_2_robust_iff_targetDistance (publicTests M) group (id : Bool → Bool) b
  rw [targetDistance_eq_usedGroups M group] at h
  exact_mod_cast h

/-- A decoder receiving the known erased set and Option-valued transcripts
exists exactly at the actual XIV b+1 threshold. -/
theorem known_erasure_decoder_iff_usedGroups (M : ℕ) {G : Type*}
    [Fintype G] [DecidableEq G] (group : Fin M → G) (b : ℕ) :
    ErasureDecodable (publicTests M) group (id : Bool → Bool) (cardinalScope G b) ↔
      b + 1 ≤ (Finset.univ.image group).card := by
  have h := T2_2_erasure_decoder_iff_distance (publicTests M) group (id : Bool → Bool) b
  rw [targetDistance_eq_usedGroups M group] at h
  exact_mod_cast h

/-- A single decoder of arbitrary unknown group-corruption reports exists
exactly at the actual XIV 2b+1 threshold. -/
theorem unknown_corruption_decoder_iff_usedGroups (M : ℕ) {G : Type*}
    [Fintype G] [DecidableEq G] (group : Fin M → G) (b : ℕ) :
    corruptionDecodable M group b ↔ 2 * b + 1 ≤ (Finset.univ.image group).card := by
  have h := T2_1_corruption_decoder_iff (publicTests M) group (id : Bool → Bool) b
  rw [targetDistance_eq_usedGroups M group] at h
  exact_mod_cast h

/-- Identity group assignment: the actual unequal-world distance is M. -/
theorem distinct_groupDistance (M : ℕ) (a b : Bool) (hab : a ≠ b) :
    groupDistance (publicTests M) (distinctGroup M) a b = M := by
  simpa [distinctGroup] using groupDistance_eq_usedGroups M (distinctGroup M) a b hab

theorem distinct_targetDistance (M : ℕ) :
    targetDistance (publicTests M) (distinctGroup M) (id : Bool → Bool) = (M : ℕ∞) := by
  simpa [distinctGroup] using targetDistance_eq_usedGroups M (distinctGroup M)

theorem distinct_robust_erasure_iff (M b : ℕ) :
    RobustIdentifiable (publicTests M) (distinctGroup M) (id : Bool → Bool)
        (cardinalScope (Fin M) b) ↔ b + 1 ≤ M := by
  simpa [distinctGroup] using robust_erasure_iff_usedGroups M (distinctGroup M) b

theorem distinct_known_erasure_decoder_iff (M b : ℕ) :
    ErasureDecodable (publicTests M) (distinctGroup M) (id : Bool → Bool)
        (cardinalScope (Fin M) b) ↔ b + 1 ≤ M := by
  simpa [distinctGroup] using known_erasure_decoder_iff_usedGroups M (distinctGroup M) b

theorem distinct_unknown_corruption_decoder_iff (M b : ℕ) :
    corruptionDecodable M (distinctGroup M) b ↔ 2 * b + 1 ≤ M := by
  simpa [distinctGroup] using unknown_corruption_decoder_iff_usedGroups M (distinctGroup M) b

/-- Relabeling the M occurrences into any finite group carrier preserves M
distinct failure coordinates only with an actual injective assignment proof. -/
theorem injective_usedGroups_card (M : ℕ) {G : Type*} [DecidableEq G]
    (group : Fin M → G) (hinj : Function.Injective group) :
    (Finset.univ.image group).card = M := by
  simpa using Finset.card_image_of_injective (Finset.univ : Finset (Fin M)) hinj

theorem injective_groupDistance (M : ℕ) {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin M → G) (hinj : Function.Injective group)
    (a b : Bool) (hab : a ≠ b) : groupDistance (publicTests M) group a b = M := by
  rw [groupDistance_eq_usedGroups M group a b hab, injective_usedGroups_card M group hinj]

theorem injective_targetDistance (M : ℕ) {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin M → G) (hinj : Function.Injective group) :
    targetDistance (publicTests M) group (id : Bool → Bool) = (M : ℕ∞) := by
  rw [targetDistance_eq_usedGroups M group, injective_usedGroups_card M group hinj]

theorem injective_known_erasure_decoder_iff (M : ℕ) {G : Type*}
    [Fintype G] [DecidableEq G] (group : Fin M → G) (hinj : Function.Injective group)
    (b : ℕ) :
    ErasureDecodable (publicTests M) group (id : Bool → Bool) (cardinalScope G b) ↔
      b + 1 ≤ M := by
  rw [known_erasure_decoder_iff_usedGroups M group b, injective_usedGroups_card M group hinj]

theorem injective_unknown_corruption_decoder_iff (M : ℕ) {G : Type*}
    [Fintype G] [DecidableEq G] (group : Fin M → G) (hinj : Function.Injective group)
    (b : ℕ) : corruptionDecodable M group b ↔ 2 * b + 1 ≤ M := by
  rw [unknown_corruption_decoder_iff_usedGroups M group b, injective_usedGroups_card M group hinj]

/-- A nonempty collection of occurrences all sharing one root uses one group. -/
theorem commonRoot_usedGroups (M : ℕ) (hM : 0 < M) :
    Finset.univ.image (commonRootGroup M) = ({()} : Finset Unit) := by
  have hnonempty : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  simpa [commonRootGroup] using (Finset.image_const hnonempty ())

theorem commonRoot_groupDistance (M : ℕ) (hM : 0 < M)
    (a b : Bool) (hab : a ≠ b) :
    groupDistance (publicTests M) (commonRootGroup M) a b = 1 := by
  simpa only [commonRoot_usedGroups M hM, Finset.card_singleton] using
    groupDistance_eq_usedGroups M (commonRootGroup M) a b hab

theorem commonRoot_targetDistance (M : ℕ) (hM : 0 < M) :
    targetDistance (publicTests M) (commonRootGroup M) (id : Bool → Bool) = 1 := by
  simpa [commonRoot_usedGroups M hM] using targetDistance_eq_usedGroups M (commonRootGroup M)

/-- Repeating within one group tolerates no positive known-erasure budget. -/
theorem commonRoot_known_erasure_decoder_iff (M : ℕ) (hM : 0 < M) (b : ℕ) :
    ErasureDecodable (publicTests M) (commonRootGroup M) (id : Bool → Bool)
        (cardinalScope Unit b) ↔ b = 0 := by
  have h := known_erasure_decoder_iff_usedGroups M (commonRootGroup M) b
  rw [commonRoot_usedGroups M hM, Finset.card_singleton] at h
  exact h.trans (by omega)

/-- Corrupting the single group may replace its entire Bool^M transcript. -/
theorem commonRoot_unknown_corruption_decoder_iff (M : ℕ) (hM : 0 < M) (b : ℕ) :
    corruptionDecodable M (commonRootGroup M) b ↔ b = 0 := by
  have h := unknown_corruption_decoder_iff_usedGroups M (commonRootGroup M) b
  rw [commonRoot_usedGroups M hM, Finset.card_singleton] at h
  exact h.trans (by omega)

theorem commonRoot_cannot_correct_one_group (M : ℕ) (hM : 0 < M) :
    ¬ corruptionDecodable M (commonRootGroup M) 1 := by
  intro hdec
  have hzero := (commonRoot_unknown_corruption_decoder_iff M hM 1).mp hdec
  omega

/-- Empty tests do not identify the nonconstant Bool target. -/
theorem zero_repetition_no_erasure_decoder (b : ℕ) :
    ¬ ErasureDecodable (publicTests 0) (distinctGroup 0) (id : Bool → Bool)
      (cardinalScope (Fin 0) b) := by
  rw [distinct_known_erasure_decoder_iff]
  omega

theorem zero_repetition_no_corruption_decoder (b : ℕ) :
    ¬ corruptionDecodable 0 (distinctGroup 0) b := by
  rw [distinct_unknown_corruption_decoder_iff]
  omega

/-- A supplied application-size equality may rename M; no redundancy,
eligible-block, physical source or calibration bridge is inferred from it. -/
theorem thresholds_at_supplied_redundancy (M Rδ b : ℕ) (hsize : M = Rδ) :
    (ErasureDecodable (publicTests M) (distinctGroup M) (id : Bool → Bool)
        (cardinalScope (Fin M) b) ↔ b + 1 ≤ Rδ) ∧
      (corruptionDecodable M (distinctGroup M) b ↔ 2 * b + 1 ≤ Rδ) := by
  subst Rδ
  exact ⟨distinct_known_erasure_decoder_iff M b, distinct_unknown_corruption_decoder_iff M b⟩

end SixBirdsQGGR.P674XIVIdeal

#print axioms SixBirdsQGGR.P674XIVIdeal.lawfulTests
#print axioms SixBirdsQGGR.P674XIVIdeal.targetDistance_eq_usedGroups
#print axioms SixBirdsQGGR.P674XIVIdeal.distinct_targetDistance
#print axioms SixBirdsQGGR.P674XIVIdeal.distinct_known_erasure_decoder_iff
#print axioms SixBirdsQGGR.P674XIVIdeal.distinct_unknown_corruption_decoder_iff
#print axioms SixBirdsQGGR.P674XIVIdeal.injective_targetDistance
#print axioms SixBirdsQGGR.P674XIVIdeal.commonRoot_cannot_correct_one_group
#print axioms SixBirdsQGGR.P674XIVIdeal.thresholds_at_supplied_redundancy

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `XIVIdealRepetition do throwError "P732 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P674XIVIdeal.lawfulTests, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.publicTests, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.distinctGroup, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRootGroup, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.publicTests_card, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.calibrated_bit, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.exported_bit, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.codeword_reading, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinctTranscriptReadout, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_codeword_is_repetition, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.testSeparators_unequal, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.groupSeparators_unequal, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.groupDistance_eq_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.targetDistance_eq_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.corruptionDecodable, "DEFINITION"),
    (`SixBirdsQGGR.P674XIVIdeal.robust_erasure_iff_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.known_erasure_decoder_iff_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.unknown_corruption_decoder_iff_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_groupDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_robust_erasure_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_known_erasure_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.distinct_unknown_corruption_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.injective_usedGroups_card, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.injective_groupDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.injective_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.injective_known_erasure_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.injective_unknown_corruption_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_usedGroups, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_groupDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_targetDistance, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_known_erasure_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_unknown_corruption_decoder_iff, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.commonRoot_cannot_correct_one_group, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.zero_repetition_no_erasure_decoder, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.zero_repetition_no_corruption_decoder, "THEOREM"),
    (`SixBirdsQGGR.P674XIVIdeal.thresholds_at_supplied_redundancy, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P732 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P732 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P732 unsafe/partial {n}"
    logInfo m!"P732_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P732 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P732 unexpected axiom {n}"
  logInfo m!"P732_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P732_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

