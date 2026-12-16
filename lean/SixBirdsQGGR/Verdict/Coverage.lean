import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Report
import SixBirdsQGGR.Join.Status

/-! P6126 SOURCE ONLY, uncompiled/unaccepted.
Original V2.V.COVERAGE: the ORIGINAL finite1215-row table and bidirectional
existential membership laws, separately typed semantic coverage, nonemptiness,
overlap and exclusion statements, and ACTUAL lawful nonstrict package controls.
No physical row-status assignment is manufactured from finite enumeration.
The accepted Report law and original package/parent constructions are reused.
No unaccepted ConcreteSemantics source is imported or assumed proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical

namespace SixBirdsQGGR.Verdict.Coverage

section OriginalFiniteTable
variable {Model : Type} (S : Semantics Row Model)

/-- Actual ORIGINAL row enumeration paired with its ordered semantic report.
This total reporting graph is not a list of constructed physical models. -/
def table : List (Row × Report) := allRows.map (fun r => (r,S.report r))

theorem table_length : (table S).length = 1215 := by
  rw [table,List.length_map,allRows_length]

theorem mem_table_iff (r : Row) (rho : Report) :
    (r,rho) ∈ table S ↔ rho = S.report r := by
  constructor
  · intro h
    obtain ⟨q,_,hpair⟩ := List.mem_map.mp h
    have hq : q = r := congrArg Prod.fst hpair
    subst q
    exact (congrArg Prod.snd hpair).symm
  · intro h
    subst rho
    exact List.mem_map.mpr ⟨r,mem_allRows r,rfl⟩

/-- Every original row occurs with exactly its unique ordered primary report.
Neither model inhabitation nor model-label coverage follows from this theorem. -/
theorem original_table_coverage (r : Row) :
    (r,S.report r) ∈ table S ∧ S.Primary r (S.report r) ∧
      ∀ rho, (r,rho) ∈ table S → rho = S.report r :=
  ⟨(mem_table_iff S r _).mpr rfl,S.report_primary r,
    fun rho h => (mem_table_iff S r rho).mp h⟩

theorem original_table_exclusive (r : Row) (rho tau : Report)
    (hr : (r,rho) ∈ table S) (ht : (r,tau) ∈ table S) : rho = tau :=
  ((mem_table_iff S r rho).mp hr).trans ((mem_table_iff S r tau).mp ht).symm
end OriginalFiniteTable

section DistinctSemanticFacts
variable {R Model : Type} (S : Semantics R Model)

/-- Literal original B_r. Admitted universe, H_r and observations are separate
parts of Compatible; naming this set derives no physical applicability. -/
def compatibleModels (r : R) : Set Model := {m | S.Compatible r m}
def supportedLabels (r : R) : Set Label := {ell | S.Supported r ell}

/-- Both directions of existential membership on the SAME compatible model. -/
theorem membership_iff_witness (r : R) (ell : Label) :
    ell ∈ supportedLabels S r ↔
      ∃ m ∈ compatibleModels S r, S.certificate r ell m :=
  S.supported_iff r ell

theorem membership_sound (r : R) (ell : Label)
    (h : ell ∈ supportedLabels S r) :
    ∃ m ∈ compatibleModels S r, S.certificate r ell m :=
  (membership_iff_witness S r ell).mp h

theorem membership_complete (r : R) (ell : Label) (m : Model)
    (hm : m ∈ compatibleModels S r) (hc : S.certificate r ell m) :
    ell ∈ supportedLabels S r := S.compatible_certified_supports hm hc

/-- Nonemptiness is a model witness, not a selected table row or label count. -/
theorem model_nonempty_iff (r : R) :
    (compatibleModels S r).Nonempty ↔ S.RowNonempty r := Iff.rfl

theorem model_empty_iff (r : R) :
    compatibleModels S r = ∅ ↔ ¬ S.RowNonempty r := by
  constructor
  · intro he ⟨m,hm⟩
    have hmem : m ∈ compatibleModels S r := hm
    rw [he] at hmem
    exact hmem
  · intro hn
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact hn ⟨m,hm⟩

/-- Semantic coverage quantifies over every compatible MODEL. It is not
finite row enumeration, label-set nonemptiness or an expected row equality. -/
theorem semantic_coverage_iff (r : R) :
    S.Covered r ↔ ∀ m ∈ compatibleModels S r, ∃ ell, S.certificate r ell m := Iff.rfl

/-- A supplied actual residual model proves noncoverage. No residual model
or failure is constructed from excluded middle on physical semantics. -/
theorem residual_model_rejects_coverage (r : R) (m : Model)
    (hm : m ∈ compatibleModels S r) (hnone : ∀ ell, ¬ S.certificate r ell m) :
    ¬ S.Covered r := by
  intro hc
  obtain ⟨ell,hell⟩ := hc m hm
  exact hnone ell hell

theorem nonempty_covered_has_supported_label (r : R)
    (hne : (compatibleModels S r).Nonempty) (hcov : S.Covered r) :
    (supportedLabels S r).Nonempty := S.supported_of_nonempty_covered hne hcov

theorem empty_has_no_supported_label (r : R)
    (he : compatibleModels S r = ∅) : supportedLabels S r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ell hell
  obtain ⟨m,hm,_⟩ := membership_sound S r ell hell
  rw [he] at hm
  exact hm

/-- This is an exclusion law under an explicit proof, not a physical
decidability claim. A row owner still owes the quantified model exclusions. -/
theorem exclusion_iff (r : R) (ell : Label) :
    ell ∉ supportedLabels S r ↔
      ∀ m ∈ compatibleModels S r, ¬ S.certificate r ell m := by
  constructor
  · intro h m hm hc
    exact h (membership_complete S r ell m hm hc)
  · intro h hell
    obtain ⟨m,hm,hc⟩ := membership_sound S r ell hell
    exact h m hm hc

/-- An expected support equality requires every positive witness AND every
outside-label exclusion. This still supplies no coverage of compatible models. -/
theorem support_eq_iff_witnesses_and_exclusions (r : R) (expected : Set Label) :
    supportedLabels S r = expected ↔
      (∀ ell ∈ expected, ∃ m ∈ compatibleModels S r, S.certificate r ell m) ∧
      (∀ ell, ell ∉ expected →
        ∀ m ∈ compatibleModels S r, ¬ S.certificate r ell m) := by
  classical
  constructor
  · intro he
    constructor
    · intro ell hell
      apply membership_sound S r ell
      rw [he]
      exact hell
    · intro ell hell
      apply (exclusion_iff S r ell).mp
      rw [he]
      exact hell
  · rintro ⟨hw,hex⟩
    apply Set.ext
    intro ell
    constructor
    · intro hell
      by_contra hn
      obtain ⟨m,hm,hc⟩ := membership_sound S r ell hell
      exact hex ell hn m hm hc
    · intro hell
      obtain ⟨m,hm,hc⟩ := hw ell hell
      exact membership_complete S r ell m hm hc

/-- Support overlap allows different compatible models. It does not prove a
single model carries two labels; same-model overlap is typed separately below. -/
theorem support_overlap_iff (r : R) (ell k : Label) :
    ell ∈ supportedLabels S r ∧ k ∈ supportedLabels S r ↔
      ∃ m n, m ∈ compatibleModels S r ∧ n ∈ compatibleModels S r ∧
        S.certificate r ell m ∧ S.certificate r k n := by
  constructor
  · rintro ⟨hell,hk⟩
    obtain ⟨m,hm,hcm⟩ := membership_sound S r ell hell
    obtain ⟨n,hn,hcn⟩ := membership_sound S r k hk
    exact ⟨m,n,hm,hn,hcm,hcn⟩
  · rintro ⟨m,n,hm,hn,hcm,hcn⟩
    exact ⟨membership_complete S r ell m hm hcm,membership_complete S r k n hn hcn⟩

def SameModelOverlap (r : R) (ell k : Label) : Prop :=
  ∃ m ∈ compatibleModels S r, S.certificate r ell m ∧ S.certificate r k m

theorem same_model_overlap_supports (r : R) (ell k : Label)
    (h : SameModelOverlap S r ell k) :
    ell ∈ supportedLabels S r ∧ k ∈ supportedLabels S r := by
  obtain ⟨m,hm,hcm,hck⟩ := h
  exact ⟨membership_complete S r ell m hm hcm,membership_complete S r k m hm hck⟩

theorem exclusive_predicates_force_distinct_models (r : R) (ell k : Label)
    (hex : ∀ m, ¬ (S.certificate r ell m ∧ S.certificate r k m))
    (hell : ell ∈ supportedLabels S r) (hk : k ∈ supportedLabels S r) :
    ∃ m n, m ≠ n ∧ m ∈ compatibleModels S r ∧ n ∈ compatibleModels S r ∧
      S.certificate r ell m ∧ S.certificate r k n :=
  S.exclusive_labels_need_two_models hex hell hk

theorem empty_reports_inconsistent_and_no_conclusive (r : R)
    (he : compatibleModels S r = ∅) :
    S.report r = .undetermined .inconsistentRow ∧
      ∀ ell, ¬ S.Primary r (.conclusive ell) := by
  have hn := (model_empty_iff S r).mp he
  refine ⟨S.empty_reports_inconsistent hn,?_⟩
  intro ell hc
  exact hn hc.1
end DistinctSemanticFacts

namespace LawfulNonstrictControl
open Packages Substrate

/-! Actual accepted framework family, not a physical gravity model universe.
Every model is an original canonical Track-A package on the whole real
Simplex32, with its original quantum matrix and labelled metric-measure
parents, actual reset operations and fixed identity comparison. The four
certificate ENVELOPES below are necessary conditions of the original labels.
Refuting an envelope refutes every full label predicate implying it, without
assuming its recognition/dynamics/physical-adequacy bridges. The instantiated
semantic control uses these transparent structural tests, not constant-False
labels. It is not ConcreteSemantics nor a physical assignment to1215 rows.
-/
abbrev Model := Fin 2122
abbrev Data := L8TrackAProvenancePayment.Data

/-- Quantify over EVERY full strict-package candidate of the accepted native
type, with the SAME original package and frozen identity comparison. -/
def JoinEnvelope (a : Model) : Prop :=
  ∃ d : Data, d.package = CanonicalPackages.package a ∧
    d.namedRefinement = InputFamily.join a ∧ d.Certificate

def certificate (ell : Label) (a : Model) : Prop :=
  match ell with
  | .join => JoinEnvelope a
  | .shadowQ => FactorsOnImage (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a)
  | .shadowG => FactorsOnImage (InputFamily.qG InputCode.retainedK a) (InputFamily.qQ a)
  | .foreclosure => L8TrackAObstructions.family.NoLawfulRefinement
      (fun i => (CanonicalPackages.package i).PackageJoin)

/-- Actual raw parent-interface no-change condition on BOTH declared reset
operations and every formed original preparation. Proved crossing refutes it. -/
def NullDescription (a : Model) : Prop :=
  ∀ c : Bool, ∀ p ∈ (CanonicalPackages.package a).formedR,
    L8ContactConstruction.TrackA.readAfter a c p =
      L8ContactConstruction.TrackA.readBefore a c p

def semantics : Semantics Unit Model where
  admitted _ a := L8TrackAObstructions.family.Within a
  hypotheses _ a := (CanonicalPackages.package a).PackageJoin
  obsCompatible _ _ := True
  certificate _ := certificate
  requiresInteracting _ := True
  nullDescription _ := NullDescription
  missingRelevant _ := False
  uncheckedGuard _ := False

/-- Exact frozen control semantics: these four raw structural meanings are
PROVED for this semantics by definition. They are not claimed as the full
physical ConcreteSemantics predicates, and require no transfer premise. -/
theorem framework_label_meanings (a : Model) :
    (semantics.certificate () .join a ↔
      ∃ d : Data, d.package = CanonicalPackages.package a ∧
        d.namedRefinement = InputFamily.join a ∧ d.Certificate) ∧
    (semantics.certificate () .shadowQ a ↔
      FactorsOnImage (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a)) ∧
    (semantics.certificate () .shadowG a ↔
      FactorsOnImage (InputFamily.qG InputCode.retainedK a) (InputFamily.qQ a)) ∧
    (semantics.certificate () .foreclosure a ↔
      L8TrackAObstructions.family.NoLawfulRefinement
        (fun i => (CanonicalPackages.package i).PackageJoin)) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem actual_compatible (a : Model) : semantics.Compatible () a :=
  ⟨L8TrackAObstructions.every_selector_within a,CanonicalPackages.package_join a,trivial⟩

theorem actual_join_envelope_false (a : Model) : ¬ JoinEnvelope a := by
  rintro ⟨d,_hp,hq,hc⟩
  have hn : ¬ FactorsOnImage d.namedRefinement d.observable := hc.2.1.2.2.1
  rw [hq] at hn
  exact hn (L8TrackAObstructions.every_readout_factors_identity a d.observable)

theorem actual_no_label_envelope (a : Model) (ell : Label) : ¬ certificate ell a := by
  cases ell with
  | join => exact actual_join_envelope_false a
  | shadowQ => exact (CanonicalPackages.original_siblings a).1
  | shadowG => exact (CanonicalPackages.original_siblings a).2
  | foreclosure => exact L8TrackAObstructions.identity_family_lawful

theorem actual_not_null (a : Model) : ¬ NullDescription a := by
  intro h
  exact L8ContactConstruction.TrackA.every_channel_null_false a false (h false)

/-- Positive scientific content accompanies the failed labels: actual lawful
package, original sibling parents, genuine reset contact and noStrict WITHOUT
noLawful. The negative tests are mathematical consequences of this framework. -/
theorem actual_lawful_nonstrict_content (a : Model) :
    (CanonicalPackages.package a).PackageJoin ∧
    SiblingReadouts (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) ∧
    L8ContactConstruction.TrackA.Contact a ∧
    ¬ JoinEnvelope a ∧
    ¬ L8TrackAObstructions.family.NoLawfulRefinement
      (fun i => (CanonicalPackages.package i).PackageJoin) :=
  ⟨CanonicalPackages.package_join a,CanonicalPackages.original_siblings a,
    L8ContactConstruction.TrackA.contact a,actual_join_envelope_false a,
    L8TrackAObstructions.identity_family_lawful⟩

theorem actual_model_nonempty : semantics.RowNonempty () := ⟨0,actual_compatible 0⟩

theorem actual_semantic_noncoverage : ¬ semantics.Covered () := by
  intro h
  obtain ⟨ell,hell⟩ := h 0 (actual_compatible 0)
  exact actual_no_label_envelope 0 ell hell

theorem actual_no_null_compatible : ¬ semantics.NullCompatible () := by
  rintro ⟨_,a,_,hn⟩
  exact actual_not_null a hn

theorem actual_no_supported_label (ell : Label) : ¬ semantics.Supported () ell := by
  rintro ⟨a,_,hc⟩
  exact actual_no_label_envelope a ell hc

theorem actual_unclassified_report :
    semantics.report () = .undetermined .unclassifiedModel :=
  (semantics.report_eq_iff () _).mpr
    ⟨actual_model_nonempty,actual_no_null_compatible,actual_semantic_noncoverage⟩

theorem actual_unclassified_blocks_all_conclusions (ell : Label) :
    ¬ semantics.Primary () (.conclusive ell) :=
  semantics.uncovered_blocks_conclusive (actual_compatible 0)
    (actual_no_label_envelope 0) ell

/-- The same genuine lawful family, now faced with the exact incompatible
observation that all of its implemented parent-interface resets cause no
change. Only observational compatibility changes; labels/family/laws do not. -/
def inconsistentObservation : Semantics Unit Model :=
  { semantics with obsCompatible := fun a _ => NullDescription a }

theorem inconsistent_observation_empty : ¬ inconsistentObservation.RowNonempty () := by
  rintro ⟨a,_,_,hobs⟩
  exact actual_not_null a hobs

theorem empty_control_not_physical_foreclosure :
    inconsistentObservation.report () = .undetermined .inconsistentRow ∧
    ¬ L8TrackAObstructions.family.NoLawfulRefinement
      (fun i => (CanonicalPackages.package i).PackageJoin) :=
  ⟨inconsistentObservation.empty_reports_inconsistent inconsistent_observation_empty,
    L8TrackAObstructions.identity_family_lawful⟩

/-- Return to any FULL original semantic predicates on this model family:
if their required label conditions imply these actual necessary envelopes,
the concrete model is unclassified. No full semantics is assumed constructed. -/
theorem full_predicates_have_unclassified_model
    (P : Label → Model → Prop) (hnecessary : ∀ ell a, P ell a → certificate ell a)
    (a : Model) : ∀ ell, ¬ P ell a := by
  intro ell hp
  exact actual_no_label_envelope a ell (hnecessary ell a hp)
end LawfulNonstrictControl

/-- Original finite-table/support delivery, keeping semantic model coverage,
row emptiness and overlaps/exclusions as distinct fully quantified statements.
Actual framework controls accompany the generic laws; physical model/row
semantics and concrete target-row records are not asserted by this conjunction.
Each proof-valued def must be audited as DEFINITION with inferred type in Prop. -/
def original_coverage_delivery :=
  And.intro (@mem_allRows)
  (And.intro (@allRows_length)
  (And.intro (@table_length)
  (And.intro (@original_table_coverage)
  (And.intro (@original_table_exclusive)
  (And.intro (@membership_iff_witness)
  (And.intro (@membership_sound)
  (And.intro (@membership_complete)
  (And.intro (@model_empty_iff)
  (And.intro (@model_nonempty_iff)
  (And.intro (@semantic_coverage_iff)
  (And.intro (@residual_model_rejects_coverage)
  (And.intro (@support_eq_iff_witnesses_and_exclusions)
  (And.intro (@support_overlap_iff)
  (And.intro (@same_model_overlap_supports)
  (And.intro (@exclusive_predicates_force_distinct_models)
  (And.intro (@empty_reports_inconsistent_and_no_conclusive)
  (And.intro (@LawfulNonstrictControl.framework_label_meanings)
  (And.intro (@LawfulNonstrictControl.actual_lawful_nonstrict_content)
  (And.intro (@Packages.L8TrackAObstructions.selected_noStrict_and_lawful)
  (And.intro (@LawfulNonstrictControl.actual_unclassified_report)
  (And.intro (@LawfulNonstrictControl.empty_control_not_physical_foreclosure)
  ((@LawfulNonstrictControl.full_predicates_have_unclassified_model)))))))))))))))))))))))

end SixBirdsQGGR.Verdict.Coverage

end

/-! ROOT owns all actual compiler and transitive TYPE+VALUE/axiom checks. -/
#print axioms SixBirdsQGGR.Verdict.Coverage.table
#print axioms SixBirdsQGGR.Verdict.Coverage.table_length
#print axioms SixBirdsQGGR.Verdict.Coverage.mem_table_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.original_table_coverage
#print axioms SixBirdsQGGR.Verdict.Coverage.original_table_exclusive
#print axioms SixBirdsQGGR.Verdict.Coverage.compatibleModels
#print axioms SixBirdsQGGR.Verdict.Coverage.supportedLabels
#print axioms SixBirdsQGGR.Verdict.Coverage.membership_iff_witness
#print axioms SixBirdsQGGR.Verdict.Coverage.membership_sound
#print axioms SixBirdsQGGR.Verdict.Coverage.membership_complete
#print axioms SixBirdsQGGR.Verdict.Coverage.model_nonempty_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.model_empty_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.semantic_coverage_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.residual_model_rejects_coverage
#print axioms SixBirdsQGGR.Verdict.Coverage.nonempty_covered_has_supported_label
#print axioms SixBirdsQGGR.Verdict.Coverage.empty_has_no_supported_label
#print axioms SixBirdsQGGR.Verdict.Coverage.exclusion_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.support_eq_iff_witnesses_and_exclusions
#print axioms SixBirdsQGGR.Verdict.Coverage.support_overlap_iff
#print axioms SixBirdsQGGR.Verdict.Coverage.SameModelOverlap
#print axioms SixBirdsQGGR.Verdict.Coverage.same_model_overlap_supports
#print axioms SixBirdsQGGR.Verdict.Coverage.exclusive_predicates_force_distinct_models
#print axioms SixBirdsQGGR.Verdict.Coverage.empty_reports_inconsistent_and_no_conclusive
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.Model
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.Data
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.JoinEnvelope
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.certificate
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.NullDescription
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.semantics
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.framework_label_meanings
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_compatible
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_join_envelope_false
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_no_label_envelope
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_not_null
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_lawful_nonstrict_content
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_model_nonempty
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_semantic_noncoverage
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_no_null_compatible
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_no_supported_label
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_unclassified_report
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.actual_unclassified_blocks_all_conclusions
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.inconsistentObservation
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.inconsistent_observation_empty
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.empty_control_not_physical_foreclosure
#print axioms SixBirdsQGGR.Verdict.Coverage.LawfulNonstrictControl.full_predicates_have_unclassified_model
#print axioms SixBirdsQGGR.Verdict.Coverage.original_coverage_delivery
